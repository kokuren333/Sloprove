// CDP real-browser input test for the Sloprove generated move-demo HTML.
// Drives the page's own buttons with real mouse input events via Chrome
// DevTools Protocol (no Playwright), records input timestamps + observed x.
// Usage: node cdp-web-input-check.mjs <html-file-url> [chrome-port] [100-2|152-1]
// Output: JSON lines on stdout, one per observed case plus page metadata.
import { parseConfig, observeCase } from './cdp-web-input-oracle.mjs';

const cfg = parseConfig(process.argv[4] ?? '100-2');
const url = process.argv[2];
const port = process.argv[3] || '9223';
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

const targets = await (await fetch(`http://127.0.0.1:${port}/json/list`)).json();
const page = targets.find((t) => t.type === 'page');
if (!page) throw new Error('no page target');
const ws = new WebSocket(page.webSocketDebuggerUrl);
await new Promise((res, rej) => { ws.onopen = res; ws.onerror = rej; });
let id = 0;
const pending = new Map();
ws.onmessage = (ev) => {
  const m = JSON.parse(ev.data);
  const request = pending.get(m.id);
  if (!request) return;
  pending.delete(m.id);
  if (m.error) {
    request.reject(new Error(`CDP ${request.method}: ${m.error.message} (${m.error.code})`));
  } else {
    request.resolve(m);
  }
};
function send(method, params = {}) {
  return new Promise((resolve, reject) => {
    const mid = ++id;
    pending.set(mid, { method, resolve, reject });
    try {
      ws.send(JSON.stringify({ id: mid, method, params }));
    } catch (error) {
      pending.delete(mid);
      reject(error);
    }
  });
}
async function evalJs(expr) {
  const r = await send('Runtime.evaluate', { expression: expr, returnByValue: true });
  if (r.result?.exceptionDetails) throw new Error('eval failed: ' + JSON.stringify(r.result.exceptionDetails));
  return r.result?.result?.value;
}
// Run in the controlled demo document. Read actual event targets, not the
// requested selector or coordinates. One arm/take pair owns one attempt.
const installClickProbe = `(() => {
  const ids = ['btnReset', 'btnL', 'btnR', 'btnBoth'];
  const buttons = new Map(ids.map(id => [document.getElementById(id), id]));
  if (buttons.size !== ids.length || buttons.has(null)) {
    throw new Error('move demo buttons not found');
  }
  let active = null;
  document.addEventListener('click', event => {
    if (!active || !event.isTrusted) return;
    const target = event.target instanceof Element ? event.target.closest('button') : null;
    active.targets.push(buttons.get(target) ?? null);
  }, true);
  Object.defineProperty(globalThis, '__sloproveClickProbe', {
    value: {
      arm(attempt) {
        if (active) throw new Error('previous click attempt is still armed');
        active = { attempt, targets: [] };
      },
      take(attempt) {
        if (active?.attempt !== attempt) throw new Error('click attempt does not match');
        const targets = active.targets;
        active = null;
        return targets;
      },
    },
  });
})()`;
let clickAttempt = 0;
async function clickBtn(btnId) {
  const rect = await evalJs(`(()=>{const r=document.getElementById('${btnId}').getBoundingClientRect();return {x:r.x+r.width/2,y:r.y+r.height/2};})()`);
  const t0 = Date.now();
  const p0 = await evalJs('performance.now()');
  const attempt = ++clickAttempt;
  await evalJs(`globalThis.__sloproveClickProbe.arm(${attempt})`);
  await send('Input.dispatchMouseEvent', { type: 'mousePressed', x: rect.x, y: rect.y, button: 'left', clickCount: 1 });
  await send('Input.dispatchMouseEvent', { type: 'mouseReleased', x: rect.x, y: rect.y, button: 'left', clickCount: 1 });
  await sleep(30);
  const clicked = await evalJs(`globalThis.__sloproveClickProbe.take(${attempt})`);
  if (!Array.isArray(clicked)) throw new Error(`${btnId}: invalid click observation`);
  if (clicked.length === 0) throw new Error(`${btnId}: no trusted click observed`);
  if (clicked.length !== 1) throw new Error(`${btnId}: multiple trusted clicks observed (${clicked.length})`);
  if (clicked[0] === null) throw new Error(`${btnId}: trusted click targeted an unknown button`);
  const pos = await evalJs(`document.getElementById('pos').textContent`);
  const p1 = await evalJs('performance.now()');
  return { btn: clicked[0], requested_btn: btnId, wall_ms: t0, perf_ms_before: p0, perf_ms_after: p1, x: typeof pos === 'string' && /^(0|[1-9][0-9]*)$/.test(pos) ? Number(pos) : NaN };
}
async function runCase(name, steps) {
  const row = await observeCase(cfg, name, steps, clickBtn);
  console.log(JSON.stringify(row));
}

try {
  await send('Page.enable');
  await send('Runtime.enable');
  const navigation = await send('Page.navigate', { url });
  if (navigation.result?.errorText) throw new Error('CDP Page.navigate: ' + navigation.result.errorText);
  await sleep(1500);
  await evalJs(installClickProbe);
  const selfCheck = await evalJs(`document.getElementById('result').textContent`);
  const title = await evalJs('document.title');
  console.log(JSON.stringify({ event: 'loaded', title, self_check: selfCheck }));

  if (cfg.max === 100) {
    await runCase('0 L -> 0', ['btnL']);
    await runCase('50 Both -> 50', [...Array(25).fill('btnR'), 'btnBoth']);
    await runCase('98 R L -> 100,98', [...Array(49).fill('btnR'), 'btnR', 'btnL']);
    await runCase('98 L R -> 96,98', [...Array(49).fill('btnR'), 'btnL', 'btnR']);
    await runCase('100 R L -> 100,98', [...Array(50).fill('btnR'), 'btnR', 'btnL']);
    await runCase('100 L R -> 98,100', [...Array(50).fill('btnR'), 'btnL', 'btnR']);
  } else {
    await runCase('0 L -> 0', ['btnL']);
    await runCase('152 R -> 152', [...Array(152).fill('btnR'), 'btnR']);
    await runCase('152 Both -> 152', [...Array(152).fill('btnR'), 'btnBoth']);
    await runCase('76 Both -> 76', [...Array(76).fill('btnR'), 'btnBoth']);
    await runCase('152 L R -> 151,152', [...Array(152).fill('btnR'), 'btnL', 'btnR']);
  }
} finally {
  ws.close();
}
