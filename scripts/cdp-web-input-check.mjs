// CDP real-browser input test for the Sloprove generated move-demo HTML.
// Drives the page's own buttons with real mouse input events via Chrome
// DevTools Protocol (no Playwright), records input timestamps + observed x.
// Usage: node cdp-web-input-check.mjs <html-file-url> [chrome-port]
// Output: JSON lines on stdout, one per observed tick + summary.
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
  if (m.id && pending.has(m.id)) { pending.get(m.id)(m); pending.delete(m.id); }
};
function send(method, params = {}) {
  return new Promise((resolve) => {
    const mid = ++id;
    pending.set(mid, resolve);
    ws.send(JSON.stringify({ id: mid, method, params }));
  });
}
async function evalJs(expr) {
  const r = await send('Runtime.evaluate', { expression: expr, returnByValue: true });
  if (r.result?.exceptionDetails) throw new Error('eval failed: ' + JSON.stringify(r.result.exceptionDetails));
  return r.result?.result?.value;
}
async function clickBtn(btnId) {
  const rect = await evalJs(`(()=>{const r=document.getElementById('${btnId}').getBoundingClientRect();return {x:r.x+r.width/2,y:r.y+r.height/2};})()`);
  const t0 = Date.now();
  const p0 = await evalJs('performance.now()');
  await send('Input.dispatchMouseEvent', { type: 'mousePressed', x: rect.x, y: rect.y, button: 'left', clickCount: 1 });
  await send('Input.dispatchMouseEvent', { type: 'mouseReleased', x: rect.x, y: rect.y, button: 'left', clickCount: 1 });
  await sleep(30);
  const pos = await evalJs(`document.getElementById('pos').textContent`);
  const p1 = await evalJs('performance.now()');
  return { btn: btnId, wall_ms: t0, perf_ms_before: p0, perf_ms_after: p1, x: Number(pos) };
}
await send('Page.enable');
await send('Runtime.enable');
await send('Page.navigate', { url });
await sleep(1500);
const selfCheck = await evalJs(`document.getElementById('result').textContent`);
const title = await evalJs('document.title');
console.log(JSON.stringify({ event: 'loaded', title, self_check: selfCheck }));

const log = [];
async function runCase(name, steps) {
  // steps: array of button ids; reset first
  await clickBtn('btnReset');
  const seq = [];
  for (const b of steps) seq.push(await clickBtn(b));
  const ok = seq.length ? seq[seq.length - 1].x : null;
  console.log(JSON.stringify({ event: 'case', name, steps, final_x: ok, ticks: seq }));
  log.push({ name, steps, ticks: seq });
  return seq;
}
const cfg = process.argv[4] || '100-2';
if (cfg === '100-2') {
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
ws.close();
process.exit(0);
