import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { parseConfig, observeCase } from './cdp-web-input-oracle.mjs';

function readRows(name) {
  return readFileSync(new URL(`./cdp-web-input-logs/move-${name}.jsonl`, import.meta.url), 'utf8')
    .trim().split('\n').map(JSON.parse).filter(row => row.event === 'case');
}
const reset = { btn: 'btnReset', x: 0 };
function fixtureAdapter(row, patch = (tick) => tick) {
  let i = -1;
  return (btn) => {
    const source = i < 0 ? reset : row.ticks[i];
    const actual = patch({ ...source }, i);
    assert.equal(source?.btn, btn);
    i++;
    return actual;
  };
}

test('saved live CDP case rows round trip unchanged: 11 cases, 771 measured ticks', async () => {
  let totalCases = 0;
  for (const [name, count] of [['100-2', 233], ['152-1', 538]]) {
    let ticks = 0;
    for (const row of readRows(name)) {
      if (row.steps.length === 0) continue; // fixture-only zero-step scratch row; no live runCase
      assert.deepEqual(await observeCase(parseConfig(name), row.name, row.steps, fixtureAdapter(row)), row);
      ticks += row.ticks.length;
      totalCases++;
    }
    assert.equal(ticks, count);
  }
  assert.equal(totalCases, 11);
});

test('wrong intermediate position, wrong observed button, and failed reset are rejected', async () => {
  const row = readRows('100-2').find(x => x.ticks.length > 2);
  const run = patch => observeCase(parseConfig('100-2'), row.name, row.steps, fixtureAdapter(row, patch));
  await assert.rejects(run((t, i) => i === 1 ? { ...t, x: t.x + 1 } : t), /tick 2: expected/);
  await assert.rejects(run((t, i) => i === 1 ? { ...t, btn: 'btnBoth' } : t), /tick 2: expected/);
  await assert.rejects(run((t, i) => i === -1 ? { ...t, x: 2 } : t), /reset: expected/);
});

test('actual CLI exits nonzero for unknown config before CDP setup', () => {
  const cli = fileURLToPath(new URL('./cdp-web-input-check.mjs', import.meta.url));
  const result = spawnSync(process.execPath, [cli, 'unused', 'unused', 'unsupported'],
                           { encoding: 'utf8', timeout: 5000 });
  assert.equal(result.status, 1);
  assert.equal(result.stdout, '');
  assert.match(result.stderr, /unknown config unsupported/);
});

test('actual CLI fails on a clamped-left dispatch error even though x would remain zero', () => {
  const cli = fileURLToPath(new URL('./cdp-web-input-check.mjs', import.meta.url));
  // Inject an in-process protocol double before imports; no socket is opened.
  const preload = `
    globalThis.fetch = async () => ({ json: async () =>
      [{ type: 'page', webSocketDebuggerUrl: 'ws://127.0.0.1:1/mock' }] });
    globalThis.setTimeout = (resolve) => queueMicrotask(resolve);
    globalThis.WebSocket = class {
      constructor() { this.dispatches = 0; queueMicrotask(() => this.onopen()); }
      close() { console.error('mock CDP socket closed'); }
      send(text) {
        const { id, method, params } = JSON.parse(text);
        let response = { id, result: {} };
        if (method === 'Runtime.evaluate') {
          const expression = params.expression;
          const value = expression.includes('__sloproveClickProbe.take(') ? ['btnReset']
            : expression.includes('getBoundingClientRect') ? {x: 1, y: 1}
            : expression === 'performance.now()' ? 1
            : expression === "document.getElementById('pos').textContent" ? '0' : 'fixture';
          response.result = { result: { value } };
        }
        if (method === 'Input.dispatchMouseEvent' && ++this.dispatches === 3) {
          response = { id, error: { code: -32000, message: 'fixture click not delivered' } };
        }
        queueMicrotask(() => {
          this.onmessage({ data: JSON.stringify({id: id + 1000, error: { message: 'unmatched' }}) });
          this.onmessage({ data: JSON.stringify(response) });
        });
      }
    };
  `;
  const result = spawnSync(process.execPath, [
    '--import=data:text/javascript;base64,' + Buffer.from(preload).toString('base64'),
    cli, 'file:///unused.html', '1', '100-2',
  ], { encoding: 'utf8', timeout: 5000 });
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /CDP Input\.dispatchMouseEvent: fixture click not delivered \(-32000\)/);
  assert.match(result.stderr, /mock CDP socket closed/);
  const rows = result.stdout.trim().split('\n').map(JSON.parse);
  assert.deepEqual(rows.map(row => row.event), ['loaded']);
});

function runLiveTransport(scenario) {
  const cli = fileURLToPath(new URL('./cdp-web-input-check.mjs', import.meta.url));
  // Execute the CLI's actual Runtime.evaluate expressions and deliver fake DOM
  // clicks from the release coordinates. Nothing here opens a socket.
  const preload = `
    import { runInNewContext } from 'node:vm';
    const scenario = ${JSON.stringify(scenario)};
    const ids = ['btnReset', 'btnL', 'btnR', 'btnBoth'];
    const listeners = [];
    let x = 0, pressed;
    class Element {
      constructor(id) { this.id = id; }
      closest(selector) { return selector === 'button' ? this : null; }
      getBoundingClientRect() { return { x: ids.indexOf(this.id), y: 0, width: 0, height: 0 }; }
    }
    const buttons = new Map(ids.map(id => [id, new Element(id)]));
    const context = {
      Element,
      performance: { now: () => 1 },
      document: {
        title: 'fixture',
        addEventListener(type, listener, capture) {
          if (type === 'click' && capture === true) listeners.push(listener);
        },
        getElementById(id) {
          if (id === 'pos') return {textContent: String(x)};
          if (id === 'result') return {textContent: 'fixture'};
          return buttons.get(id);
        },
      },
    };
    function emit(id, isTrusted = true) {
      for (const listener of listeners) listener({isTrusted, target: buttons.get(id)});
      if (!isTrusted) return;
      if (id === 'btnReset') x = 0;
      if (id === 'btnL') x = Math.max(0, x - 2);
      if (id === 'btnR') x = Math.min(100, x + 2);
    }
    globalThis.fetch = async () => ({json: async () =>
      [{type: 'page', webSocketDebuggerUrl: 'ws://127.0.0.1:1/mock'}]});
    globalThis.setTimeout = resolve => queueMicrotask(resolve);
    globalThis.WebSocket = class {
      constructor() { queueMicrotask(() => this.onopen()); }
      close() {}
      send(text) {
        const {id, method, params} = JSON.parse(text);
        const reply = {id, result: {}};
        if (method === 'Runtime.evaluate') {
          const {expression} = params;
          try {
            reply.result = {result: {value: runInNewContext(expression, context)}};
            if (scenario === 'stale' && expression.includes('__sloproveClickProbe.take(')) {
              // A trusted Left arrives after Reset's observation has closed,
              // outside any invocation, and does not move x from zero.
              emit('btnL');
            }
          } catch (error) {
            reply.result = {exceptionDetails: {text: String(error)}};
          }
        }
        if (method === 'Input.dispatchMouseEvent') {
          if (params.type === 'mousePressed') pressed = params.x;
          if (params.type === 'mouseReleased' && params.x === pressed) {
            const requested = ids[pressed];
            pressed = undefined;
            if (requested === 'btnL' && x === 0) {
              if (scenario === 'wrong-left') emit('btnBoth');
              else if (scenario === 'unknown') emit('unknown');
              else if (scenario === 'multiple') { emit('btnL'); emit('btnL'); }
              else if (scenario === 'untrusted') emit('btnL', false);
              else if (!['missing', 'stale'].includes(scenario)) emit(requested);
            } else if (scenario === 'wrong-right' && requested === 'btnR' && x === 100) {
              emit('btnBoth');
            } else if (scenario === 'wrong-reset' && requested === 'btnReset') {
              emit('btnBoth');
            } else {
              emit(requested);
            }
          }
        }
        queueMicrotask(() => this.onmessage({data: JSON.stringify(reply)}));
      }
    };
  `;
  const result = spawnSync(process.execPath, [
    '--import=data:text/javascript;base64,' + Buffer.from(preload).toString('base64'),
    cli, 'file:///unused.html', '1', '100-2',
  ], {encoding: 'utf8', timeout: 10000});
  assert.ifError(result.error);
  const rows = result.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);
  return {...result, rows};
}

test('actual CLI measures both clamped endpoints and accepts observed reset and clicks', () => {
  const result = runLiveTransport('correct');
  assert.equal(result.status, 0, result.stderr);
  const cases = result.rows.filter(row => row.event === 'case');
  assert.equal(cases.length, 6);
  const left = cases.find(row => row.name === '0 L -> 0').ticks[0];
  assert.deepEqual([left.requested_btn, left.btn, left.x], ['btnL', 'btnL', 0]);
  const right = cases.find(row => row.name === '100 R L -> 100,98').ticks[50];
  assert.deepEqual([right.requested_btn, right.btn, right.x], ['btnR', 'btnR', 100]);
});

for (const [scenario, error, passed] of [
  ['wrong-left', /expected btnL at x=0; got btnBoth at x=0/, 0],
  ['wrong-right', /expected btnR at x=100; got btnBoth at x=100/, 4],
  ['wrong-reset', /reset: expected btnReset at x=0; got btnBoth at x=0/, 0],
  ['missing', /Error: btnL: no trusted click observed/, 0],
  ['stale', /Error: btnL: no trusted click observed/, 0],
  ['untrusted', /Error: btnL: no trusted click observed/, 0],
  ['unknown', /Error: btnL: .*unknown button/, 0],
  ['multiple', /Error: btnL: .*2/, 0],
]) {
  test(`actual CLI rejects ${scenario} click evidence despite correct displayed position`, () => {
    const result = runLiveTransport(scenario);
    assert.equal(result.status, 1, result.stderr);
    assert.match(result.stderr, error);
    assert.deepEqual(result.rows.map(row => row.event), ['loaded', ...Array(passed).fill('case')]);
  });
}
