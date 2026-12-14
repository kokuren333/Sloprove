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
