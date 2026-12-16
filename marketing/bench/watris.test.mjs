import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { bodies, compareLayouts, layout, page, requireEligible, segments } from './watris-layout.mjs'
import { benchmark, checkInitialDelta, compareStep, shim } from './watris.mjs'

const recorded = JSON.parse(readFileSync(new URL('./watris-results.json', import.meta.url)))
const facts = { fresh_zero: true, active_only: true, no_index_uses: true }
const row = (offset, n, fill = 0) => ({ offset, bytes: Buffer.alloc(n, fill) })
const writes = [row(6560, 169, 1), row(6736, 56, 2), row(6800, 272)]

test('only an explicit fresh flag and known eligibility admit replay', () => {
  const host = Buffer.alloc(page)
  requireEligible(writes, host, facts)
  for (const key of Object.keys(facts)) {
    for (const value of [false, 1, 'true', undefined]) {
      assert.throws(() => requireEligible(writes, host, { ...facts, [key]: value }), /unknown/)
    }
  }
  for (const flag of [false, undefined, 'true']) {
    assert.throws(() => benchmark(undefined, flag), /fresh-zero-required/)
  }
  assert.throws(() => benchmark(undefined, true), /missing-fixture-directory/)
})

test('reject every dirty byte in the cut and distinguish adjacent addresses', () => {
  const host = Buffer.alloc(page)
  host[6799] = host[7072] = 1
  requireEligible(writes, host, facts)
  for (let i = 6800; i < 7072; i++) {
    host[i] = 1
    assert.throws(() => requireEligible(writes, host, facts), /dirty-host/)
    host[i] = 0
  }
  assert.throws(() => requireEligible(writes, host.subarray(1), facts), /profile/)
})

test('a host probe must differ only at the injected byte and in the expected direction', () => {
  const a = Buffer.alloc(page)
  const b = Buffer.alloc(page)
  for (const i of [6799, 6800, 6936, 7071, 7072]) {
    const adjacent = i === 6799 || i === 7072
    b[i] = 1
    a[i] = adjacent ? 1 : 0
    checkInitialDelta(a, b, i)
    assert.throws(() => checkInitialDelta(a, Buffer.alloc(page), i), /probe-byte/)
    if (!adjacent) assert.throws(() => checkInitialDelta(b, a, i), /probe-byte/)
    for (const extra of [0, i - 1, i + 1, page - 1]) {
      b[extra] = 1
      assert.throws(() => checkInitialDelta(a, b, i), /probe-extra-difference/)
      b[extra] = 0
    }
    a[i] = b[i] = 0
  }
  assert.throws(() => checkInitialDelta(a, b.subarray(1), 6800), /probe-page/)
  for (const i of [6798, 6800.5, 7073]) {
    assert.throws(() => checkInitialDelta(a, b, i), /probe-offset/)
  }
})

test('prior writes, out-of-bounds traps and a nonzero payload block elision', () => {
  const verify = rows => requireEligible(rows, Buffer.alloc(page), facts)
  verify(writes.with(1, row(6799, 1)))
  for (const i of [0, 1]) {
    assert.throws(() => verify(writes.with(i, row(6799, 2))), /overlap/)
    assert.throws(() => verify(writes.with(i, row(7071, 1))), /overlap/)
  }
  for (const bad of [row(-1, 0), row(page + 1, 0), row(page, 1)]) {
    for (const i of [0, 1, 2]) assert.throws(() => verify(writes.with(i, bad)), /bounds/)
  }
  const mixed = row(6800, 272)
  mixed.bytes[271] = 1
  assert.throws(() => verify(writes.with(2, mixed)), /zero-segment/)
})

// Synthetic framing only. No Wasm API receives these buffers.
test('skip data-like opcodes and refuse counts, passive data and broken frames', () => {
  const head = [0, 97, 115, 109, 1, 0, 0, 0, ...[1, 2, 3, 6, 7].flatMap(id => [id, 1, 0])]
  const data = [2, 0, 65, 128, 1, 11, 1, 7, 0, 65, 129, 1, 11, 0]
  const tail = [10, 2, 11, 12, 11, data.length, ...data, 0, 1, 0]
  const read = bytes => layout(Buffer.from(bytes))
  const good = [...head, ...tail]
  assert.deepEqual(read(good).writes, [row(128, 1, 7), row(129, 0)])
  assert.throws(() => read([...head, 12, 1, 2, ...tail]), /section-order/)
  assert.throws(() => read(good.slice(0, -1)), /truncated/)
  assert.throws(() => read([...good, 0]), /trailing/)
  assert.throws(() => read([...head, 10, 130, 0, ...tail.slice(2)]), /encoding/)
  for (const malformed of [data.with(1, 1), data.with(2, 35), data.with(4, 64),
    data.with(5, 0), data.with(13, 1), [...data, 0]]) {
    assert.throws(() => segments(Buffer.from(malformed)), /active|offset|truncated|trailing/)
  }
})

test('body comparison includes length prefixes and consumes the entire code section', () => {
  const code = [10, 19, 9, ...Array(9).fill([1, 11]).flat()]
  assert.deepEqual(bodies(Buffer.from(code)).map(b => b.length), Array(9).fill(2))
  assert.throws(() => bodies(Buffer.from(code.with(2, 8))), /body-count/)
  assert.throws(() => bodies(Buffer.from(code.with(19, 2))), /truncated/)
  assert.throws(() => bodies(Buffer.from([...code.with(1, 20), 0])), /trailing/)
})

test('a two-byte saving must come from the exact two zero tails', () => {
  const sections = Object.fromEntries([0, 1, 2, 3, 6, 7, 10, 11].map(i => [i, Buffer.of(i)]))
  const retained = [row(6560, 169), row(6736, 56)]
  const original = { sections, writes: [...retained, writes[2]] }
  const pilot = { sections, writes: retained }
  const binaryen = { sections, writes: [row(6560, 168), row(6736, 55)] }
  const variants = { original, normal: original, pilot, binaryen }
  assert.deepEqual(compareLayouts(variants), [6728, 6791])
  binaryen.writes[0].bytes[0] = 1
  assert.throws(() => compareLayouts(variants), /trim/)
  binaryen.writes[0].bytes[0] = 0
  retained[1].bytes[55] = 1
  assert.throws(() => compareLayouts(variants), /trim/)
})

test('detect transient memory, call order, color and pointer payload changes', () => {
  const state = () => {
    const bytes = Buffer.alloc(page)
    return { bytes, ...shim(bytes) }
  }
  const a = state()
  const b = state()
  const draw = s => {
    s.env.text(40, 0, 1)
    s.env.blit(40, 0, 1, 8, 8, 0)
    s.bytes.fill(0)
  }
  b.bytes[page - 1] = 1
  assert.throws(() => compareStep(a, b), /memory/)
  b.bytes.fill(0)
  draw(a)
  draw(b)
  compareStep(a, b)
  b.calls.reverse()
  assert.throws(() => compareStep(a, b), /call/)
  for (const address of [0x14, 40, 47]) {
    b.calls.length = 0
    b.bytes[address] = 1
    draw(b)
    assert.throws(() => compareStep(a, b), /call/)
  }
})

test('bound the shim and preserve copied disk bytes and return counts', () => {
  const bytes = Buffer.alloc(page)
  const { env, calls } = shim(bytes)
  assert.equal(env.diskr(0, 4), 0)
  bytes[0] = 9
  assert.equal(env.diskw(0, 4), 4)
  bytes[0] = 0
  assert.equal(env.diskr(0, 4), 4)
  assert.equal(bytes[0], 9)
  assert.deepEqual(calls.map(c => c[4]), [0, 4, 4])
  bytes.fill(1)
  assert.throws(() => env.text(0, 0, 0), /text/)
  assert.throws(() => env.blit(page - 7, 0, 0, 8, 8, 0), /pointer/)
  assert.throws(() => env.blit(0, 0, 0, 8, 8, 1), /sprite/)
  assert.throws(() => env.diskw(0, 5), /disk-size/)
  while (calls.length < 256) env.rect(0, 0, 1, 1)
  assert.throws(() => env.rect(0, 0, 1, 1), /call-budget/)
})

test('record separates measured changes, missed transient and proof scope', () => {
  const { sizes, checks, enforcement } = recorded
  assert.equal(recorded.schema, 'sloprove-wasm-v1')
  assert.equal(recorded.pass, 'elide-zero-active-v1')
  assert.equal(recorded.saved_bytes, 279)
  assert.equal(recorded.output_bytes - sizes[3].bytes, 9)
  assert.deepEqual(recorded.pilot_vs_binaryen, {
    changed_bodies: [
      { ordinal: 2, pilot_bytes: 1397, binaryen_bytes: 1392 },
      { ordinal: 4, pilot_bytes: 300, binaryen_bytes: 298 }
    ],
    trimmed_zero_offsets: [6728, 6791]
  })
  assert.equal(recorded.optimizer_run, false)
  assert.equal(enforcement.lean_run, false)
  assert.equal(enforcement.product_cli_run, false)
  assert.deepEqual(sizes.map(s => [s.name, s.bytes, s.code_bytes, s.data_bytes]), [
    ['original', 2987, 2218, 521], ['pilot', 2708, 2218, 242],
    ['normal', 2980, 2211, 521], ['binaryen', 2699, 2211, 240]
  ])
  assert.equal(checks.checkpoints_per_seed, 1026)
  assert.deepEqual(checks.initialization_sweep, {
    fresh_equal: true, injected_byte: 1, single_difference_pairs: 272,
    equal_adjacent_offsets: [6799, 7072]
  })
  assert.deepEqual(checks.runs.map(r => r.seed), [1, 17, 257, 65537])
  assert.equal(checks.runs.reduce((n, r) => n + r.changed_updates, 0), 4070)
  assert.deepEqual(checks.dirty_controls.map(c => c.offset), [6728, 6791, 6800, 7071])
  const cut = checks.dirty_controls[2]
  assert.deepEqual(cut.different_at_init, ['pilot', 'binaryen'])
  assert.deepEqual(cut.different_after_start, [])
})

const root = process.env.SLOPROVE_WASM_FIXTURES
test('pinned comparison reproduces every trace digest and all 275 initialization pairs', {
  skip: root ? false : 'SLOPROVE_WASM_FIXTURES not configured'
}, () => {
  const stable = ({ node, v8, os, arch, ...report }) => report
  assert.deepEqual(stable(benchmark(root, true)), stable(recorded))
})
