import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { benchmark, exercise, medians, pinned, profile, reference } from './fib2.mjs'

const recorded = JSON.parse(readFileSync(new URL('./fib2-results.json', import.meta.url)))
const inputs = [0, 1, 2, 10, 20, 30]
const answers = [1, 1, 2, 89, 10946, 1346269]

test('iterative oracle uses the two unit bases and bounds each input', () => {
  assert.deepEqual(inputs.map(reference), answers)
  for (const n of [-1, 1.5, 31, '1', NaN]) assert.throws(() => reference(n), /input/)
})

test('same workload for first call and warm samples, followed by the full vector', () => {
  const calls = []
  const result = exercise(n => {
    calls.push(n)
    return answers[inputs.indexOf(n)]
  })
  assert.deepEqual(calls, [...Array(9).fill(30), ...inputs])
  assert.deepEqual(result.answers, answers)
  assert.equal(result.warm.length, 3)
})

test('a single wrong answer in any phase invalidates the sample', () => {
  for (let bad = 0; bad < 15; bad++) {
    let call = 0
    assert.throws(() => exercise(n => reference(n) + Number(call++ === bad)), /answer/)
  }
  assert.throws(() => exercise(n => n < 2 ? n : reference(n)), /vector-answer/)
})

test('a matching local manifest alone cannot authorize different bytes', () => {
  const sha = 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
  const line = sha + '  file\n'
  const bytes = Buffer.from('abc')
  assert.equal(pinned(bytes, 'file', sha, line), bytes)
  assert.throws(() => pinned(Buffer.from('abd'), 'file', sha, line), /digest/)
  for (const rows of ['', line + line, line.replace('file', 'other'), line.replace(sha, 'a'.repeat(64))]) {
    assert.throws(() => pinned(bytes, 'file', sha, rows), /manifest/)
  }
})

test('only the fixed section order passes, with 11 and 12 allowed inside payloads', () => {
  const frame = [1,1,7, 3,1,0, 5,1,1, 7,1,2, 10,2,11,12, 0,1,11]
  assert.deepEqual(profile(frame), { code_section_bytes: 4, custom_section_bytes: 3 })
  for (const bad of [frame.slice(0, -1), frame.with(1, 128), frame.with(12, 11),
    [...frame, 11, 1, 0], [...frame.slice(0, 12), 12, 1, 0, ...frame.slice(12)]]) {
    assert.throws(() => profile(bad), /section/)
  }
})

test('warm median uses all 21 observations and rejects partial or invalid groups', () => {
  const rows = Array.from({ length: 7 }, (_, i) => ({
    validate: i, compile: 11, instantiate: 12, first: 15 - i,
    warm: i < 4 ? [1, 2, 200] : [100, 100, 100]
  }))
  assert.deepEqual(medians(rows), { validate: 3, compile: 11, instantiate: 12, first: 12, warm: 100 })
  assert.throws(() => medians(rows.slice(1)), /rounds/)
  assert.throws(() => medians(rows.with(1, { ...rows[1], warm: [1, 2] })), /repeats/)
  for (const first of [-1, 1.2, NaN, 2 ** 53]) {
    assert.throws(() => medians(rows.with(2, { ...rows[2], first })), /duration/)
  }
})

function verify(report) {
  assert.deepEqual(report.inputs, inputs)
  assert.deepEqual(report.expected, answers)
  assert.equal(report.status, 'measured')
  assert.equal(report.correct, true)
  assert.equal(report.comparable, false)
  assert.deepEqual([report.timed_input, report.rounds, report.warmups, report.repeats], [30, 7, 5, 3])
  assert.deepEqual(report.builds.map(b => b.variant), ['O2', 'Oz', 'binaryen'])
  for (const [i, build] of report.builds.entries()) {
    const c = build.control
    assert.equal(c.schema, 'sloprove-wasm-v1')
    assert.equal(c.pass, 'elide-zero-active-v1')
    assert.equal(c.optimizer_run, false)
    assert.equal(c.reason, 'no_data')
    assert.equal(c.saved_bytes, 0)
    assert.equal(c.input_bytes, [184, 164, 176][i])
    assert.equal(c.output_bytes, c.input_bytes)
    assert.equal(c.output_sha256, c.input_sha256)
    assert.deepEqual(c.assumptions, { fresh_zero: false, requires_fresh_zero: false })
    assert.equal(c.checks.node_validate_input, true)
    assert.equal(c.checks.node_validate_output, true)
    assert.equal(c.checks.data_count_absent, true)
    assert.equal(c.checks.segments, 0)
    assert.equal(c.checks.code_section_bytes, [66, 46, 58][i])
    assert.equal(c.checks.custom_section_bytes, 75)
    assert.equal(c.checks.outside_code_sha256, report.builds[0].control.checks.outside_code_sha256)
    assert.deepEqual(build.answers, answers)
    assert.deepEqual(medians(build.samples_ns), build.median_ns)
  }
}

test('published raw durations reproduce all five medians per build', () => verify(recorded))

const root = process.env.SLOPROVE_WASM_FIXTURES
test('direct pinned run agrees on answers, section sizes and identities', {
  skip: root ? false : 'SLOPROVE_WASM_FIXTURES not configured'
}, () => {
  const report = benchmark(root)
  verify(report)
  assert.equal(report.source_sha256, recorded.source_sha256)
  assert.equal(report.revision, recorded.revision)
  assert.deepEqual(report.builds.map(b => b.control), recorded.builds.map(b => b.control))
})
