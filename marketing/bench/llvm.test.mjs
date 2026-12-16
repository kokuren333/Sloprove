import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { importLLVM } from './llvm.mjs'

const sample = JSON.parse(readFileSync(new URL('./llvm-fixture.json', import.meta.url)))

// Only exercise the operator path in memory. Hash after mutation so a changed
// measurement must pass the content checks even with a consistent digest.
function capture(change = () => {}) {
  const { manifest: m, ...files } = structuredClone(sample)
  m.kind = 'capture'
  m.sourceRevision = 'a'.repeat(40)
  m.binarySha256 = m.afterSizeSha256 = m.afterLitSha256 = 'b'.repeat(64)
  const lit = files['results.json']
  change(lit.tests[0], m, files, lit)
  if (typeof files['results.json'] !== 'string') files['results.json'] = JSON.stringify(lit, null, 2)
  for (const [key, raw] of Object.entries(files)) {
    m.sha256[key] = createHash('sha256').update(raw).digest('hex')
  }
  files['manifest.json'] = JSON.stringify(m)
  return files
}

function replay(files) {
  return importLLVM(['capture'], path => {
    const key = path.slice('capture/'.length)
    if (!Object.hasOwn(files, key)) throw Object.assign(new Error(), { code: 'ENOENT' })
    return files[key]
  })
}

function empty(report, status, reason) {
  assert.equal(report.status, status)
  assert.equal(report.reason, reason)
  assert.equal(report.correct, status === 'fixture' ? true : null)
  assert.equal(report.comparable, false)
  assert.deepEqual(report.metrics, {})
}

test('LLVM public sample has no scores or local paths', () => {
  const result = importLLVM(['--fixture'])
  assert.equal(result.schema, 'sloprove-bench-v1')
  assert.equal(result.workload, 'llvm-test-suite-Shootout-fib2')
  assert.equal(result.variant, 'reference')
  empty(result, 'fixture')
  empty(importLLVM(['--fixture', 'extra']), 'failed', 'usage')
})

test('LLVM no capture or missing any one file skips without partial metrics', () => {
  empty(importLLVM([]), 'skipped', 'missing-capture')
  for (const key of Object.keys(capture())) {
    const files = capture()
    delete files[key]
    empty(replay(files), 'skipped', 'missing-capture')
  }
})

test('LLVM separates process real, user and sys from both lit elapsed values', () => {
  const report = replay(capture())
  assert.equal(report.status, 'measured')
  assert.equal(report.correct, true)
  assert.equal(report.comparable, false)
  assert.equal(report.litVersion, '19.1.0')
  assert.equal(report.flags, sample.manifest.flags)
  assert.equal(report.inputs.n, 43)
  assert.deepEqual(report.inputs.argv, [])
  assert.deepEqual(report.metrics, {
    wallSeconds: 1.5, userCpuSeconds: 1.25, systemCpuSeconds: 0.012,
    textSectionBytes: 1024, executableFileBytes: 16384
  })
  assert.doesNotMatch(JSON.stringify(report), /build\/|timeit-target|fpcmp-target/)
})

test('LLVM counters checked without labeling them guest instructions', () => {
  const report = replay(capture((t, m, files) => {
    m.compiler = 'GCC13.2.0'
    m.flags = m.flags.replace('-O2', '-Os')
    m.linkFlags = '-Os -DNDEBUG -lm'
    t.metrics.exec_instructions = 123
    t.metrics.exec_cycles = 456
    files['run.time'] += 'instructions 123\ncycles     456\n'
  }))
  assert.equal(report.status, 'measured')
  assert.deepEqual(report.metrics, replay(capture()).metrics)
})

test('LLVM accepts Python numeric spelling and no counter request', () => {
  const files = capture((t, m, f, lit) => {
    t.output = t.output.replace(' --report-counters', '')
    f['results.json'] = JSON.stringify(lit).replace('1.25', '1.2500')
  })
  assert.equal(replay(files).status, 'measured')
})

const invalid = [
  ['dry run', 'lit-output', t => { t.output = '' }],
  ['compile only', 'lit-output', t => { t.output = ''; delete t.metrics.exec_time }],
  ['failed test', 'lit-result', t => { t.code = 'FAIL' }],
  ['wrong workload', 'lit-result', t => { t.name += ':run0' }],
  ['duplicate workload', 'test-count', (t, m, f, lit) => { lit.tests.push(t) }],
  ['no tests', 'test-count', (t, m, f, lit) => { lit.tests = [] }],
  ['other input', 'lit-run', t => { t.output = t.output.replace('fib2\n', 'fib2 40\n') }],
  ['extra run', 'lit-output', t => { t.output += t.output }],
  ['no validation', 'lit-output', t => { t.output = t.output.split('\n')[1] }],
  ['other reference', 'lit-verify', t => { t.output += '.small' }],
  ['changed answer', 'answer', (t, m, f) => { f['run.out'] = '165580141\nexit 0\n' }],
  ['bad exit marker', 'answer', (t, m, f) => { f['run.out'] = '701408733\nexit 1\n' }],
  ['two wrong answers agree', 'reference', (t, m, f) => {
    f['run.out'] = f['fib2.reference_output'] = '165580141\nexit 0\n'
  }],
  ['missing metric', 'exec-time', t => { delete t.metrics.exec_time }],
  ['absent metrics', 'lit-metrics', t => { delete t.metrics }],
  ['nonfinite', 'nonfinite-number', (t, m, f, lit) => {
    f['results.json'] = JSON.stringify(lit).replace('1.25', '1e999')
  }],
  ['elapsed substituted', 'exec-time', t => { t.metrics.exec_time = t.elapsed }],
  ['wall substituted', 'exec-time', t => { t.metrics.exec_time = 1.5 }],
  ['string time', 'exec-time', t => { t.metrics.exec_time = '1.25' }],
  ['zero CPU', 'timeit-user', (t, m, f) => {
    t.metrics.exec_time = 0
    f['run.time'] = f['run.time'].replace('1.2500', '0.0000')
  }],
  ['short wall', 'cpu-wall-disagreement', (t, m, f) => {
    f['run.time'] = f['run.time'].replace('1.5000', '0.5000')
  }],
  ['timeit failure', 'timeit-summary', (t, m, f) => { f['run.time'] = f['run.time'].replace('exit 0', 'exit 1') }],
  ['duplicate user', 'timeit-summary', (t, m, f) => { f['run.time'] += 'user 1.2500\n' }],
  ['counter mismatch', 'counters', t => { t.metrics.exec_cycles = 1 }],
  ['file bytes', 'lit-size', t => { t.metrics.size++ }],
  ['ELF text bytes', 'lit-size', t => { t.metrics['size..text']++ }],
  ['Darwin text', 'lit-size', t => { t.metrics['size.__text'] = 1024 }],
  ['Berkeley total', 'size-header', (t, m, f) => { f['size.log'] = 'text data bss dec hex filename\n' }],
  ['duplicate section', 'section', (t, m, f) => { f['size.log'] = f['size.log'].replace('.data', '.text') }],
  ['lit version', 'lit-version', (t, m) => { m.litVersion = '19.1.1' }],
  ['floating suite', 'source-revision', (t, m) => { m.sourceRevision = 'main' }],
  ['relabeled fixture', 'kind', (t, m) => { m.kind = 'fixture' }],
  ['tool failure', 'tool-exit', (t, m) => { m.litExit = 1 }],
  ['changed executable', 'binary-mismatch', (t, m) => { m.afterLitSha256 = 'c'.repeat(64) }],
  ['changed size binary', 'binary-mismatch', (t, m) => { m.afterSizeSha256 = 'd'.repeat(64) }],
  ['conflicting flags', 'unsupported-flags', (t, m) => { m.linkFlags = '-O3 -DNDEBUG -lm' }],
  ['PGO', 'unsupported-flags', (t, m) => { m.flags += ' -fprofile-use' }],
  ['LTO', 'unsupported-flags', (t, m) => { m.flags += ' -flto' }],
  ['oversized JSON', 'json-format', (t, m, f, lit) => { f['results.json'] = JSON.stringify(lit).padEnd(16385) }],
  ['duplicate escaped key', 'duplicate-key', (t, m, f, lit) => {
    f['results.json'] = JSON.stringify(lit).replace('"code"', '"cod\\u0065":"FAIL","code"')
  }]
]
for (const [label, reason, mutate] of invalid) {
  test('LLVM refuses rehashed ' + label, () => empty(replay(capture(mutate)), 'failed', reason))
}

test('LLVM refuses stale file hashes and ambiguous or malformed metadata', () => {
  for (const key of Object.keys(sample.manifest.sha256)) {
    const files = capture()
    files[key] += ' '
    empty(replay(files), 'failed', 'file-digest')
  }
  const files = capture()
  files['manifest.json'] = files['manifest.json'].replace('{', '{"kind":"fixture",')
  empty(replay(files), 'failed', 'duplicate-key')
  files['manifest.json'] = 'malformed input'
  empty(replay(files), 'failed', 'invalid-capture')
})
