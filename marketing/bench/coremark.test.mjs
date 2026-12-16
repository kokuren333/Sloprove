import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { importCoreMark } from './coremark.mjs'

const sample = JSON.parse(readFileSync(new URL('./fixture.json', import.meta.url)))
const names = { performance: 'run1.log', validation: 'run2.log', size: 'size.log' }

// Exercise the operator path entirely in memory. Never print or persist its metrics.
function capture(changeLog = () => {}, changeManifest = () => {}) {
  const m = structuredClone(sample.manifest)
  m.kind = 'capture'
  m.sourceRevision = 'a'.repeat(40)
  m.binarySha256 = 'b'.repeat(64)
  const files = {}
  for (const [key, name] of Object.entries(names)) {
    m[key].binarySha256 = m.binarySha256
    files[name] = sample[key].join('\n') + '\n'
  }
  changeLog(files)
  for (const [key, name] of Object.entries(names)) {
    m[key].stdoutSha256 = createHash('sha256').update(files[name]).digest('hex')
  }
  changeManifest(m)
  files['manifest.json'] = JSON.stringify(m)
  return files
}

function replay(files) {
  return importCoreMark(['capture'], path => {
    const name = path.slice('capture/'.length)
    if (!Object.hasOwn(files, name)) throw Object.assign(new Error(), { code: 'ENOENT' })
    return files[name]
  })
}

function empty(report, status, reason) {
  assert.equal(report.status, status)
  assert.equal(report.reason, reason)
  assert.equal(report.correct, status === 'fixture' ? true : null)
  assert.deepEqual(report.metrics, {})
  assert.equal(report.comparable, false)
}

test('public sample is always a fixture', () => {
  const result = importCoreMark(['--fixture'])
  assert.equal(result.schema, 'sloprove-bench-v1')
  assert.equal(result.workload, 'coremark-1.0')
  empty(result, 'fixture')
  empty(replay(capture(undefined, m => { m.kind = 'fixture' })), 'failed', 'kind-or-version')
})

test('no inputs or any missing file skips the entire pair', () => {
  empty(importCoreMark([]), 'skipped', 'missing-capture')
  for (const name of ['manifest.json', ...Object.values(names)]) {
    const files = capture()
    delete files[name]
    empty(replay(files), 'skipped', 'missing-capture')
  }
})

test('timed regions, counts and byte units stay distinct at the ten second boundary', () => {
  const result = replay(capture())
  assert.equal(result.status, 'measured')
  assert.equal(result.comparable, false)
  assert.equal(result.correct, true)
  assert.equal(result.compiler, sample.manifest.compiler)
  assert.equal(result.flags, sample.manifest.flags)
  assert.deepEqual(result.inputs.validation, [13333, 13333, 102, 0, 7, 1, 2000])
  assert.deepEqual(result.metrics, {
    performanceWallSeconds: 12.5, performanceIterations: 10000,
    validationWallSeconds: 10, validationIterations: 10000,
    textSectionBytes: 4096, executableFileBytes: 16384
  })
})

test('Clang, CRLF, nonintegral rate and different auto iteration counts', () => {
  const compiler = 'Ubuntu clang version 18.1.3'
  const result = replay(capture(files => {
    for (const name of Object.values(names)) {
      files[name] = files[name].replaceAll('GCC13.2.0', compiler).replaceAll('\n', '\r\n')
    }
    files['run1.log'] = files['run1.log'].replace('12500', '12000').replace('12.500', '12.000')
      .replace('10000', '20000').replaceAll('800.000000', '1666.666667')
  }, m => { m.compiler = compiler }))
  assert.equal(result.status, 'measured')
  assert.equal(result.metrics.performanceIterations, 20000)
})

test('printf rounds a six-place halfway rate to even', () => {
  const files = capture(f => {
    f['run2.log'] = f['run2.log'].replace('10000', '128000').replace('10.000000', '128.000000')
      .replace('1000.000000', '78.132812').replace('10000', '10001')
  })
  assert.equal(replay(files).status, 'measured')
})

const invalidLogs = [
  ['short run', 'run2.log', s => s.replace('10000', '9999').replace('10.000000', '9.999000'), 'elapsed-time'],
  ['duplicate performance', 'run2.log', (_, f) => f['run1.log'], 'validation-profile'],
  ['wrong seed', 'run1.log', s => s.replace('e9f5', '18f2'), 'performance-seedcrc'],
  ['list', 'run2.log', s => s.replace('e3c1', 'e714'), 'validation-[0]crclist'],
  ['matrix', 'run1.log', s => s.replace('1fd7', '0747'), 'performance-[0]crcmatrix'],
  ['state', 'run2.log', s => s.replace('8d84', '8e3a'), 'validation-[0]crcstate'],
  ['final format', 'run1.log', s => s.replace('1234', 'xyz'), 'final-crc-format'],
  ['wrong data size', 'run2.log', s => s.replace('666', '2000'), 'per-algorithm-size'],
  ['compiler changed', 'run2.log', s => s.replace('13.2', '12.2'), 'compiler-version'],
  ['different flags', 'run2.log', s => s.replace('-O2', '-O3'), 'compiler-flags'],
  ['mismatched ticks', 'run1.log', s => s.replace('12500', '12499'), 'elapsed-time'],
  ['forged rate', 'run1.log', s => s.replaceAll('800.0', '801.0'), 'iteration-rate'],
  ['forged summary', 'run1.log', s => s.replace('1.0 : 800', '1.0 : 801'), 'performance-summary'],
  ['failure after success', 'run2.log', s => s + 'Errors detected\n', 'validation-trailing-output'],
  ['no success', 'run2.log', s => s.replace('Correct', 'Incorrect'), 'validation-success-marker'],
  ['two contexts', 'run1.log', s => s.replace('[0]', '[1]'), 'performance-field-[0]crclist'],
  ['two reports', 'run1.log', s => s + s, 'performance-trailing-output'],
  ['Berkeley format', 'size.log', () => 'text data bss dec hex filename', 'size-header'],
  ['other executable', 'size.log', s => s.replace('coremark.exe', 'other'), 'size-header'],
  ['duplicate section', 'size.log', s => s.replace('.data', '.text'), 'section'],
  ['missing text', 'size.log', s => s.replace('.text', '.text.hot'), 'text-bytes'],
  ['bad total', 'size.log', s => s.replace('6688', '6689'), 'size-total'],
  ['oversized log', 'run1.log', s => s.padEnd(16385), 'invalid-text']
]
for (const [label, name, mutate, reason] of invalidLogs) {
  test('reject rehashed log with ' + label, () => {
    const files = capture(f => { f[name] = mutate(f[name], f) })
    empty(replay(files), 'failed', reason)
  })
}

const invalidManifests = [
  ['version', m => { m.version = 'CoreMark-PRO' }, 'kind-or-version'],
  ['revision', m => { m.sourceRevision = 'main' }, 'source-revision'],
  ['target', m => { m.target = '' }, 'target'],
  ['extra declaration', m => { m.pgo = true }, 'manifest-fields'],
  ['PGO', m => { m.flags = '-O2 -fprofile-use -lrt' }, 'unsupported-flags'],
  ['LTO', m => { m.flags = '-O2 -flto -lrt' }, 'unsupported-flags'],
  ['profile seeds', m => { m.performance.argv = [8, 8, 8, 0, 7, 1, 1200] }, 'performance-arguments'],
  ['aliased buffer size', m => { m.validation.argv[6] = 1998 }, 'validation-arguments'],
  ['failed validation process', m => { m.validation.exitCode = 1 }, 'validation-exit'],
  ['different validation binary', m => { m.validation.binarySha256 = 'c'.repeat(64) }, 'validation-binary'],
  ['different size binary', m => { m.size.binarySha256 = 'd'.repeat(64) }, 'size-binary'],
  ['wrong hash', m => { m.performance.stdoutSha256 = m.validation.stdoutSha256 }, 'performance-digest'],
  ['impossible file length', m => { m.binaryBytes = 1 }, 'text-bytes']
]
for (const [label, mutate, reason] of invalidManifests) {
  test('reject manifest with ' + label, () => empty(replay(capture(undefined, mutate)), 'failed', reason))
}

test('fail closed without echoing malformed input', () => {
  const files = capture()
  files['manifest.json'] = files['manifest.json'].replace('{', '{"kind":"fixture",')
  empty(replay(files), 'failed', 'ambiguous-manifest')
  files['manifest.json'] = 'invalid input'
  empty(replay(files), 'failed', 'invalid-capture')
  empty(importCoreMark(['--fixture', 'extra']), 'failed', 'usage')
})
