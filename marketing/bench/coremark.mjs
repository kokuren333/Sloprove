// Offline CoreMark 1.0 POSIX capture reader. Only fixed text files are opened.
import { createHash } from 'node:crypto'
import { closeSync, constants, fstatSync, openSync, readSync } from 'node:fs'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'

const files = { performance: 'run1.log', validation: 'run2.log', size: 'size.log' }
const profiles = {
  performance: { seeds: [0, 0, 102], crc: ['e9f5', 'e714', '1fd7', '8e3a'] },
  validation: { seeds: [13333, 13333, 102], crc: ['18f2', 'e3c1', '0747', '8d84'] }
}
const limit = 16 * 1024
const base = {
  schema: 'sloprove-bench-v1', workload: 'coremark-1.0', variant: 'reference',
  correct: null, metrics: {}, comparable: false,
  verification: 'POSIX log consistency only. Independent supervisor review required.'
}

class Invalid extends Error {}
function check(condition, reason) {
  if (!condition) throw new Invalid(reason)
}

function readText(path) {
  const fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK)
  try {
    check(fstatSync(fd).isFile(), 'regular-file-required')
    const buffer = Buffer.alloc(limit + 1)
    let length = 0
    while (length <= limit) {
      const n = readSync(fd, buffer, length, buffer.length - length, null)
      if (!n) break
      length += n
    }
    check(length <= limit, 'file-too-large')
    return buffer.toString('latin1', 0, length)
  } finally {
    closeSync(fd)
  }
}

function lines(text) {
  check(text.length <= limit && !/[^\x20-\x7e\t\n\r]/.test(text), 'invalid-text')
  return text.trimEnd().split(/\r?\n/).map(line => line.trim().replace(/[ \t]+/g, ' '))
}

function integer(text, field, min = 0, max = Number.MAX_SAFE_INTEGER) {
  const n = Number(text)
  check(/^(0|[1-9]\d*)$/.test(text) && Number.isSafeInteger(n) && n >= min && n <= max, field)
  return n
}

// printf's default rounding on the supported port is ties-to-even. For a
// binary float exactly halfway between six-place decimals, 128*x is odd.
function printedRate(value) {
  const scaled = value * 128
  if (Number.isSafeInteger(scaled) && scaled % 4 === 1) {
    return (value - 0.0000005).toFixed(6)
  }
  return value.toFixed(6)
}

function parseRun(role, text, build) {
  const rows = lines(text)
  let i = 0
  function expect(value, reason) {
    check(rows[i++] === value, role + '-' + reason)
  }
  function field(key) {
    const row = rows[i++] ?? ''
    const colon = row.indexOf(':')
    check(colon > 0 && row.slice(0, colon).trim() === key, role + '-field-' + key)
    return row.slice(colon + 1).trim()
  }
  expect('2K ' + role + ' run parameters for coremark.', 'profile')
  check(field('CoreMark Size') === '666', 'per-algorithm-size')
  const ticks = integer(field('Total ticks'), 'ticks', 1)
  const seconds = ticks / 1000
  check(seconds >= 10 && field('Total time (secs)') === seconds.toFixed(6), 'elapsed-time')
  const rate = field('Iterations/Sec')
  const iterations = integer(field('Iterations'), 'iterations', 1, 0xffffffff)
  check(rate === printedRate(iterations / seconds), 'iteration-rate')
  check(field('Compiler version') === build.compiler, 'compiler-version')
  check(field('Compiler flags') === build.flags, 'compiler-flags')
  check(field('Memory location') === 'Please put data memory location here', 'posix-memory')
  expect('(e.g. code in flash, data on heap etc)', 'posix-memory')
  const keys = ['seedcrc', '[0]crclist', '[0]crcmatrix', '[0]crcstate']
  for (const [index, key] of keys.entries()) {
    check(field(key) === '0x' + profiles[role].crc[index], role + '-' + key)
  }
  // This checksum varies with iteration count. Upstream has no fixed oracle for it.
  check(/^0x[\da-f]{4}$/.test(field('[0]crcfinal')), 'final-crc-format')
  expect('Correct operation validated. See README.md for run and reporting rules.', 'success-marker')
  if (role === 'performance') {
    expect('CoreMark 1.0 : ' + rate + ' / ' + build.compiler + ' ' + build.flags + ' / Heap', 'summary')
  }
  check(i === rows.length, role + '-trailing-output')
  return { seconds, iterations }
}

function textSection(text, binaryBytes) {
  const rows = lines(text)
  check(rows[0] === 'coremark.exe :' && rows[1] === 'section size addr', 'size-header')
  const sections = new Map()
  let sum = 0
  for (const row of rows.slice(2, -1)) {
    const [name, bytes, address, extra] = row.split(' ')
    check(/^\.[\w.+-]+$/.test(name) && !sections.has(name) && extra === undefined, 'section')
    integer(address, 'section-address')
    const count = integer(bytes, 'section-bytes')
    sections.set(name, count)
    sum += count
  }
  check(Number.isSafeInteger(sum) && rows.at(-1) === 'Total ' + sum, 'size-total')
  const bytes = sections.get('.text')
  check(bytes > 0 && bytes < binaryBytes, 'text-bytes')
  return bytes
}

function exactKeys(object, fields) {
  check(Object.keys(object).length === fields.length &&
    fields.every(key => Object.hasOwn(object, key)), 'manifest-fields')
}

function validateBuild(m, fixture) {
  exactKeys(m, ['kind', 'version', 'sourceRevision', 'target', 'compiler', 'flags',
    'sizeVersion', 'binarySha256', 'binaryBytes', ...Object.keys(files)])
  check(m.kind === (fixture ? 'fixture' : 'capture') && m.version === 'CoreMark 1.0', 'kind-or-version')
  const revision = fixture ? /^fixture$/ : /^[a-f0-9]{40}$/
  const digest = fixture ? /^fixture$/ : /^[a-f0-9]{64}$/
  check(typeof m.sourceRevision === 'string' && revision.test(m.sourceRevision), 'source-revision')
  check(typeof m.binarySha256 === 'string' && digest.test(m.binarySha256), 'binary-digest')
  check(Number.isSafeInteger(m.binaryBytes) && m.binaryBytes > 0, 'binary-bytes')
  check(typeof m.target === 'string' && /^[a-z0-9_]+-(?:[a-z0-9_]+-)?linux-gnu[a-z0-9]*$/.test(m.target), 'target')
  check(typeof m.compiler === 'string' && /^(?:GCC|(?:[A-Za-z]+ )?clang version )\d+(?:\.\d+){1,3}(?:-\d+)?$/.test(m.compiler), 'compiler')
  check(typeof m.flags === 'string' && /^-O[023s] -lrt$/.test(m.flags), 'unsupported-flags')
  check(typeof m.sizeVersion === 'string' && /^2\.\d+(?:\.\d+)?$/.test(m.sizeVersion), 'size-version')
}

// read is injectable so the same import path can be tested without storing captures.
export function importCoreMark(args, read = readText) {
  try {
    check(args.length <= 1, 'usage')
    const fixture = args[0] === '--fixture'
    if (!args.length) return { ...base, status: 'skipped', reason: 'missing-capture' }
    const json = read(fixture ? new URL('./fixture.json', import.meta.url) : join(args[0], 'manifest.json'))
    check(json.length <= limit && !/[^\x20-\x7e\t\r\n]/.test(json), 'manifest-format')
    const data = JSON.parse(json)
    // Capture metadata needs only plain ASCII strings and unsigned integers.
    // A round trip also catches duplicate keys silently collapsed by JSON.parse.
    if (!fixture) {
      const compact = json.replace(/"[^"]*"|\s+/g, token => token.startsWith('"') ? token : '')
      check(!json.includes('\\') && compact === JSON.stringify(data), 'ambiguous-manifest')
    }
    const m = fixture ? data.manifest : data
    validateBuild(m, fixture)
    const logs = {}
    for (const [role, name] of Object.entries(files)) {
      const capture = m[role]
      const fields = ['exitCode', 'binarySha256', 'stdoutSha256']
      if (role !== 'size') fields.push('argv')
      exactKeys(capture, fields)
      check(capture?.exitCode === 0, role + '-exit')
      check(capture.binarySha256 === m.binarySha256, role + '-binary')
      if (role !== 'size') {
        const argv = [...profiles[role].seeds, 0, 7, 1, 2000]
        check(JSON.stringify(capture.argv) === JSON.stringify(argv), role + '-arguments')
      }
      const raw = fixture ? data[role].join('\n') + '\n' : read(join(args[0], name))
      const hash = createHash('sha256').update(raw, 'latin1').digest('hex')
      check(hash === capture.stdoutSha256, role + '-digest')
      logs[role] = raw
    }
    const perf = parseRun('performance', logs.performance, m)
    const valid = parseRun('validation', logs.validation, m)
    const textBytes = textSection(logs.size, m.binaryBytes)
    if (fixture) return { ...base, status: 'fixture', correct: true }
    return {
      ...base, status: 'measured', correct: true,
      version: m.version, sourceRevision: m.sourceRevision, target: m.target,
      compiler: m.compiler, flags: m.flags, sizeVersion: m.sizeVersion,
      binarySha256: m.binarySha256,
      inputs: { performance: m.performance.argv, validation: m.validation.argv },
      stdoutSha256: Object.fromEntries(Object.keys(files).map(key => [key, m[key].stdoutSha256])),
      timer: 'POSIX CLOCK_REALTIME, 1000 ticks/s, timed region only',
      metrics: {
        performanceWallSeconds: perf.seconds, performanceIterations: perf.iterations,
        validationWallSeconds: valid.seconds, validationIterations: valid.iterations,
        textSectionBytes: textBytes, executableFileBytes: m.binaryBytes
      }
    }
  } catch (error) {
    if (error.code === 'ENOENT') return { ...base, status: 'skipped', reason: 'missing-capture' }
    return { ...base, status: 'failed', reason: error instanceof Invalid ? error.message : 'invalid-capture' }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const report = importCoreMark(process.argv.slice(2))
  console.log(JSON.stringify(report))
  if (report.status === 'failed') process.exitCode = 1
}
