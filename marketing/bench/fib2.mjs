// Direct, pin-only wasm32 kernel measurements. No external build steps.
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { writeSync } from 'node:fs'
import { join } from 'node:path'
import { hrtime } from 'node:process'
import { pathToFileURL } from 'node:url'
import { check, Invalid, readText } from './capture.mjs'

const revision = '991f4160d4d6019d00064127d0a50ef905cc057e'
const source = 'eb4e3db8eab1a8100fa3daa3b7584543414b2fcdd6d001725aa4350da46a698a'
const pins = {
  O2: 'e757de609b9a6af88d3a4d4b6b0a6cf32c4f099dd3862773669a300d77d30337',
  Oz: 'bff9238b1d2fc15b0b8adc89f7979da6acf787744af8be872e456beb6afded5a',
  binaryen: 'a2c88ec78ebdcb36f0fc327a46bd5b60994b0dcabc9906ce23ecbc55085a0897'
}
const inputs = [0, 1, 2, 10, 20, 30]
const timedInput = 30
const rounds = 7
const warmups = 5
const repeats = 3
const digest = bytes => createHash('sha256').update(bytes).digest('hex')

export function reference(n) {
  check(Number.isInteger(n) && n >= 0 && n <= 30, 'input')
  let previous = 1
  let current = 1
  for (let i = 2; i <= n; i++) {
    const next = previous + current
    previous = current
    current = next
  }
  return current
}

export function pinned(bytes, name, expected, manifest) {
  const rows = manifest.split('\n').filter(row => row.endsWith('  ' + name))
  check(rows.length === 1 && rows[0] === expected + '  ' + name, 'manifest')
  check(digest(bytes) === expected, 'digest')
  return bytes
}

function load(root, variant) {
  check(Object.hasOwn(pins, variant), 'variant')
  const read = name => readText(join(root, name))
  const manifest = read('SHA256SUMS')
  const verify = (name, hash) => pinned(Buffer.from(read(name), 'latin1'), name, hash, manifest)
  check(read('llvm-rev') === revision + '\n', 'revision')
  verify('fib2.c', source)
  return verify('fib2-' + variant + '.wasm', pins[variant])
}

// The pinned modules have one-byte section sizes. Refuse any other layout.
// Skip payloads by declared length so an end opcode cannot look like section 11.
export function profile(sections) {
  let pos = 0
  let codeBytes
  let customBytes
  for (const id of [1, 3, 5, 7, 10, 0]) {
    check(sections[pos++] === id, 'section-order')
    const size = sections[pos++]
    check(size > 0 && size < 128 && pos + size <= sections.length, 'section-length')
    if (id === 10) codeBytes = size + 2
    if (id === 0) customBytes = size + 2
    pos += size
  }
  check(pos === sections.length, 'extra-section')
  return { code_section_bytes: codeBytes, custom_section_bytes: customBytes }
}

function control(bytes) {
  check(WebAssembly.validate(bytes), 'validation')
  const sizes = profile(bytes.subarray(8))
  const end = bytes.length - sizes.custom_section_bytes
  const prefix = bytes.subarray(0, end - sizes.code_section_bytes)
  const suffix = bytes.subarray(end)
  // Only the unchanged control is available. Never synthesize an optimizer row.
  const copy = Buffer.from(bytes)
  check(WebAssembly.validate(copy) && bytes.equals(copy), 'identity')
  return {
    schema: 'sloprove-wasm-v1', pass: 'elide-zero-active-v1', objective: 'size',
    target: 'wasm', status: 'unchanged', reason: 'no_data', optimizer_run: false,
    input_sha256: digest(bytes), output_sha256: digest(copy),
    input_bytes: bytes.length, output_bytes: copy.length, saved_bytes: 0,
    assumptions: { fresh_zero: false, requires_fresh_zero: false },
    checks: { node_validate_input: true, node_validate_output: true,
      data_count_absent: true, segments: 0, ...sizes,
      outside_code_sha256: digest(Buffer.concat([prefix, suffix])) },
    proof_scope: 'None for fib2. Independent identity control only.'
  }
}

function measure(fn) {
  const start = hrtime.bigint()
  const result = fn()
  return [result, Number(hrtime.bigint() - start)]
}

export function exercise(fib) {
  const expected = reference(timedInput)
  const call = () => fib(timedInput)
  function timed() {
    const [value, ns] = measure(call)
    check(value === expected, 'timed-answer')
    return ns
  }
  const first = timed()
  for (let i = 0; i < warmups; i++) check(call() === expected, 'warmup-answer')
  const warm = Array.from({ length: repeats }, timed)
  const answers = inputs.map(n => fib(n))
  check(answers.every((v, i) => v === reference(inputs[i])), 'vector-answer')
  return { first, warm, answers }
}

function sample(bytes) {
  const [valid, validate] = measure(() => WebAssembly.validate(bytes))
  check(valid, 'validation')
  const [module, compile] = measure(() => new WebAssembly.Module(bytes))
  const [instance, instantiate] = measure(() => new WebAssembly.Instance(module))
  const { answers, ...calls } = exercise(instance.exports.fib)
  return { answers, ns: { validate, compile, instantiate, ...calls } }
}

export function medians(samples) {
  check(samples.length === rounds, 'rounds')
  const result = {}
  for (const key of ['validate', 'compile', 'instantiate', 'first', 'warm']) {
    const values = []
    for (const row of samples) {
      const group = key === 'warm' ? row.warm : [row[key]]
      check(Array.isArray(group) && group.length === (key === 'warm' ? repeats : 1), 'repeats')
      for (const ns of group) {
        check(Number.isSafeInteger(ns) && ns >= 0, 'duration')
        values.push(ns)
      }
    }
    values.sort((a, b) => a - b)
    result[key] = values[Math.floor(values.length / 2)]
  }
  return result
}

export function benchmark(root) {
  const names = Object.keys(pins)
  const builds = names.map(variant => ({
    variant, control: control(load(root, variant)), samples_ns: []
  }))
  const frame = builds[0].control.checks.outside_code_sha256
  check(builds.every(b => b.control.checks.outside_code_sha256 === frame), 'non-code-change')
  const expected = inputs.map(reference)
  // Rotate the starting build each round. Wait for every child to exit.
  for (let round = 0; round < rounds; round++) {
    for (let i = 0; i < builds.length; i++) {
      const build = builds[(round + i) % builds.length]
      const raw = execFileSync(process.execPath, [import.meta.filename, '--sample', build.variant], {
        env: { SLOPROVE_WASM_FIXTURES: root }, timeout: 5000, maxBuffer: 4096,
        stdio: ['ignore', 'pipe', 'pipe'], encoding: 'utf8'
      })
      const { answers, ns } = JSON.parse(raw)
      check(answers.length === inputs.length && answers.every((v, j) => v === expected[j]), 'answers')
      build.answers = answers
      build.samples_ns.push(ns)
    }
  }
  for (const build of builds) build.median_ns = medians(build.samples_ns)
  return {
    schema: 'sloprove-bench-v1', workload: 'llvm-test-suite-Shootout-fib2-wasm32',
    status: 'measured', comparable: false, correct: true,
    revision, source_sha256: source, target: 'wasm32',
    node: process.version, v8: process.versions.v8, os: process.platform, arch: process.arch,
    inputs, expected, timed_input: timedInput, rounds, warmups, repeats, builds
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const root = process.env.SLOPROVE_WASM_FIXTURES
    const args = process.argv.slice(2)
    check(root, 'missing-fixture-directory')
    check(!args.length || (args.length === 2 && args[0] === '--sample'), 'usage')
    if (args.length) writeSync(1, JSON.stringify(sample(load(root, args[1]))) + '\n')
    else console.log(JSON.stringify(benchmark(root), null, 2))
  } catch (error) {
    const reason = error instanceof Invalid ? error.message : 'fixture-or-sample-failed'
    console.log(JSON.stringify({ status: 'failed', correct: null, reason }))
    process.exitCode = 1
  }
}
