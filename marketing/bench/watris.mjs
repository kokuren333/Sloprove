import { createHash } from 'node:crypto'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { check, Invalid, readText } from './capture.mjs'
import { pinned } from './fib2.mjs'
import { bodies, compareLayouts, layout, page, requireEligible } from './watris-layout.mjs'

const revision = 'a79314df03c7c859239f81a3958152c09c3aeaf9'
const sources = {
  'main.c': '5a8ea6766d7b6465e83cf4c4265ed8ad31b9b28799318b63b798335393cbee48',
  'utils.c': 'bdd00db059dafd44f6e2e9ec99997c3a8b646f5412f42fc5b1962e4cb96ac683',
  'utils.h': 'acebd1eef0d517f1f9bb664aa813f927b1cc4be1d484e93af7e2a60c42e828b6',
  'wasm4.h': '498728f6ee5aa0be94a51fb14cb16daee3f0eed22e6e8ff8b73dfff3d72f1db0'
}
const pins = {
  original: '86704bb0cd1c6f56d6f3de0c49af77a6011a15ad0e545132535894e470b1eca2',
  pilot: 'b04b9be52dbda4c9902390048450db0cbb6c22d25d7a4e6a7d6751ea44f29f74',
  normal: 'f663079d958225b7aa4dac92302df177cb700d66b3a294aeb9c1940a28186ea0',
  binaryen: '0aa0223b66c5e3f59e14c1bdad6e1457f95690aa7acd549d7eaff3e5dcae9d03'
}
const variants = Object.keys(pins)
const updates = 1024
const seeds = [1, 17, 257, 65537]
const imports = ['blit', 'diskw', 'tone', 'diskr', 'rect', 'text']

function load(root) {
  check(root, 'missing-fixture-directory')
  const read = name => readText(join(root, name))
  const manifest = read('SHA256SUMS')
  const verify = (name, sha) => pinned(Buffer.from(read(name), 'latin1'), name, sha, manifest)
  check(read('upstream') === revision + '\n', 'revision')
  for (const [name, sha] of Object.entries(sources)) verify(name, sha)
  const builds = {}
  for (const name of variants) {
    const bytes = verify(name + '.wasm', pins[name])
    builds[name] = { ...layout(bytes), bytes }
  }
  for (const build of Object.values(builds)) {
    check(WebAssembly.validate(build.bytes), 'validation')
    build.module = new WebAssembly.Module(build.bytes)
  }
  return builds
}

// Capture pointed-to bytes now. The same scratch address can serve several
// different text calls before the module returns to the host.
export function shim(bytes) {
  const calls = []
  let disk = Buffer.alloc(0)
  function slice(ptr, n) {
    check(ptr >= 0 && n >= 0 && ptr + n <= bytes.length, 'pointer')
    return bytes.subarray(ptr, ptr + n)
  }
  function call(name, args) {
    check(calls.length < 256, 'call-budget')
    const [ptr, size] = args
    let payload = ''
    let result
    let colors
    if (name === 'blit' || name === 'text' || name === 'rect') {
      colors = bytes.readUInt16LE(0x14)
    }
    if (name === 'blit') {
      check(args[3] === 8 && args[4] === 8 && args[5] === 0, 'sprite')
      payload = slice(ptr, 8).toString('hex')
    } else if (name === 'text') {
      const end = slice(ptr, Math.min(32, bytes.length - ptr)).indexOf(0)
      check(end >= 0, 'text')
      payload = slice(ptr, end + 1).toString('hex')
    } else if (name === 'diskr' || name === 'diskw') {
      check(size === 4, 'disk-size')
      const data = slice(ptr, size)
      if (name === 'diskw') disk = Buffer.from(data)
      else disk.copy(data)
      result = disk.length
      payload = disk.toString('hex')
    }
    calls.push([name, args, colors, payload, result])
    return result
  }
  const env = Object.fromEntries(imports.map(name => [name, (...args) => call(name, args)]))
  return { env, calls }
}

function instantiate(build, { writes, facts, dirty }) {
  const memory = new WebAssembly.Memory({ initial: 1, maximum: 1 })
  const bytes = Buffer.from(memory.buffer)
  check(bytes.length === page && bytes.every(b => b === 0), 'initial-page')
  if (dirty === undefined) requireEligible(writes, bytes, facts)
  else bytes[dirty] = 1 // Isolated counterexamples only, never admitted to replay.
  const expected = Buffer.from(bytes)
  for (const row of build.writes) row.bytes.copy(expected, row.offset)
  const { env, calls } = shim(bytes)
  const instance = new WebAssembly.Instance(build.module, { env: { ...env, memory } })
  check(bytes.equals(expected) && calls.length === 0, 'initialization')
  return { bytes, calls, game: instance.exports }
}

export function compareStep(reference, candidate) {
  check(reference.bytes.equals(candidate.bytes), 'memory-divergence')
  check(JSON.stringify(reference.calls) === JSON.stringify(candidate.calls), 'call-divergence')
}

// Single-byte host probes stop before the exported start can erase a difference.
export function checkInitialDelta(original, pilot, offset) {
  check(original.length === page && pilot.length === page, 'probe-page')
  check(Number.isInteger(offset) && offset >= 6799 && offset <= 7072, 'probe-offset')
  const inside = offset >= 6800 && offset < 7072
  check(original[offset] === (inside ? 0 : 1) && pilot[offset] === 1, 'probe-byte')
  check(original.subarray(0, offset).equals(pilot.subarray(0, offset)) &&
    original.subarray(offset + 1).equals(pilot.subarray(offset + 1)), 'probe-extra-difference')
}

function initializationSweep({ original, pilot }, facts) {
  const fresh = { writes: original.writes, facts }
  compareStep(instantiate(original, fresh), instantiate(pilot, fresh))
  let single = 0
  const equal = []
  for (let dirty = 6799; dirty <= 7072; dirty++) {
    const a = instantiate(original, { dirty })
    const b = instantiate(pilot, { dirty })
    checkInitialDelta(a.bytes, b.bytes, dirty)
    if (a.bytes[dirty] !== b.bytes[dirty]) single++
    else equal.push(dirty)
  }
  return { fresh_equal: true, injected_byte: 1, single_difference_pairs: single,
    equal_adjacent_offsets: equal }
}

function replay(builds, seed, facts) {
  const states = variants.map(name => instantiate(builds[name], { writes: builds.original.writes, facts }))
  const ref = states[0]
  const hash = createHash('sha256')
  const counts = Object.fromEntries(imports.map(name => [name, 0]))
  let changed = 0
  let state = seed
  const before = Buffer.alloc(page)
  for (let step = -2; step < updates; step++) {
    let input = 0
    if (step >= 0) {
      state = (Math.imul(1664525, state) + 1013904223) >>> 0
      input = [0, 1, 2, 16, 32, 64, 128, 0][state >>> 29]
    }
    for (const s of states) {
      if (step === -1) s.game.start()
      if (step >= 0) {
        s.bytes[0x16] = input
        if (s === ref) s.bytes.copy(before)
        s.game.update()
      }
      if (s !== ref) compareStep(ref, s)
    }
    if (step >= 0 && !before.equals(ref.bytes)) changed++
    for (const [name] of ref.calls) counts[name]++
    hash.update(JSON.stringify([step, input, ref.calls]) + '\n').update(ref.bytes)
    for (const s of states) s.calls.length = 0
  }
  check(changed > 0 && counts.blit > 0 && counts.text > 0 && counts.diskr === 1, 'inactive')
  return { seed, changed_updates: changed, calls: counts, trace_sha256: hash.digest('hex') }
}

function counterexample(builds, offset) {
  const states = variants.map(name => instantiate(builds[name], { dirty: offset }))
  const reference = states[0]
  const different = () => variants.filter((_, i) => !reference.bytes.equals(states[i].bytes))
  const atInit = different()
  const expected = offset < 6800 ? ['binaryen'] : ['pilot', 'binaryen']
  check(atInit.join() === expected.join() && reference.bytes[offset] === 0, 'dirty-control')
  for (const s of states) s.game.start()
  return { offset, different_at_init: atInit, different_after_start: different() }
}

export function benchmark(root, freshZero) {
  check(freshZero === true, 'fresh-zero-required')
  const builds = load(root)
  const tails = compareLayouts(builds)
  const baseline = bodies(builds.binaryen.sections[10])
  const changedBodies = bodies(builds.pilot.sections[10]).flatMap((body, i) =>
    body.equals(baseline[i]) ? [] : [{
      ordinal: i, pilot_bytes: body.length, binaryen_bytes: baseline[i].length
    }])
  const facts = { fresh_zero: freshZero, active_only: true, no_index_uses: true }
  const sweep = initializationSweep(builds, facts)
  const runs = seeds.map(seed => replay(builds, seed, facts))
  const controls = [...tails, 6800, 7071].map(i => counterexample(builds, i))
  const sizes = variants.map(name => {
    const { bytes, sections } = builds[name]
    return { name, sha256: pins[name], bytes: bytes.length, validated: true,
      code_bytes: sections[10].length, data_bytes: sections[11].length }
  })
  return {
    schema: 'sloprove-wasm-v1', pass: 'elide-zero-active-v1', objective: 'size',
    target: 'wasm32', workload: 'watris', status: 'changed', optimizer_run: false,
    revision, source_sha256: sources, node: process.version, v8: process.versions.v8,
    os: process.platform, arch: process.arch,
    input_sha256: pins.original, output_sha256: pins.pilot,
    input_bytes: sizes[0].bytes, output_bytes: sizes[1].bytes,
    saved_bytes: sizes[0].bytes - sizes[1].bytes,
    assumptions: { fresh_zero: true, requires_fresh_zero: true },
    checks: { node_validate_input: true, node_validate_output: true,
      data_count_absent: true, removed_index: 2, offset: 6800, zero_bytes: 272,
      memory_bytes: page, updates_per_seed: updates, checkpoints_per_seed: updates + 2,
      full_memory_equal: true, ordered_calls_equal: true, runs, dirty_controls: controls,
      initialization_sweep: sweep },
    sizes, pilot_vs_binaryen: { changed_bodies: changedBodies, trimmed_zero_offsets: tails },
    proof_scope: 'Conditional ordered initialization and fixed byte frames only. No gameplay or host proof.',
    research_revision: 'a86b4196aee71486a633df3231eefb68f76b4834',
    enforcement: { product_cli_run: false, lean_run: false, host_page_checked: true }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    check(process.argv.length === 3 && process.argv[2] === '--fresh-zero', 'usage')
    console.log(JSON.stringify(benchmark(process.env.SLOPROVE_WASM_FIXTURES, true), null, 2))
  } catch (error) {
    const reason = error instanceof Invalid ? error.message : 'fixture-or-replay-failed'
    console.log(JSON.stringify({ status: 'failed', reason }))
    process.exitCode = 1
  }
}
