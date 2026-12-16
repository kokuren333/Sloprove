// Offline native LLVM test-suite import. Never interpret lit output as commands.
import { createHash } from 'node:crypto'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { Invalid, check, exactKeys, limit, lines, readText, textSection, validateMetadata } from './capture.mjs'

const files = ['results.json', 'run.time', 'run.out', 'fib2.reference_output', 'size.log']
const directory = 'SingleSource/Benchmarks/Shootout'
const program = 'Shootout-fib2'
const name = `test-suite :: ${directory}/${program}.test`
const base = {
  schema: 'sloprove-bench-v1', workload: 'llvm-test-suite-Shootout-fib2', variant: 'reference',
  correct: null, metrics: {}, comparable: false,
  verification: 'Single native lit capture consistency only. Independent supervisor review required.'
}

// Python lit emits escaped output and floating point values, including 1.0.
// Count key tokens outside strings before accepting JSON.parse's last-key wins.
function parseJSON(raw) {
  check(raw.length <= limit && !/[^\x20-\x7e\t\n\r]/.test(raw), 'json-format')
  let keys = 0
  const value = JSON.parse(raw, (_, item) => {
    if (item && typeof item === 'object' && !Array.isArray(item)) keys += Object.keys(item).length
    if (typeof item === 'number') check(Number.isFinite(item), 'nonfinite-number')
    return item
  })
  for (const [token] of raw.matchAll(/"(?:[^"\\]|\\.)*"(?:\s*:)?/g)) {
    if (token.endsWith(':')) keys--
  }
  check(keys === 0, 'duplicate-key')
  return value
}

function validateManifest(m, fixture) {
  exactKeys(m, ['kind', 'sourceRevision', 'target', 'compiler', 'flags', 'linkFlags',
    'litVersion', 'llvmSizeVersion', 'sizeVersion', 'binaryBytes', 'binarySha256',
    'afterLitSha256', 'afterSizeSha256', 'litExit', 'sizeExit', 'sha256'])
  check(m.kind === (fixture ? 'fixture' : 'capture'), 'kind')
  validateMetadata(m, fixture)
  check(m.binarySha256 === m.afterLitSha256 && m.binarySha256 === m.afterSizeSha256, 'binary-mismatch')
  check(m.litExit === 0 && m.sizeExit === 0, 'tool-exit')
  check(typeof m.flags === 'string' &&
    /^-O[023s] -DNDEBUG -Wno-error=incompatible-pointer-types$/.test(m.flags) &&
    m.linkFlags === m.flags.slice(0, 3) + ' -DNDEBUG -lm', 'unsupported-flags')
  check(typeof m.llvmSizeVersion === 'string' && /^\d+\.\d+\.\d+$/.test(m.llvmSizeVersion), 'llvm-size-version')
  exactKeys(m.sha256, files)
}

// Only the single native timeit + fpcmp form. Paths are compared in memory,
// never opened or returned. Neither a PASS alone nor a dry run is evidence.
function validateCommands(output) {
  check(typeof output === 'string', 'lit-output')
  const commands = output.trim().split('\n')
  const root = /^([\w.+/-]+)\/tools\/timeit-target /.exec(commands[0])?.[1]
  check(root && commands.length === 2, 'lit-output')
  const dir = `${root}/${directory}`
  const temp = `${dir}/Output/${program}.test`
  const runner = `${root}/tools/timeit-target --timeout 7200`
  const args =
    ' --limit-core 0 --limit-cpu 7200 --limit-file-size 209715200 --limit-rss-size 838860800' +
    ` --append-exitstatus --redirect-output ${temp}.out --redirect-input /dev/null` +
    ` --chdir ${dir} --summary ${temp}.time ${dir}/${program}`
  check(commands[0] === runner + args || commands[0] === runner + ' --report-counters' + args, 'lit-run')
  check(commands[1] === `${root}/tools/fpcmp-target ${temp}.out ${dir}/fib2.reference_output`, 'lit-verify')
}

function timing(raw, metrics) {
  const rows = lines(raw)
  check(rows[0] === 'exit 0' && [4, 6].includes(rows.length), 'timeit-summary')
  const [wallSeconds, userCpuSeconds, systemCpuSeconds] = ['real', 'user', 'sys'].map((key, i) => {
    const [label, value, extra] = rows[i + 1].split(' ')
    check(label === key && extra === undefined && /^\d+\.\d{4}$/.test(value) &&
      Number(value) <= 7200 && (key === 'sys' || Number(value) > 0), 'timeit-' + key)
    return Number(value)
  })
  check(metrics.exec_time === userCpuSeconds, 'exec-time')
  // This single-threaded workload may round each summary field by 0.00005 s.
  check(userCpuSeconds + systemCpuSeconds <= wallSeconds + 0.00015, 'cpu-wall-disagreement')
  for (const [i, key] of ['instructions', 'cycles'].entries()) {
    const count = metrics['exec_' + key]
    if (rows.length === 6) {
      check(Number.isSafeInteger(count) && count >= 0 && rows[4 + i] === key + ' ' + count, 'counters')
    } else check(count === undefined, 'counters')
  }
  return { wallSeconds, userCpuSeconds, systemCpuSeconds }
}

function validateLogs(m, logs) {
  const lit = parseJSON(logs['results.json'])
  const version = lit.__version__
  check(Array.isArray(version) && version.length === 3 &&
    version.every(n => Number.isSafeInteger(n) && n >= 0) && version[0] > 0 &&
    version.join('.') === m.litVersion, 'lit-version')
  check(Array.isArray(lit.tests) && lit.tests.length === 1, 'test-count')
  const test = lit.tests[0]
  check(test.name === name && test.code === 'PASS', 'lit-result')
  validateCommands(test.output)
  check(test.metrics && typeof test.metrics === 'object', 'lit-metrics')
  const times = timing(logs['run.time'], test.metrics)
  // The native default has f(0) = f(1) = 1. Compute f(43) iteratively.
  let a = 1, b = 1
  for (let n = 0; n < 43; n++) [a, b] = [b, a + b]
  check(logs['fib2.reference_output'] === a + '\nexit 0\n', 'reference')
  check(logs['run.out'] === logs['fib2.reference_output'], 'answer')
  const textSectionBytes = textSection(logs['size.log'], m.binaryBytes, program)
  check(test.metrics.size === m.binaryBytes && test.metrics['size..text'] === textSectionBytes &&
    !Object.hasOwn(test.metrics, 'size.__text'), 'lit-size')
  return { ...times, textSectionBytes, executableFileBytes: m.binaryBytes }
}

export function importLLVM(args, read = readText) {
  try {
    check(args.length <= 1, 'usage')
    if (!args.length) return { ...base, status: 'skipped', reason: 'missing-capture' }
    const fixture = args[0] === '--fixture'
    const data = parseJSON(read(fixture ? new URL('./llvm-fixture.json', import.meta.url) :
      join(args[0], 'manifest.json')))
    const m = fixture ? data.manifest : data
    validateManifest(m, fixture)
    const logs = {}
    for (const file of files) {
      const raw = fixture ? (file === 'results.json' ? JSON.stringify(data[file]) : data[file]) :
        read(join(args[0], file))
      check(createHash('sha256').update(raw, 'latin1').digest('hex') === m.sha256[file], 'file-digest')
      logs[file] = raw
    }
    const metrics = validateLogs(m, logs)
    if (fixture) return { ...base, status: 'fixture', correct: true }
    return {
      ...base, status: 'measured', correct: true,
      sourceRevision: m.sourceRevision, litVersion: m.litVersion, target: m.target,
      compiler: m.compiler, flags: m.flags, linkFlags: m.linkFlags,
      sizeVersion: m.sizeVersion, llvmSizeVersion: m.llvmSizeVersion,
      inputs: { test: name, argv: [], n: 43 }, binarySha256: m.binarySha256,
      sha256: m.sha256, timer: 'LLVM timeit native process, one RUN', metrics
    }
  } catch (error) {
    if (error.code === 'ENOENT') return { ...base, status: 'skipped', reason: 'missing-capture' }
    return { ...base, status: 'failed', reason: error instanceof Invalid ? error.message : 'invalid-capture' }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const report = importLLVM(process.argv.slice(2))
  console.log(JSON.stringify(report))
  if (report.status === 'failed') process.exitCode = 1
}
