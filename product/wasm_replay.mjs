// Test only. Instantiate exclusively the local fixtures whose bytes match our pins.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { closeSync, constants, fstatSync, openSync, readFileSync, readSync } from 'node:fs'
import { join } from 'node:path'

const { sha256 } = JSON.parse(readFileSync(new URL('wasm_fixtures.json', import.meta.url)))
function pinned(name) {
  const file = join(process.env.SLOPROVE_WASM_FIXTURES, name + '.wasm')
  const fd = openSync(file, constants.O_RDONLY | constants.O_NONBLOCK | constants.O_NOFOLLOW)
  try {
    const stat = fstatSync(fd)
    assert(stat.isFile() && stat.size <= 4096)
    const bytes = Buffer.alloc(stat.size)
    assert.equal(readSync(fd, bytes), bytes.length)
    assert.equal(createHash('sha256').update(bytes).digest('hex'), sha256[name])
    assert(WebAssembly.validate(bytes))
    return new WebAssembly.Module(bytes)
  } finally {
    closeSync(fd)
  }
}

const games = ['original', 'pilot', 'normal', 'binaryen'].map(pinned)
function player(module, dirty = false) {
  const memory = new WebAssembly.Memory({ initial: 1, maximum: 1 })
  const ram = Buffer.from(memory.buffer)
  if (dirty) ram[6800] = 1
  let disk = Buffer.alloc(0)
  const events = []

  function bytes(p, n) {
    assert(p >= 0 && n >= 0 && p + n <= ram.length)
    return ram.subarray(p, p + n)
  }
  function call(name, args, data = '', result = null) {
    events.push([name, args, ram.readUInt16LE(20), data, result])
    return result
  }
  const env = {
    memory,
    rect: (...args) => call('rect', args),
    tone: (...args) => call('tone', args),
    text(p, x, y) {
      const end = ram.indexOf(0, p)
      assert(end >= p)
      call('text', [p, x, y], bytes(p, end - p + 1).toString('hex'))
    },
    blit(p, x, y, w, h, flags) {
      const n = Math.ceil(w * h * (flags & 1 ? 2 : 1) / 8)
      call('blit', [p, x, y, w, h, flags], bytes(p, n).toString('hex'))
    },
    diskw(p, n) {
      disk = Buffer.from(bytes(p, n))
      return call('diskw', [p, n], disk.toString('hex'), n)
    },
    diskr(p, n) {
      const copied = disk.copy(bytes(p, n))
      return call('diskr', [p, n], bytes(p, copied).toString('hex'), copied)
    }
  }
  const api = new WebAssembly.Instance(module, { env }).exports
  return {
    ram, events,
    advance(key) {
      events.length = 0
      if (key === null) return api.start()
      ram[22] = key
      ram.fill(0, 160, 6560)
      return api.update()
    }
  }
}

// A host breaking the precondition distinguishes the pair before start.
assert.equal(player(games[0], true).ram[6800], 0)
assert.equal(player(games[1], true).ram[6800], 1)

function replay(seed) {
  const [source, ...others] = games.map(m => player(m))
  const digest = createHash('sha256')
  let calls = 0
  let changed = 0
  function compare() {
    const trace = JSON.stringify(source.events)
    for (const peer of others) {
      assert(source.ram.equals(peer.ram))
      assert.equal(JSON.stringify(peer.events), trace)
    }
    calls += source.events.length
    digest.update(source.ram).update(trace)
  }
  compare()
  let state = seed
  for (let tick = -1; tick < 1024; tick++) {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    const key = tick < 0 ? null : seed === 0 ? 0 : [0, 1, 2, 16, 32, 64, 128, 0][state >>> 29]
    // Ignore the input and framebuffer regions when measuring game changes.
    const before = Buffer.from(source.ram.subarray(6560))
    const result = source.advance(key)
    for (const peer of others) assert.equal(peer.advance(key), result)
    compare()
    if (tick >= 0 && !before.equals(source.ram.subarray(6560))) changed++
  }
  assert(changed > 0 && calls > 0)
  return { seed, changed, calls, sha256: digest.digest('hex') }
}

const runs = [0, 1, 287, 1031].map(replay)
assert.equal(new Set(runs.map(run => run.sha256)).size, runs.length)

const kernels = ['fib2-O2', 'fib2-Oz', 'fib2-binaryen'].map(name =>
  new WebAssembly.Instance(pinned(name)).exports.fib)
let a = 1, b = 1
for (let n = 0; n <= 20; n++) {
  for (const fib of kernels) assert.equal(fib(n), a)
  ;[a, b] = [b, a + b]
}
console.log(JSON.stringify({ runs, dirty_detected: true, fib_checks: 21 * kernels.length }))
