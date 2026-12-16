// Inspection of the four pinned layouts only. Never compile or run bytes here.
import { check } from './capture.mjs'

export const page = 65536

function cursor(bytes) {
  let at = 0
  function take(n) {
    check(at + n <= bytes.length, 'truncated')
    const part = bytes.subarray(at, at + n)
    at += n
    return part
  }
  function byte() { return take(1)[0] }
  function size() {
    const lo = byte()
    if (lo < 128) return lo
    const hi = byte()
    check(hi > 0 && hi < 128, 'size-encoding')
    return (lo & 127) + 128 * hi
  }
  return { take, byte, size, position: () => at, done: () => check(at === bytes.length, 'trailing') }
}

export function segments(payload) {
  const c = cursor(payload)
  const count = c.byte()
  check(count === 2 || count === 3, 'segment-count')
  const rows = Array.from({ length: count }, () => {
    check(c.byte() === 0 && c.byte() === 0x41, 'active-constant')
    // Positive, minimal two-byte signed LEB in this address range.
    const offset = c.size()
    check(offset >= 128 && offset < 8192 && c.byte() === 11, 'offset')
    return { offset, bytes: c.take(c.size()) }
  })
  c.done()
  return rows
}

// Body ordinals exclude imports. Include each body's own length prefix.
export function bodies(section) {
  const frame = cursor(section)
  check(frame.byte() === 10, 'code-id')
  const payload = frame.take(frame.size())
  frame.done()
  const c = cursor(payload)
  check(c.byte() === 9, 'body-count')
  const rows = Array.from({ length: 9 }, () => {
    const start = c.position()
    check(c.take(c.size()).length > 0, 'empty-body')
    return payload.subarray(start, c.position())
  })
  c.done()
  return rows
}

export function layout(bytes) {
  const c = cursor(bytes)
  check(c.take(8).toString('hex') === '0061736d01000000', 'header')
  const sections = {}
  let writes
  // Refuse section 12 even if unused. Validation separately excludes
  // instructions with data indices in its absence.
  for (const id of [1, 2, 3, 6, 7, 10, 11, 0]) {
    const start = c.position()
    check(c.byte() === id, 'section-order')
    const payload = c.take(c.size())
    if (id === 11) writes = segments(payload)
    sections[id] = bytes.subarray(start, c.position())
  }
  c.done()
  return { sections, writes }
}

export function requireEligible(writes, host, facts) {
  check(facts?.fresh_zero === true && facts.no_index_uses === true &&
    facts.active_only === true, 'unknown-eligibility')
  check(Buffer.isBuffer(host) && host.length === page && Array.isArray(writes) &&
    writes.length === 3, 'profile')
  for (const row of writes) {
    check(Number.isInteger(row?.offset) && row.offset >= 0 && Buffer.isBuffer(row.bytes) &&
      row.offset + row.bytes.length <= page, 'bounds')
  }
  const last = writes[2]
  const end = last.offset + last.bytes.length
  for (const prior of writes.slice(0, 2)) {
    check(prior.offset + prior.bytes.length <= last.offset || prior.offset >= end, 'overlap')
  }
  check(last.offset === 6800 && last.bytes.length === 272 &&
    last.bytes.every(b => b === 0), 'zero-segment')
  check(host.subarray(last.offset, end).every(b => b === 0), 'dirty-host')
}

export function compareLayouts({ original, pilot, normal, binaryen }) {
  const same = (left, right, id) => left.sections[id].equals(right.sections[id])
  for (const variant of [pilot, normal, binaryen]) {
    for (const id of [1, 2, 3, 6, 7, 0]) check(same(original, variant, id), 'outside-code-data')
  }
  check(same(original, pilot, 10) && same(normal, binaryen, 10) &&
    same(original, normal, 11), 'unexpected-delta')
  check(original.writes.length === 3 && pilot.writes.length === 2 &&
    binaryen.writes.length === 2, 'cut')
  return [0, 1].map(i => {
    const { offset, bytes } = original.writes[i]
    const retained = pilot.writes[i]
    const trimmed = binaryen.writes[i]
    check(offset === [6560, 6736][i] && bytes.length === [169, 56][i] &&
      retained.offset === offset && retained.bytes.equals(bytes), 'retained')
    check(trimmed.offset === offset && trimmed.bytes.equals(bytes.subarray(0, -1)) &&
      bytes.at(-1) === 0, 'trim')
    return offset + bytes.length - 1
  })
}
