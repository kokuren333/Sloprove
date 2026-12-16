import { closeSync, constants, fstatSync, openSync, readSync } from 'node:fs'

const limit = 16 * 1024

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

function textSection(text, binaryBytes, executable) {
  const rows = lines(text)
  check(rows[0] === executable + ' :' && rows[1] === 'section size addr', 'size-header')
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

function validateMetadata(m, fixture) {
  const revision = fixture ? /^fixture$/ : /^[a-f0-9]{40}$/
  const digest = fixture ? /^fixture$/ : /^[a-f0-9]{64}$/
  check(typeof m.sourceRevision === 'string' && revision.test(m.sourceRevision), 'source-revision')
  check(typeof m.binarySha256 === 'string' && digest.test(m.binarySha256), 'binary-digest')
  check(Number.isSafeInteger(m.binaryBytes) && m.binaryBytes > 0, 'binary-bytes')
  check(typeof m.target === 'string' && /^[a-z0-9_]+-(?:[a-z0-9_]+-)?linux-gnu[a-z0-9]*$/.test(m.target), 'target')
  check(typeof m.compiler === 'string' && /^(?:GCC|(?:[A-Za-z]+ )?clang version )\d+(?:\.\d+){1,3}(?:-\d+)?$/.test(m.compiler), 'compiler')
  check(typeof m.sizeVersion === 'string' && /^2\.\d+(?:\.\d+)?$/.test(m.sizeVersion), 'size-version')
}

export { Invalid, check, exactKeys, integer, limit, lines, readText, textSection, validateMetadata }
