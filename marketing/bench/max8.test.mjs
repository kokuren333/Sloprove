import assert from 'node:assert/strict'
import { test } from 'node:test'
import { max8Fixture, publicMax8 } from './max8.mjs'

const min = -2147483648
const max = 2147483647

test('common public oracle and interchange fields', () => {
  assert.deepEqual(publicMax8(), {
    schema: 'sloprove-bench-v1', workload: 'max8-v1', variant: 'reference',
    status: 'fixture', correct: true, metrics: {},
    starts: [0, 1, 3, 11, 12], maxima: [8, 8, 5, 9, 8]
  })
})

test('eight signed values, extremes, ties and repeated requests', () => {
  const values = [...Array(8).fill(min), -1, -1, max, max]
  const expected = [max, min, -1, -1, max]
  const result = max8Fixture(values, [4, 0, 2, 2, 3], expected)
  assert.deepEqual(result.maxima, expected)
})

test('invalid ranges, invalid i32s and wrong answers publish no prefix', () => {
  const values = Array(8).fill(-1)
  const rejected = [
    ...[-1, 0.5, 1, 2 ** 53, null, '0'].map(start => max8Fixture(values, [0, start], [-1, -1])),
    ...[min - 1, max + 1, 0.1, NaN].map(n => max8Fixture([...values, n], [0], [-1])),
    max8Fixture(values.slice(1), [0], [-1]),
    max8Fixture(values, Array(8193).fill(0), Array(8193).fill(-1)),
    max8Fixture(Array(65537).fill(1), [0], [1]),
    max8Fixture(values, [0], []),
    max8Fixture(values, [0], [0])
  ]
  assert.equal(rejected.at(-1).correct, false)
  for (const result of rejected) {
    assert.equal(result.status, 'failed')
    assert.equal(Object.hasOwn(result, 'maxima'), false)
    assert.deepEqual(result.metrics, {})
  }
})
