// Public interchange smoke check. No native benchmark or holdout uses this input.
import { pathToFileURL } from 'node:url'

export function max8Fixture(values, starts, expected) {
  const report = {
    schema: 'sloprove-bench-v1', workload: 'max8-v1', variant: 'reference',
    status: 'failed', correct: null, metrics: {}
  }
  const i32 = n => Number.isInteger(n) && n >= -2147483648 && n <= 2147483647
  if (![values, starts, expected].every(Array.isArray) ||
      values.length > 65536 || starts.length < 1 || starts.length > 8192 ||
      expected.length !== starts.length) return report
  for (const value of values) if (!i32(value)) return report
  for (const value of expected) if (!i32(value)) return report

  const maxima = []
  for (const start of starts) {
    if (!Number.isSafeInteger(start) || start < 0 || start > values.length - 8) return report
    let best = values[start]
    for (let j = 1; j < 8; j++) best = Math.max(best, values[start + j])
    maxima.push(best)
  }
  if (!maxima.every((value, i) => value === expected[i])) return { ...report, correct: false }
  return { ...report, status: 'fixture', correct: true, starts, maxima }
}

export function publicMax8() {
  return max8Fixture(
    [6, 7, 8, 0, -1, 5, 2, 3, 4, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1],
    [0, 1, 3, 11, 12], [8, 8, 5, 9, 8]
  )
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const report = publicMax8()
  console.log(JSON.stringify(report))
  if (!report.correct) process.exitCode = 1
}
