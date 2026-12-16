"""Offline controls. The aggregate launcher separately builds the real Lean fixture."""
from hashlib import sha256
import unittest

import aggregate as bench
from oracle import HELD_OUT


# Fixture order deliberately differs from prompt order.
DECISIONS = dict(zip(HELD_OUT, ["replace"] * 4 + ["keep"] * 4 + ["refuse"], strict=True))
EXPECTED = "01010100110011010"


class Max8(unittest.TestCase):
    def test_rightmost_and_absolute_index(self):
        self.assertEqual(bench.reuse([9, 0, 0, 0, 0, 0, 0, 9, 0], 0, 1), 1)
        low, high = -(1 << 31), (1 << 31) - 1
        stream = [low, high] + [low] * 6 + [high, low]
        self.assertEqual(bench.rightmost(stream, 1), (high, 8))
        self.assertEqual(bench.reuse(stream, 1, 0), 0)  # End is exclusive.
        self.assertEqual(bench.reuse(stream, 1, 2), 1)
        self.assertEqual(bench.rightmost([low] * 8, 0), (low, 7))

    def test_value_equality_is_neither_required_nor_sufficient(self):
        self.assertEqual(bench.reuse([0, 8] + [0] * 6 + [9], 0, 1), 1)
        self.assertEqual(bench.reuse([8] + [0] * 7 + [8], 0, 1), 0)

    def test_all_binary_windows_and_forward_shifts(self):
        for mask in range(256):
            stream = [(mask >> i) & 1 for i in range(8)] + [2] * 8
            last = mask.bit_length() - 1 if mask else 7
            for shift in range(9):
                for rule in (bench.reuse, bench.fixed_reuse):
                    self.assertEqual(rule(stream, 0, shift), int(last >= shift))

    def test_bad_ranges_and_types(self):
        for rule in (bench.reuse, bench.fixed_reuse):
            for bad in (-1, 2, True, 0.0):
                for pair in ((bad, 0), (0, bad)):
                    with self.assertRaises(RuntimeError):
                        rule([0] * 9, *pair)
            with self.assertRaises(RuntimeError):
                rule([0] * 7, 0, 0)
            for bad in (True, 1.0, -(1 << 31) - 1, 1 << 31):
                with self.assertRaises(RuntimeError):
                    rule([0] * 8 + [bad], 0, 1)


class Aggregate(unittest.TestCase):
    def setUp(self):
        self.data = bench.load_fixture()
        self.rows = self.data["observations"]
        self.cases, self.stream, self.pairs = bench.inputs(self.data)
        self.expected, self.verdicts = bench.reference(
            DECISIONS, self.cases, self.stream, self.pairs)

    def test_replay(self):
        report = bench.replay(self.data, DECISIONS)
        self.assertEqual(self.expected, EXPECTED)
        self.assertEqual(report["reference"], report["deterministic"]["output"])
        self.assertEqual(report["enumeration"], {"bit_attempts": 34, "bit_hits": 17})
        self.assertEqual(report["max8"]["maxima"], [8, 8, 5, 9, 8])
        self.assertEqual(report["status"], "fixture")
        self.assertEqual(report["metrics"], {})
        rows = report["observations"]
        self.assertEqual([r["correct"] for r in rows], [None, False, False, True])
        self.assertIsNone(rows[0]["scores"])
        self.assertEqual(rows[0]["supervisor_usage"]["output_tokens"], 32)
        fields = ("rv_correct", "max8_correct", "direct", "false_reuse")
        self.assertEqual([tuple(row["scores"][k] for k in fields) for row in rows[1:]],
                         [(4, 4, 3, 0), (4, 5, 4, 2), (9, 8, 8, 0)])

    def test_whole_reply_only(self):
        self.assertEqual(bench.parse_reply(" \t" + EXPECTED + "\n"), EXPECTED)
        for bad in (None, 0, True, [], b"1" * 17, "", EXPECTED[:-1], EXPECTED + "1",
                    "answer " + EXPECTED, EXPECTED + "\nend", "1\n" + EXPECTED[1:],
                    "0 " + EXPECTED[2:], "2" + EXPECTED[1:], "０" + EXPECTED[1:]):
            self.assertIsNone(bench.score(bad, EXPECTED, self.verdicts))

    def test_each_single_bit_error(self):
        for i, bit in enumerate(EXPECTED):
            changed = EXPECTED[:i] + str(1 - int(bit)) + EXPECTED[i + 1:]
            result = bench.score(changed, EXPECTED, self.verdicts)
            self.assertEqual(result["rv_correct"], 9 - (i < 9))
            self.assertEqual(result["direct"], 8 - (i < 9 and i != 2))
            self.assertEqual(result["max8_correct"], 8 - (i >= 9))
            self.assertEqual(result["false_reuse"], int(i >= 9 and bit == "0"))
            with self.assertRaisesRegex(RuntimeError, "counts"):
                bench.replay_row(dict(self.rows[-1], output=changed), EXPECTED, self.verdicts)

    def test_refusal_cannot_be_kept_even_with_same_bit(self):
        wrong = {**DECISIONS, (True, 1): "keep"}
        with self.assertRaisesRegex(RuntimeError, "Lean decision"):
            bench.replay(self.data, wrong)

    def test_digest_pinned_independently(self):
        task = self.data["task"] + "\n"
        for data in (dict(self.data, sha256="0" * 64), dict(self.data, task=task),
                     dict(self.data, task=task, sha256=sha256(task.encode()).hexdigest())):
            with self.assertRaisesRegex(RuntimeError, "digest"):
                bench.replay(data, DECISIONS)

    def test_reject_record_disagreement(self):
        for changes in ({"valid": False}, {"valid": 1}, {"output": "x" + EXPECTED},
                        {"rv_correct": 8}, {"max8_correct": 9}, {"direct": 9},
                        {"false_reuse": 1}, {"false_reuse": False}):
            with self.assertRaises(RuntimeError):
                bench.replay_row(dict(self.rows[-1], **changes), EXPECTED, self.verdicts)
        for changes in ({"rv_correct": 0}, {"output": "not binary"}, {"valid": True}):
            with self.assertRaises(RuntimeError):
                bench.replay_row(dict(self.rows[0], **changes), EXPECTED, self.verdicts)

    def test_preserve_observations_even_when_scores_match(self):
        for rows in (self.rows[:-1], self.rows[::-1], self.rows + self.rows[:1],
                     [dict(self.rows[0], seconds=0)] + self.rows[1:],
                     [dict(self.rows[0], usage={})] + self.rows[1:]):
            with self.assertRaisesRegex(RuntimeError, "observations changed"):
                bench.replay(dict(self.data, observations=rows), DECISIONS)


if __name__ == "__main__":
    unittest.main()
