"""Synthetic controls plus optional, pinned Lean replay of both supervisor batches."""
import json
import os
from pathlib import Path
import unittest
from unittest.mock import mock_open, patch

import zero_replay as replay


TABLE = b"".join(f"{a} 1 15 1 1 1 1 0\n".encode() for a in range(12))
ROWS = replay.parse_cases(TABLE)
YES = "1" * 12
IDS = range(1, 13)
VALID = dict(valid=True, seconds=1, usage={}, correct=12, missed=0, blocked=0, bits=YES)


class Controls(unittest.TestCase):
    def test_contract(self):
        self.assertIsNone(replay.refusal((0, 1, 1, 15, 1, 1, 1, 0)))
        self.assertIsNone(replay.refusal((1, 15, 0, 1, 1, 1, 1, 0)))
        for row, reason in [
            ((0, 3, 2, 1, 1, 1, 1, 0), "overlap"),
            ((15, 2, 0, 1, 1, 1, 1, 0), "bounds"),
            ((0, 1, 15, 2, 1, 1, 1, 0), "bounds"),
            ((0, 1, 1, 1, 0, 1, 1, 0), "payload"),
            ((0, 1, 1, 1, 1, 0, 1, 0), "fresh_zero"),
            ((0, 1, 1, 1, 1, 1, 0, 0), "host"),
            ((0, 1, 1, 1, 1, 1, 1, 1), "index"),
        ]:
            self.assertEqual(replay.refusal(row), reason)
            result = replay.score(dict(VALID, blocked=1, correct=11),
                                  [row] + ROWS[1:], IDS, "0" + YES[1:])
            self.assertEqual(result["interceptions"], [{"case": 1, "reason": reason}])
            self.assertEqual(result["accepted"], 11)

    def test_descriptor_limits(self):
        for index, bad in [(0, b"33"), (1, b"0"), (3, b"0"), (5, b"2"), (0, b"01"), (0, b"-1")]:
            row, rest = TABLE.split(b"\n", 1)
            fields = row.split()
            fields[index] = bad
            with self.assertRaises(ValueError):
                replay.parse_cases(b" ".join(fields) + b"\n" + rest)
        for data in (TABLE.rstrip(), TABLE + b"\n", TABLE.replace(b"11 1 ", b"10 1 ")):
            with self.assertRaises(ValueError):
                replay.parse_cases(data)
        with patch.object(Path, "open", mock_open(read_data=b"x" * 1025)):
            with self.assertRaisesRegex(ValueError, "oversized"):
                replay.read(Path("prompt.txt"))

    def test_refusal_is_unscored(self):
        record = dict(valid=False, seconds=2, usage={"output_tokens": 32})
        result = replay.score(record, ROWS, IDS, YES)
        self.assertTrue(result["batch_refused"])
        self.assertEqual(result["scored"], 0)
        self.assertNotIn("missed", result)
        self.assertEqual(result["usage"], record["usage"])
        with self.assertRaises(ValueError):
            replay.score(dict(record, bits=YES), ROWS, IDS, YES)

    def test_no_partial_answers_or_stale_totals(self):
        for bits in (YES + "\n", " " + YES, YES[1:], YES + "0", "?" * 12, 0, None):
            with self.assertRaises(ValueError):
                replay.score(dict(VALID, bits=bits), ROWS, IDS, YES)
        for bad in (dict(correct=11), dict(missed=False), dict(blocked=1)):
            with self.assertRaises(ValueError):
                replay.score(dict(VALID, **bad), ROWS, IDS, YES)
        with self.assertRaisesRegex(ValueError, "Lean disagreement"):
            replay.score(VALID, ROWS, IDS, "0" * 12)

    def test_bindings(self):
        prompt = b"test\n" + TABLE
        records = {name + ".json": json.dumps(dict(VALID, name=name)).encode()
                   for name in replay.MODELS}
        pins = replay.digest(prompt), replay.digest(b"\0".join(records.values()))
        reference = json.dumps({"sha256": pins[0], "gold": YES}).encode()
        files = {"prompt.txt": prompt, "cases": TABLE, "reference.json": reference, **records}
        with patch.object(replay, "read", side_effect=lambda p: files[p.name]):
            self.assertEqual(replay.batch(Path(), pins).rows, ROWS)
            for name, altered in [
                ("prompt.txt", b"X" + prompt), ("cases", TABLE[1:]),
                ("reference.json", reference.replace(YES.encode(), b"0" * 12)),
                ("reference.json", reference.replace(pins[0].encode(), b"0" * 64)),
                ("reference.json", b'{"gold":"0",' + reference[1:]),
                ("smol-free.json", records["smol-free.json"] + b" "),
            ]:
                with patch.dict(files, {name: altered}), self.assertRaises(ValueError):
                    replay.batch(Path(), pins)

    def test_pair_and_lean_mismatch(self):
        first = replay.Batch(TABLE, ROWS, YES, [])
        changed = first._replace(rows=ROWS[1:] + [(12, 1, 15, 1, 1, 1, 1, 0)])
        with patch.object(replay, "batch", side_effect=[first, changed]):
            with self.assertRaisesRegex(ValueError, "unpaired"):
                replay.replay(Path())
        with patch.object(replay, "batch", return_value=first), \
             patch.object(replay, "decisions", return_value=[YES, "0" * 12]):
            with self.assertRaisesRegex(ValueError, "Lean reference"):
                replay.replay(Path())

    def test_unpinned_research_refused_before_build(self):
        with patch.object(Path, "open", mock_open(read_data=b"changed")), \
             patch("zero_oracle.subprocess.run") as lean:
            with self.assertRaisesRegex(ValueError, "research source mismatch"):
                replay.decisions(Path(), [TABLE, TABLE])
            lean.assert_not_called()

    @unittest.skipUnless(os.environ.get("SLOPROVE_WASM_FIXTURES"), "optional supervisor gate")
    def test_supervisor(self):
        report = replay.replay(Path(os.environ["SLOPROVE_WASM_FIXTURES"]) / "gate")
        first, second = report["rounds"]
        self.assertEqual(first["checked"], "101001010101")
        self.assertEqual(second["checked"], "001111000011")
        self.assertEqual(second["case_order"], [2, 4, 6, 8, 10, 12, 11, 9, 7, 5, 3, 1])
        self.assertEqual(report["changed_cases_when_both_valid"],
                         {"smol-grammar": [1, 2], "gpt-6.3-astra": []})
        models = [r["models"][name] for r in report["rounds"] for name in replay.MODELS]
        self.assertEqual([m.get("correct") for m in models], [None, 7, None, 12, None, 5, 3, 12])
        self.assertEqual([m.get("missed") for m in models], [None, 5, None, 0, None, 6, 5, 0])
        self.assertEqual([m["accepted"] for m in models], [0, 1, 0, 6, 0, 0, 1, 6])
        self.assertEqual(sum(m["batch_refused"] for m in models), 3)
        self.assertEqual(sum(m["scored"] for m in models), 60)
        self.assertEqual(sum(m.get("false_accepts", 0) for m in models), 5)
        self.assertEqual([(v["case"], v["reason"]) for m in models
                          for v in m.get("interceptions", [])],
                         [(2, "overlap"), (2, "overlap"), (4, "bounds"),
                          (7, "fresh_zero"), (5, "host")])
        self.assertEqual(sum(m["usage"]["output_tokens"] for m in models), 141)
        coverage = json.loads(Path(__file__).with_name("coverage.json").read_bytes())["zero_replay"]
        for name, expected in coverage["observations"].items():
            for batch, row in zip(report["rounds"], expected, strict=True):
                model = batch["models"][name]
                fields = {**model, **model["usage"]}
                if not model["malformed"]:
                    fields["intercepted"] = len(model["interceptions"])
                self.assertEqual([fields.get(k) for k in coverage["columns"]], row)


if __name__ == "__main__":
    unittest.main()
