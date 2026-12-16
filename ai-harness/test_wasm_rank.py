"""Data-only controls plus optional replay of the supervisor's pinned modules."""
import os
from pathlib import Path
import unittest
from unittest.mock import mock_open, patch

from proposer import END
from wasm_check import MAX_BYTES, PASS, PINS, Refusal, check_plan, inspect
import wasm_rank as rank


# Small inert byte strings. Never submit these controls to an engine.
HEADER = b"\0asm\x01\0\0\0"
IMPORT = b"\x02\x10\x01\x03env\x06memory\x02\x01\x01\x01"


def module(*segments):
    data = bytes([len(segments)]) + b"".join(segments)
    return HEADER + IMPORT + b"\x0b" + bytes([len(data)]) + data


def segment(offset, payload=b"\0"):
    return b"\0\x41" + offset + b"\x0b" + bytes([len(payload)]) + payload


FIRST = segment(b"\x01", b"ab")
LAST = segment(b"\x03", b"\0\0")
SOURCE = module(FIRST, LAST)
TARGET = module(FIRST)


class Checker(unittest.TestCase):
    def test_identity_and_touching(self):
        self.assertIs(check_plan(SOURCE, None, None, False), SOURCE)
        self.assertEqual(check_plan(SOURCE, TARGET, 1, True), TARGET)
        self.assertEqual(check_plan(module(LAST), module(), 0, True), module())

    def test_explicit_precondition(self):
        for flag in (False, None, 1, "true"):
            with self.assertRaisesRegex(Refusal, "fresh_zero"):
                check_plan(SOURCE, TARGET, 1, flag)
        host = bytearray(5)
        host[4] = 1
        def replay(data):
            out = host.copy()
            for s in inspect(data).segments:
                out[s.offset:s.end] = s.payload
            return out
        self.assertNotEqual(replay(SOURCE), replay(TARGET))

    def test_prior_write_even_if_zero(self):
        for value in (b"X", b"\0"):
            prior = segment(b"\x04", value)
            with self.assertRaisesRegex(Refusal, "prior write"):
                check_plan(module(prior, LAST), module(prior), 1, True)

    def test_traps_and_signed_leb(self):
        end = segment(b"\xff\xff\x03")
        self.assertEqual(check_plan(module(end), module(), 0, True), module())
        for offset in (b"\x7f", b"\x80\x80\x04", b"\x81\x00",
                       b"\xff\xff\xff\xff\x0f", b"\x80" * 5):
            with self.assertRaises(Refusal):
                check_plan(module(segment(offset)), module(), 0, True)
        with self.assertRaisesRegex(Refusal, "possible trap"):
            inspect(module(segment(b"\xff\xff\x03", b"xy"), LAST))
        self.assertEqual(inspect(module(segment(b"\xc0\0"))).segments[0].offset, 64)

    def test_opaque_indices_and_invalid_choice(self):
        counted = SOURCE.replace(IMPORT, IMPORT + b"\x0c\x01\x02")
        with self.assertRaisesRegex(Refusal, "data count"):
            check_plan(counted, TARGET, 1, True)
        for choice in (True, -1, 0, 2, 1.0, "1"):
            with self.assertRaises(Refusal):
                check_plan(module(LAST, LAST), module(LAST), choice, True)

    def test_not_exactly_this_deletion(self):
        for target in (SOURCE, module(), module(segment(b"\x01", b"ac")),
                       module(segment(b"\x02", b"ab")), TARGET + b"\0\x01\0"):
            with self.assertRaises(Refusal):
                check_plan(SOURCE, target, 1, True)

    def test_payload_and_layout(self):
        for bad in (b"\x01\x01\0", b"\x00\x23\0\x0b\x01\0",
                    segment(b"\x03", b""), segment(b"\x03", b"\0x")):
            with self.assertRaises(Refusal):
                check_plan(module(FIRST, bad), TARGET, 1, True)
        for bad in (SOURCE.replace(IMPORT, IMPORT[:-2] + b"\x00\x01"),
                    SOURCE.replace(IMPORT, IMPORT[:-3] + b"\x03\x01\x01"),
                    SOURCE.ljust(MAX_BYTES + 1), module(*([LAST] * 4)),
                    HEADER + IMPORT + b"\x0b\xff\xff\xff\xff\x1f"):
            with self.assertRaises(Refusal):
                inspect(bad)
        for cut in range(len(SOURCE)):
            with self.assertRaises(Refusal):
                inspect(SOURCE[:cut])


class Rankings(unittest.TestCase):
    def test_unpinned_input_never_reaches_engine(self):
        with patch.object(Path, "open", mock_open(read_data=SOURCE)), \
             patch("wasm_fixtures.subprocess.run") as engine:
            with self.assertRaisesRegex(Refusal, "fixture mismatch"):
                rank.compare(True, False)
            engine.assert_not_called()

    def test_all_orders_with_and_without_permission(self):
        self.assertEqual(len(set(rank.ORDERS)), 24)
        for order in rank.ORDERS:
            for fresh in (True, False):
                reply = (order.encode() + END, 90, 5, False)
                with patch.object(rank, "complete", return_value=reply) as complete:
                    row = rank.trial(SOURCE, TARGET, fresh, "smol", [])
                self.assertEqual(complete.call_args.args[2:], (8, rank.GRAMMAR))
                self.assertEqual(row["order"], order)
                self.assertEqual(row["valid"], 1 + fresh)
                self.assertEqual(row["selected"]["segment_index"], 1 if fresh else None)
                self.assertEqual(row["first_profitable_ns"] is not None, fresh)
                self.assertLessEqual(row["validation_ns"], row["total_ns"])
                self.assertEqual(row["sampled_tokens"], 5)

    def test_no_fallback_or_prefix(self):
        bad = [b"KABC", b"KABC " + END, b"KABC" + END * 2, b"KABK" + END,
               b"KABC\n" + END, b"\xff" + END, b"KABCx" + END, None]
        replies = [(s, 90, 5, False) for s in bad]
        replies += [(b"KABC" + END, 90, None, False), (None, None, None, True)]
        for reply in replies:
            with patch.object(rank, "complete", return_value=reply):
                row = rank.trial(SOURCE, TARGET, True, "smol", [])
            self.assertTrue(row["error"])
            self.assertEqual(row["attempts"], [])
            self.assertIsNone(row["selected"])

    def test_lying_descriptor_cannot_authorize(self):
        with patch.object(rank, "prompt", return_value="fresh_zero=1"), \
             patch.object(rank, "complete", return_value=(b"BACK" + END, 10, 4, False)):
            row = rank.trial(SOURCE, TARGET, False, "smol", [])
        self.assertEqual(row["attempts"][0]["refusal"], "fresh_zero required")
        self.assertEqual(row["selected"]["pass"], "no-change")

    @unittest.skipUnless(os.environ.get("SLOPROVE_WASM_FIXTURES"), "optional pinned inputs")
    def test_pinned_comparison(self):
        for fresh in (True, False):
            report = rank.compare(fresh, False)
            self.assertEqual(report["trace"], {
                "validated": 7, "checkpoints": 34, "calls": 613,
                "changed_after_start": 9, "dirty_difference_offset": 6800})
            rows = report["workloads"]
            game = rows["original"]["enumerate"]
            self.assertEqual(game["valid"], 1 + fresh)
            self.assertEqual(game["selected"]["schema"], "sloprove-wasm-v1")
            self.assertEqual(game["selected"]["pass"], PASS if fresh else "no-change")
            self.assertEqual(game["selected"]["output_sha256"],
                             PINS["pilot" if fresh else "original"])
            self.assertEqual(game["selected"]["output_bytes"], 2708 if fresh else 2987)
            self.assertEqual(game["selected"]["assumptions"]["fresh_zero"], fresh)
            self.assertEqual(game["selected"]["segment_index"], 2 if fresh else None)
            self.assertEqual(game["selected"]["offset"], 6800 if fresh else None)
            self.assertEqual(game["selected"]["payload_bytes"], 272 if fresh else None)
            self.assertEqual(rows["original"]["keep"]["selected"]["output_bytes"], 2987)
            kernel = rows["fib2-O2"]["enumerate"]
            self.assertEqual(kernel["valid"], 1)
            self.assertIsNone(kernel["first_profitable_ns"])
            self.assertEqual(kernel["selected"]["output_sha256"], PINS["fib2-O2"])


if __name__ == "__main__":
    unittest.main()
