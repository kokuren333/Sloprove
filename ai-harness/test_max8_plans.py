"""Offline controls for guarded Max8. The launcher uses the actual Lean fixture."""
from contextlib import redirect_stdout
from io import StringIO
import unittest
from unittest.mock import patch

import aggregate
import max8_plans as plans
from test_aggregate import DECISIONS


LOW, HIGH = -(1 << 31), (1 << 31) - 1


class Transition(unittest.TestCase):
    def test_survival_and_value_changes(self):
        for incoming in (8, 9):
            stream = [0, 8] + [0] * 6 + [incoming]
            self.assertEqual(plans.transition(stream, 0, 1, True), ((incoming, 8), "reuse", 1))
        # Same value, but the cached index expired.
        stream = [HIGH] + [LOW] * 7 + [HIGH]
        self.assertEqual(plans.transition(stream, 0, 1, True), ((HIGH, 8), "recover", 0))
        self.assertEqual(plans.transition(stream, 0, 1, False), ((HIGH, 8), "scan", 0))

    def test_binary_extremes_and_both_directions(self):
        for mask in range(256):
            old = [HIGH if mask & (1 << i) else LOW for i in range(8)]
            winner = 8 + (mask.bit_length() - 1 if mask else 7)
            stream = [HIGH] * 8 + old + [LOW, HIGH] * 4
            for new in range(17):
                values = stream[new:new + 8]
                value = max(values)
                index = new + 7 - values[::-1].index(value)
                survives = winner in range(new, new + 8)
                self.assertEqual(plans.transition(stream, 8, new, True),
                                 ((value, index), "reuse" if survives else "recover",
                                  abs(new - 8) if survives else 0))

    def test_reject_invalid_pair_before_any_result(self):
        for request in (True, False):
            for bad in (-1, True, 0.0, 2):
                for a, b in ((bad, 1), (0, bad)):
                    with self.assertRaises(RuntimeError):
                        plans.transition([0] * 9, a, b, request)
            for bad in (LOW - 1, HIGH + 1, False, 1.0):
                for stream in ([bad] + [0] * 8, [0] * 8 + [bad]):
                    with self.assertRaises(RuntimeError):
                        plans.transition(stream, 0, 1, request)


class Replay(unittest.TestCase):
    def setUp(self):
        self.data = aggregate.load_fixture()
        _, self.stream, self.pairs = aggregate.inputs(self.data)

    def test_all_plans_once_and_original_charges(self):
        with patch.object(plans, "check_plan", wraps=plans.check_plan) as checked:
            report = plans.replay(self.data, DECISIONS)
        self.assertEqual([call.args[2] for call in checked.call_args_list],
                         [f"{n:08b}" for n in range(256)])
        self.assertEqual(report["eligibility"], "10011010")
        self.assertEqual(report["maxima"], [8, 8, 5, 9, 8])
        self.assertEqual(report["new_maxima"], [8, 5, 9, 9, 9, 8, 9, 8])
        self.assertEqual(report["new_rightmost"], [2, 5, 11, 11, 11, 12, 11, 12])
        self.assertEqual((report["status"], report["correct"], report["metrics"]),
                         ("fixture", True, {}))
        rows = report["aggregate"]["observations"]
        self.assertEqual([r["plan"] for r in rows], [None, "00000000", "10110110", "10011010"])
        for r in rows:
            del r["plan"]
        self.assertEqual(report["aggregate"], aggregate.replay(self.data, DECISIONS))
        self.assertEqual(report["unique_safe_proposals"], 2)
        proposals = report["proposals"]
        self.assertEqual(len(proposals), 3)
        self.assertEqual(proposals["00000000"]["missed_reuse"], 4)
        luna = proposals["10110110"]
        self.assertFalse(luna["safe"])
        self.assertEqual(luna["unsafe_requests"], 2)
        self.assertEqual([pair for pair, action in zip(self.pairs, luna["actions"])
                          if action == "recover"], [(1, 9), (4, 12)])
        self.assertEqual(proposals["10011010"]["reused"], 4)

    def test_cost_and_enumeration(self):
        report = plans.replay(self.data, DECISIONS)
        fixed = report["fixed_modeled_events"]
        self.assertEqual(report["best_fixed"], "guarded")
        self.assertEqual(fixed["full_scan"]["total"], 16 * 15)
        self.assertEqual(fixed["guarded"]["total"], 12 * 15 + 8 * 3 + 4 + 2 * 14)
        self.assertEqual(fixed["guarded"]["hint_reads"], 0)
        rows = report["proposals"]
        for bits, total in (("00000000", 256), ("10110110", 237), ("10011010", 232)):
            costs = rows[bits]["modeled_events"]
            self.assertEqual(costs["total"], total)
            self.assertEqual(costs["survival_tests"], bits.count("1"))
            self.assertEqual(costs["rescan_reads"], 8 * (8 - rows[bits]["reused"]))
        sweep = report["enumeration"]
        self.assertEqual((sweep["plans"], sweep["safe_plans"], sweep["checked_pairs"],
                          sweep["recoveries"], sweep["modeled_events"]),
                         (256, 16, 2048, 512, 64000))
        self.assertEqual(sweep["cheapest_safe_plan"], "10010010")
        self.assertEqual(sweep["cheapest_safe_events"]["total"], 231)

    def test_malformed_plans_and_pair_count(self):
        for bad in ("", "1" * 7, "1" * 9, "1" * 7 + "２", "0" * 8 + "\n", None, 0, []):
            with self.assertRaisesRegex(RuntimeError, "invalid Max8 plan"):
                plans.check_plan(self.stream, self.pairs, bad, "", [])
        with self.assertRaisesRegex(RuntimeError, "pair count"):
            plans.check_plan(self.stream, self.pairs[:-1], "0" * 8, "", [])

    def test_drift_refused_before_replay(self):
        self.data["observations"][0]["usage"]["output_tokens"] = 0
        with patch.object(plans, "check_plan") as checked:
            with self.assertRaisesRegex(RuntimeError, "observations changed"):
                plans.replay(self.data, DECISIONS)
            checked.assert_not_called()

    def test_wrong_index_or_action_stops_publication(self):
        for result, error in ((((8, 1), "scan", 0), "rightmost"),
                              (((8, 2), "reuse", 2), "guard")):
            output = StringIO()
            with redirect_stdout(output), patch.object(plans, "lean_fixture"), \
                    patch.object(plans, "oracle", return_value=(DECISIONS, {})), \
                    patch.object(plans, "transition", return_value=result):
                with self.assertRaisesRegex(RuntimeError, error):
                    plans.main()
            self.assertEqual(output.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
