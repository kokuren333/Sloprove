"""Offline controls for the comparison. No model or Lean build required."""
from collections import Counter
from contextlib import redirect_stderr
import io
import sys
import unittest
from unittest.mock import patch

import parallel as bench
import capture_controls


COMMAND = ["completion", "-t", "2", "-tb", "2"]
DECISIONS = dict(zip(bench.HELD_OUT, ["replace"] * 4 + ["keep"] * 4 + ["refuse"], strict=True))
BLOCKS = {name: [1, 1, 1, 1, 0, 0, 0] for name in ("reference", "compact")}
LOG = (b"system_info: n_threads = 1 (n_threads_batch = 1)\n"
       b"common_perf_print: prompt eval time = 1.23 ms / 9 tokens\n"
       b"common_perf_print:        eval time = 0.45 ms / 1 runs\n"
       b"common_perf_print:    samplers time = 0.10 ms / 11 tokens\n"
       b"n_remain: 1\nn_remain: 0\n")


class Comparison(unittest.TestCase):
    def test_fixed_controls(self):
        for style, size in (("deterministic", 1), ("enumeration", 2)):
            result = bench.trial(style, DECISIONS, BLOCKS, size=size)
            self.assertEqual(result["unique_valid"], 8)
            self.assertEqual(result["distinct_case_bits"], 9 * size)
            self.assertEqual(result["correct_predictions"], 9)
            self.assertEqual(result["replay_block_steps"], 84)
            self.assertEqual(result["tokens_per_unique_valid"], 0)
            self.assertIsNotNone(result["first_valid_ns"])

    def test_paired_schedules(self):
        expected = [bench.prompt("baseline", *case) for case in bench.HELD_OUT]
        for size in bench.SAMPLES:
            for workers in bench.WORKERS:
                with patch.object(bench, "capture", return_value=(b"0", LOG)) as capture:
                    result = bench.trial("model", DECISIONS, BLOCKS, command=COMMAND,
                                         size=size, workers=workers)
                self.assertEqual([call.args[0][-1] for call in capture.call_args_list],
                                 [text for text in expected for _ in range(size)])
                for call in capture.call_args_list:
                    self.assertEqual(call.args[0][1:-1], ["-t", "1", "-tb", "1", "-n", "2", "-p"])
                    self.assertEqual(call.kwargs["threads"], 1)
                self.assertEqual(result["unique_valid"], 4)
                self.assertEqual(result["tokens_per_unique_valid"], 11 * 9 * size / 4)
                self.assertEqual(result["sum_prompt_and_eval_us"], 1680 * 9 * size)
        self.assertEqual(COMMAND[2::2], ["2", "2"])

    def test_refusal_and_fallback_earn_no_yield(self):
        def wrong(pool, command, threads, case, size, children, sampling):
            bit = int(DECISIONS[case] == "keep")
            for i in reversed(range(size)):
                yield i, bench.Proposal(bit, 9, 2)

        with patch.object(bench, "batch", wrong), patch.object(
                bench, "checked_replay", wraps=bench.checked_replay) as replay:
            result = bench.trial("model", DECISIONS, BLOCKS, command=COMMAND, size=8)
        self.assertEqual(Counter(call.args[1] for call in replay.call_args_list),
                         {"keep": 4, "replace": 4})
        self.assertEqual(result["unique_valid"], 0)
        self.assertEqual(result["correct_predictions"], 8)
        self.assertEqual(result["fallback_cases"], 8)
        self.assertIsNone(result["first_valid_ns"])
        self.assertIsNone(result["tokens_per_unique_valid"])

    def test_distinct_and_failures(self):
        def mixed(pool, command, threads, case, size, children, sampling):
            for i in reversed(range(size)):
                yield i, [bench.Proposal(0), bench.Proposal(1), bench.Proposal(1),
                          bench.Proposal(None, None, None, None, "timeout"),
                          bench.Proposal(None, None, None, None, "process"),
                          bench.Proposal(None), bench.Proposal(0), bench.Proposal(1)][i]

        with patch.object(bench, "batch", mixed):
            result = bench.trial("model", DECISIONS, BLOCKS, command=COMMAND, size=8)
        self.assertEqual(result["outputs_by_case"], ["011tp?01"] * 9)
        self.assertEqual(result["distinct_case_bits"], 18)
        self.assertEqual(result["unique_valid"], 8)
        for key in ("timeouts", "process_errors", "malformed"):
            self.assertEqual(result[key], 9)
        for key in ("input_tokens", "sampled_tokens", "tokens_per_unique_valid", "sum_prompt_and_eval_us"):
            self.assertIsNone(result[key])

    def test_actual_failure_cleanup(self):
        children = bench.Children()
        for case, error in (("closed_timeout", "timeout"), ("stdout_over", "process")):
            command = [sys.executable, "-B", "-S", capture_controls.__file__, case]
            with patch.object(bench, "TIMEOUT", 0.5):
                result = bench.generate(command, 1, bench.HELD_OUT[0], children)
            self.assertEqual(result.error, error)
            self.assertIsNone(result.bit)
            self.assertIsNone(result.outputs)
            self.assertFalse(children.pids)
        self.assertEqual(children.maximum, 1)

    def test_invalid_budgets_and_logs(self):
        for workers, size, threads in ((3, 8, 1), (4, 32, 2), (1, 33, 1)):
            with self.assertRaises(RuntimeError):
                bench.trial("model", DECISIONS, BLOCKS, command=COMMAND,
                            workers=workers, size=size, threads=threads)
        self.assertIsNone(bench.evaluation_us(LOG + LOG))
        self.assertIsNone(bench.evaluation_us(b""))
        with patch.object(bench, "capture", return_value=(b"1", LOG)):
            with self.assertRaises(RuntimeError):
                bench.generate(COMMAND, 2, bench.HELD_OUT[0], bench.Children())

    def test_cli_limits(self):
        for args in (["--workers", "32"], ["--samples", "8", "8"],
                     ["--samples", "64"], ["--workers", "4", "1"],
                     ["--sampling-study", "--samples", "16"],
                     ["--sampling-study", "--samples", "8", "32"]):
            with patch.object(sys, "argv", ["parallel.py", *args]), redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as error:
                    bench.options()
                self.assertEqual(error.exception.code, 2)

    def test_study_limits(self):
        for flags, expected in (([], (8, 16, 32)), (["--sampling-study"], (8,))):
            with patch.object(sys, "argv", ["parallel.py", *flags]):
                self.assertEqual(bench.options().samples, expected)
        for threads, size in ((1, 16), (2, 8)):
            with self.assertRaises(RuntimeError):
                bench.trial("model", DECISIONS, BLOCKS, command=COMMAND,
                            size=size, threads=threads, sampling=bench.STUDY[0])

    def test_study_framing_and_diagnostics(self):
        log = b"sampler seed: 43\ntemp = 0.800\nfound an EOG token\n"
        grammar = bench.STUDY[-1]
        self.assertEqual(bench.study_digit(b"1" + bench.END, log, grammar, 1), 1)
        for raw in (b"1", b"1" + bench.END[:-1], b"1" + bench.END * 2, b"1" + bench.END + b" ",
                    b" 1" + bench.END, b"10" + bench.END, bench.END):
            self.assertIsNone(bench.study_digit(raw, log, grammar, 1))
        no_eog = log.split(b"found")[0]
        self.assertIsNone(bench.study_digit(b"1" + bench.END, no_eog, grammar, 1))
        self.assertEqual(bench.study_digit(b" 0\n", no_eog, bench.STUDY[-2], 1), 0)
        for invalid in (b"", log * 2, log.replace(b"43", b"44"), log.replace(b"0.800", b"0.000")):
            with self.assertRaises(RuntimeError):
                bench.study_digit(b"1" + bench.END, invalid, grammar, 1)

    def test_study_schedules_and_replays(self):
        command = COMMAND + ["--seed", "42", "--temp", "0"]
        cases = [bench.prompt("baseline", *case) for case in bench.HELD_OUT]
        for arm, (name, constrained, temp, diverse) in zip(bench.STUDY, (
                ("control", False, "0", False), ("grammar", True, "0", False),
                ("temperature", False, "0.8", False), ("seeds", False, "0.8", True),
                ("combined", True, "0.8", True)), strict=True):
            self.assertEqual(arm.name, name)
            seeds = tuple(range(42, 50)) if diverse else (42,) * 8
            self.assertEqual(arm.seeds, seeds)

            def sampled(argv, timeout, **kwargs):
                seed = int(argv[argv.index("--seed") + 1])
                flags = ["--grammar", "root ::= [01]"] if constrained else []
                self.assertEqual(argv, [*COMMAND[:2], "1", "-tb", "1", "--seed", str(seed),
                                        "--temp", temp, *flags, "-n", "2", "-p", argv[-1]])
                logged = seed if temp != "0" else 4294967295
                log = LOG + f"sampler seed: {logged}\ntemp = {float(temp):.3f}\n".encode()
                bit = str(seed % 2).encode()
                if constrained:
                    return bit + bench.END, log + b"found an EOG token\n"
                return bit, log

            for workers in bench.WORKERS:
                with patch.object(bench, "capture", side_effect=sampled) as capture, patch.object(
                        bench, "checked_replay", wraps=bench.checked_replay) as replay:
                    result = bench.trial(name, DECISIONS, BLOCKS, command=command, workers=workers,
                                         size=8, sampling=arm)
                self.assertEqual(Counter((a[-1], int(a[a.index("--seed") + 1]))
                                         for call in capture.call_args_list for a in [call.args[0]]),
                                 Counter((case, seed) for case in cases for seed in seeds))
                self.assertEqual(result["outputs_by_case"], ["01010101" if diverse else "00000000"] * 9)
                self.assertEqual(result["distinct_case_bits"], 18 if diverse else 9)
                self.assertEqual(result["unique_valid"], 8 if diverse else 4)
                self.assertEqual(result["fallback_cases"], 0 if diverse else 4)
                self.assertEqual(result["tokens_per_unique_valid"], 99 if diverse else 198)
                self.assertEqual(Counter(call.args for call in []) if False else
                                 Counter(call.args[:2] for call in replay.call_args_list),
                                 {(1, "replace"): 4, (0, "keep"): 4})
        self.assertEqual(command, COMMAND + ["--seed", "42", "--temp", "0"])

    def test_rss_uses_concurrent_sum(self):
        children = bench.Children()
        children.pids = {1: 11, 2: 22}
        with patch.object(bench.Path, "read_bytes", side_effect=[
                b"20 10", b"20 1", b"20 3", b"20 9", b"20 20", FileNotFoundError()]):
            for _ in range(3):
                children.sample()
        self.assertEqual(children.samples, 2)
        self.assertEqual(children.peak, 12 * bench.PAGE_KIB)


if __name__ == "__main__":
    unittest.main()
