"""Independent controls for the entry trace verdict. No board image required."""
from pathlib import Path
import runpy
import unittest

HERE = Path(__file__).resolve().parent
verdict = runpy.run_path(str(HERE / "boot.py"))["verdict"]
UART = (HERE / "expected.uart").read_bytes()
ENTRY = b"Trace 0: 0x10 [001411ad/0000000080000000/02c24003/ff020000]\n"
OTHER = ENTRY.replace(b"80000000", b"80000004")


class EntryTest(unittest.TestCase):
    def test_count(self):
        for trace, expected in [(b"", "entry"), (OTHER, "entry"),
                                (OTHER + ENTRY + OTHER, "pass"),
                                (ENTRY + OTHER + ENTRY, "duplicate_entry")]:
            with self.subTest(trace=trace):
                self.assertEqual(verdict(UART, trace, 0, False), expected)

    def test_other_checks(self):
        self.assertEqual(verdict(UART, ENTRY, 0, True), "timeout")
        self.assertEqual(verdict(UART, ENTRY, 1, False), "exit")
        self.assertEqual(verdict(UART + b"x", ENTRY, 0, False), "uart")


if __name__ == "__main__":
    unittest.main()
