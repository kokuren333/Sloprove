"""Create a new canonical module exporting f() = 8191 + 1."""

import sys

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 -B product/sample.py NEW.wasm")
    header = bytes.fromhex("0061736d 01000000 0105016000017f 03020100 07050101660000")
    # i32.const 8191 (two signed LEB bytes), i32.const 1, i32.add
    ops = bytes([0x41, 0xff, 0x3f, 0x41, 1, 0x6a])
    code = bytes([10, len(ops) + 4, 1, len(ops) + 2, 0]) + ops + b"\x0b"
    try:
        with open(sys.argv[1], "xb") as output:
            output.write(header + code)
    except OSError:
        sys.exit("cannot create sample, choose a new writable path")
