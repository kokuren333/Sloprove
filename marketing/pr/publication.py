"""PR 24. Exercise the installed Lean runtime and inspect our own generated C entry."""
import ctypes as ct
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
LIB_SHA256 = "e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Cell(ct.Structure):
    # lean_once_cell_t, Lean 4.36.0 Linux x86_64. Only sample at quiescent
    # boundaries or from inside the sole initializer on this same thread.
    _fields_ = [("state", ct.c_int), ("lock", ct.c_int)]


def runtime():
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], text=True, timeout=10).strip())
    path = prefix / "lib/lean/libleanshared.so"
    digest = sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(65536), b""):
            digest.update(chunk)
    require(digest.hexdigest() == LIB_SHA256 and ct.sizeof(Cell) == 8
            and ct.sizeof(ct.c_size_t) == 8, "unsupported Lean runtime or ABI")
    return ct.CDLL(str(path))


def observe(cold, word, second, split):
    """Both callers already missed the fast path. Serialize their cold calls."""
    callback = ct.CFUNCTYPE(word)
    cold.argtypes = [ct.POINTER(word), ct.POINTER(Cell), callback]
    cold.restype = word
    cell = Cell()
    slot = word()
    calls = []
    returns = []
    # Negative control: caller B consults a fresh token for the SAME slot.
    # It cannot see A's publication, even when both initializers return 7.
    tokens = (cell, Cell() if split else cell)
    require(all(t.state == t.lock == 0 for t in tokens), "cold snapshot")
    for i, token in enumerate(tokens):
        @callback
        def init():
            calls.append((i, token.state, token.lock, slot.value or 0))
            return 7 if i == 0 else second

        value = cold(ct.byref(slot), ct.byref(token), init)
        returns.append((token.state, token.lock, slot.value, value))
    return calls, returns


def check_once(name, cold, word):
    # 7 and 9 are valid odd, tagged Lean scalars for the object path.
    expected = ([(0, 0, 1, 0)], [(1, 0, 7, 7), (1, 0, 7, 7)])
    good = observe(cold, word, 9, False)
    require(good == expected, name + " publication")
    print(name, "init", good[0], "returns", good[1])
    for second in (7, 9):
        bad = observe(cold, word, second, True)
        require(bad[0] == [(0, 0, 1, 0), (1, 0, 1, 7)] and bad != expected,
                name + " missed duplicate callback")
        require(bad[1] == [(1, 0, 7, 7), (1, 0, second, second)],
                name + " unexpected split-token result")
        print(name, "split", second, "callbacks", len(bad[0]),
              "returns_match", bad[1] == good[1], "rejected")


def generated_main():
    # Only the local fixture is compiled. Keep the C source temporary and
    # extract the generated main without linking or executing it.
    with TemporaryDirectory(dir=HERE, prefix="entry-") as tmp:
        source = Path(tmp) / "entry.c"
        subprocess.run(["lean", "-DwarningAsError=true", "-c", str(source),
                        "marketing/RV64Evaluation.lean"], cwd=HERE.parents[1],
                       env=dict(os.environ, LEAN_PATH=".lake/build/lib/lean"),
                       stdin=subprocess.DEVNULL, check=True, timeout=30)
        with source.open("rb") as f:
            data = f.read(1024 * 1024 + 1)
        require(len(data) <= 1024 * 1024, "oversized C fixture")
    mains = re.findall(r"^int main\(int argc, char \*\* argv\) \{.*?^\}",
                       data.decode(), re.M | re.S)
    require(len(mains) == 1, "unexpected generated entry")
    return mains[0]


def check_entry(main, success):
    # Constant-fold the generated branches for two injected IO results.
    # Require straight-line IR with exactly the expected observation calls.
    ir = subprocess.check_output(
        ["clang", "-x", "c", "-std=c11", "-Werror", "-O2", "-S", "-emit-llvm",
         "-include", str(HERE / "entry-fixture.h"), f"-DINIT_OK={int(success)}",
         "-o", "-", "-"], input=main, text=True, timeout=10)
    body = re.findall(r"^define [^\n]*@main\(.*?^\}", ir, re.M | re.S)
    require(len(body) == 1, "unexpected LLVM entry")
    events = re.findall(r"\bcall void @observe_(\w+)\(", body[0])
    exits = re.findall(r"\bret i32 (\d+)", body[0])
    tail = ["run", "test"] if success else ["test", "error"]
    require(not re.search(r"\b(br|switch|invoke|unreachable)\b", body[0])
            and events == ["init", "end", "test", *tail]
            and exits == ["0" if success else "1"], "changed entry path")
    print("static", "ok" if success else "failure", *events, "exit", exits[0])


if __name__ == "__main__":
    require(len(sys.argv) == 1, "fixed fixture takes no arguments")
    lib = runtime()
    check_once("usize", lib.lean_usize_once_cold, ct.c_size_t)
    check_once("object", lib.lean_obj_once_cold, ct.c_void_p)
    entry = generated_main()
    for ok in (False, True):
        check_entry(entry, ok)
