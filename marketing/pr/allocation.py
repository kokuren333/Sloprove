"""Offline PR 28 comparison. Only the installed Lean distribution is exercised."""
import ctypes as ct
import hashlib
from pathlib import Path
import re
import resource
import subprocess
import sys


LIB_SHA256 = "e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252"
BOX = 1 << 63
MAX = (1 << 64) - 1
# Request, expected aligned argument. Zero is outside the wrapper fixture.
SIZES = {1: 8, 8: 8, 9: 16, 520: 520, 1023: 1024, 1024: 1024,
         1025: 1032, 1032: 1032}


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def valid_core_size(size):
    return 0 < size <= 1024 and size % 8 == 0


def compare(rows, expected):
    if rows != expected:
        raise ValueError(f"snapshot mismatch {rows} vs {expected}")


def check_wrapper(prefix):
    """Inspect compiler output for the installed inline wrapper, never execute IR."""
    source = """#include <lean/lean.h>
_Static_assert(sizeof(lean_object) == 8 && LEAN_OBJECT_SIZE_DELTA == 8, "header");
_Static_assert(MI_MALLOC_VERSION == 30405 && MI_SMALL_SIZE_MAX == 1024, "allocator");
_Static_assert(LEAN_MAX_SMALL_NAT == 0x7fffffffffffffffULL, "scalar");
"""
    for n in SIZES:
        source += f"lean_object *size{n}(void) {{return lean_alloc_small_object({n});}}\n"
    inc = prefix / "include"
    ir = subprocess.check_output(
        ["clang", "--target=riscv64-unknown-elf", "-march=rv64imac", "-mabi=lp64",
         "-ffreestanding", "-I", str(inc), "-isystem", str(inc / "clang"),
         "-std=c11", "-Werror", "-O2", "-S", "-emit-llvm", "-x", "c", "-", "-o", "-"],
        input=source, text=True, timeout=10)
    for n, size in SIZES.items():
        body, = re.findall(rf"^define [^\n]*@size{n}\(\).*?^\}}", ir, re.M | re.S)
        calls = re.findall(r"\bcall [^\n@]*@(\w+)\(([^)]*)\)", body)
        if size <= 1024:
            names, index = ["lean_alloc_small_object_core"], 0
        else:
            names, index = ["lean_inc_heartbeat", "mi_malloc",
                            "lean_internal_panic_out_of_memory"], 1
        require([name for name, _ in calls] == names and
                calls[index][1].split()[-1] == str(size), f"wrapper {n}")
        print("RV64 static", n, names[index], size)


class Runtime:
    def __init__(self, prefix):
        path = prefix / "lib/lean/libleanshared.so"
        with path.open("rb") as data:
            require(hashlib.file_digest(data, "sha256").hexdigest() == LIB_SHA256,
                    "unsupported Lean library")
        lib = ct.CDLL(str(path))

        def bind(name, result, *args):
            fn = getattr(lib, name)
            fn.argtypes = args
            fn.restype = result
            return fn

        ptr = ct.c_void_p
        require(bind("mi_version", ct.c_int)() == 30405, "mimalloc version")
        self.alloc = bind("lean_alloc_small_object_core", ptr, ct.c_uint)
        self.usable = bind("mi_usable_size", ct.c_size_t, ptr)
        self.free = bind("mi_free", None, ptr)
        self.nat = bind("lean_cstr_to_nat", ptr, ct.c_char_p)
        self.set = bind("lean_io_set_heartbeats", ptr, ptr)
        self.read = bind("lean_io_get_num_heartbeats", ptr)
        # lean::get_num_heartbeats() avoids allocating a second Nat to sample state.
        self.raw = bind("_ZN4lean18get_num_heartbeatsEv", ct.c_uint64)
        self.inc = bind("lean_inc_heartbeat", None)
        self.word = bind("lean_uint64_of_big_nat", ct.c_uint64, ptr)
        self.equal = bind("lean_nat_big_eq", ct.c_bool, ptr, ptr)
        self.release = bind("lean_dec_ref_cold", None, ptr)

    def seed(self, value):
        # Constructing the argument may itself allocate. The setter consumes it.
        arg = self.nat(str(value).encode("ascii"))
        require(arg and self.set(arg) == 1 and self.raw() == (value & MAX), "setter")

    def core(self, size):
        require(valid_core_size(size), "core precondition")
        before = self.raw()
        obj = self.alloc(size)
        require(obj and obj % 8 == 0, "allocation")
        try:
            # Pinned LP64 little-endian layout, m_cs_sz immediately follows m_rc.
            header = ct.c_uint16.from_address(obj + 4).value
            usable = self.usable(obj)
            require(header == size and usable >= size, "allocation size")
            require(self.raw() == ((before + 1) & MAX), "core charge")
        finally:
            self.free(obj)
        require(self.raw() == ((before + 1) & MAX), "free charge")
        print("host core", size, "header", header, "usable", usable, before, self.raw())

    def snapshots(self, expected):
        # Keep both results alive. Defer conversion and allocating comparisons
        # until the last observation so no test operation adds a heartbeat.
        captures = []
        for _ in expected:
            before = self.raw()
            obj = self.read()
            captures.append((before, obj, self.raw()))
        rows = []
        for before, obj, after in captures:
            require(obj, "null Nat")
            if obj & 1:
                value = obj >> 1
            else:
                require(ct.c_ubyte.from_address(obj + 7).value == 250, "LeanMPZ")
                value = self.word(obj)
                require(value >= BOX, "noncanonical Nat")
                reference = self.nat(str(value).encode("ascii"))
                require(reference and not reference & 1 and self.equal(obj, reference),
                        "unexpected high limb")
                self.release(reference)
                self.release(obj)
            rows.append((before, value, after))
        compare(rows, expected)
        print("host (before, result, after)", rows)
        return rows


def run_case(rt, case):
    if case == "sizes":
        rt.seed(0)
        for size in (0, 1, 9, 1023, 1025, 1032):
            require(not valid_core_size(size) and rt.raw() == 0, "local guard")
        print("local guard refused six raw sizes, counter unchanged")
        for size in sorted(set(SIZES.values())):
            if size <= 1024:
                rt.core(size)
    elif case == "third":
        # HeartbeatReadTrace.third, with one allocation per step and j = 0, 1.
        rt.seed(BOX - 2)
        for n in (BOX - 2, BOX - 1):
            rt.snapshots([(n, n, n)])
            rt.core(8)
        rt.inc()
        rt.snapshots([(BOX + 1, BOX + 1, BOX + 2)])
    elif case in ("high", "wrap"):
        low = 7 if case == "high" else MAX
        rt.seed((3 << 64) + low)
        rt.core(8)
        n = 8 if case == "high" else 0
        rt.snapshots([(n, n, n)])
    else:
        n, expected = READS[case]
        rt.seed(n)
        rows = rt.snapshots(expected)
        if n >= BOX:
            # The first return alone cannot distinguish a split counter.
            split = [(n, n, n), (n, n, n)]
            late = [(b, a, a) for b, _, a in expected]
            require(rows[0][1] == split[0][1], "first result should agree")
            for wrong in (split, late):
                try:
                    compare(rows, wrong)
                except ValueError:
                    continue
                raise RuntimeError("missed omitted charge or late snapshot")
            print("rejected split counter and post-charge return")


READS = {
    "scalar": (BOX - 1, [(BOX - 1, BOX - 1, BOX - 1)] * 2),
    "boxed": (BOX, [(BOX, BOX, BOX + 1), (BOX + 1, BOX + 1, BOX + 2)]),
    "maximum": (MAX, [(MAX, MAX, 0), (0, 0, 0)]),
}
CASES = ("sizes", *READS, "high", "wrap", "third")


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True,
                                          timeout=10).strip())
    if len(sys.argv) == 1:
        check_wrapper(prefix)
        for case in CASES:
            print("case", case, flush=True)
            subprocess.run([sys.executable, "-I", "-B", __file__, case],
                           stdin=subprocess.DEVNULL, timeout=10, check=True)
    else:
        require(len(sys.argv) == 2 and sys.argv[1] in CASES, "unknown fixture")
        run_case(Runtime(prefix), sys.argv[1])
