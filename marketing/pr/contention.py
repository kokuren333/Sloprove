"""PR 24. Compare forced stale observations with the installed cold path."""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from publication import require, runtime

HEADER_SHA256 = "dbccdab3a0036f41494f22762adce633875e34cf8f6f7cfa2186175b0e964aa4"
TRIALS = 16
SYMBOL = "lean_obj_once_cold"

# Fixed local test input for cc. No PR source or user input is compiled.
CALLER = r"""
/* Observe the installed Lean object initializer from two host threads. */
#include <lean/lean.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>

static lean_once_cell_t shared = LEAN_ONCE_CELL_INITIALIZER;
static lean_once_cell_t other = LEAN_ONCE_CELL_INITIALIZER;
static lean_object *slot, *second_slot;
static atomic_int calls, started, observed;
static int split;
static int first_state, first_lock, seen_state, seen_lock, after_state;
static lean_object *second_result;

static lean_object *initialize_first(void) {
    atomic_fetch_add(&calls, 1);
    first_state = atomic_load(&shared.state);
    first_lock = atomic_load(&shared.lock);
    atomic_store(&started, 1);
    while (!atomic_load(&observed)) {}
    return lean_box(3); /* tagged word 7 */
}

static lean_object *initialize_again(void) {
    atomic_fetch_add(&calls, 1);
    return lean_box(3);
}

static void *worker(void *unused) {
    (void)unused;
    while (!atomic_load(&started)) {}
    /* A cannot finish initialization until B has sampled both atomics.
       The scheduler can still delay B between the signal and cold entry. */
    seen_state = atomic_load(&shared.state);
    seen_lock = atomic_load(&shared.lock);
    atomic_store(&observed, 1);
    if (split) {
        /* A separate slot avoids concurrent writes to a non-atomic pointer. */
        second_result = lean_obj_once(&second_slot, &other, initialize_again);
    } else if (seen_state != 1) {
        second_result = lean_obj_once_cold(&slot, &shared, initialize_again);
    }
    after_state = atomic_load(split ? &other.state : &shared.state);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    split = strcmp(argv[1], "split") == 0;
    if (!split && strcmp(argv[1], "shared") != 0) return 2;
    pthread_t thread;
    if (pthread_create(&thread, NULL, worker, NULL)) return 3;
    lean_object *first = lean_obj_once(&slot, &shared, initialize_first);
    if (pthread_join(thread, NULL)) return 4;
    int state = atomic_load(&shared.state);
    int lock = atomic_load(&shared.lock);
    lean_object *warm = lean_obj_once(&slot, &shared, initialize_again);
    printf("%d %d %d %d %d %lu %lu %d %d %lu %d\n",
           first_state, first_lock, seen_state, seen_lock,
           after_state,
           (unsigned long)first, (unsigned long)second_result,
           state, lock, (unsigned long)warm, atomic_load(&calls));
    return 0;
}
"""


def run(args, tmp, timeout=10, *, source=""):
    env = dict(PATH=os.environ["PATH"], LC_ALL="C", TMPDIR=tmp,
               HOME=tmp, DEBUGINFOD_URLS="")
    return subprocess.check_output(args, cwd=HERE, env=env, timeout=timeout,
                                   input=source, text=True)


def instructions(lib, tmp):
    listing = run(["objdump", "--no-show-raw-insn", "-M", "intel",
                   "--disassemble=" + SYMBOL, lib], tmp)
    heads = re.findall(r"^([0-9a-f]+) <lean_obj_once_cold>:$", listing, re.M)
    require(len(heads) == 1, "unexpected symbol")
    start = int(heads[0], 16)
    code = {}
    for addr, op in re.findall(r"^ *([0-9a-f]+):[ \t]+(.+)$", listing, re.M):
        offset = int(addr, 16) - start
        require(offset not in code, "duplicate instruction")
        op = " ".join(op.split())
        branch = re.fullmatch(r"(je|jne) ([0-9a-f]+) <.*>", op)
        if branch:
            op = f"{branch[1]} {int(branch[2], 16) - start:#x}"
        code[offset] = op
    return code


def ordered(code):
    # Pinned x86-64 build only. rsi = cell, rdi = slot, rdx = initializer.
    setup = {
        0x0e: "mov QWORD PTR [rsp+0x8],rdx",
        0x13: "mov QWORD PTR [rsp+0x18],rdi",
        0x18: "mov QWORD PTR [rsp+0x10],rsi",
        0x1d: "lea r14,[rsi+0x4]",
        0x33: "mov ebx,0x1",
        0x40: "mov DWORD PTR [rsp],0x1",
    }
    # A failed CAS loops. The equality branch must skip initialization
    # and state publication but still reach the common unlock.
    path = {
        0x87: "xor eax,eax",
        0x89: "lock cmpxchg DWORD PTR [r14],ebx",
        0x8e: "jne 0x40",
        0x90: "mov r15,QWORD PTR [rsp+0x10]",
        0x95: "mov eax,DWORD PTR [r15]",
        0x98: "cmp eax,0x1",
        0x9b: "mov rbx,QWORD PTR [rsp+0x18]",
        0xa0: "je 0xb9",
        0xa2: "call QWORD PTR [rsp+0x8]",
        0xa6: "mov QWORD PTR [rbx],rax",
        0xa9: "mov rdi,rax",
        0xac: "call persistent",
        0xb1: "mov eax,0x1",
        0xb6: "xchg DWORD PTR [r15],eax",
        0xb9: "xor eax,eax",
        0xbb: "xchg DWORD PTR [r14],eax",
        0xbe: "mov rdi,r14",
        0xc1: "call notify",
        0xc6: "mov rax,QWORD PTR [rbx]",
    }
    actual = {k: v for k, v in code.items() if 0x87 <= k <= 0xc6}
    if re.fullmatch(r"call [0-9a-f]+ <lean_mark_persistent>", actual.get(0xac, "")):
        actual[0xac] = "call persistent"
    if re.fullmatch(r"call [0-9a-f]+ <\w+atomic_notify_one_native\w+>", actual.get(0xc1, "")):
        actual[0xc1] = "call notify"
    return setup.items() <= code.items() and actual == path


def check_listing(code):
    require(ordered(code), "unexpected cold path")
    controls = [
        {0x95: "nop"},                         # stale state
        {0xa0: "je 0xa2"},                     # repeat initialization
        {0xb6: code[0xbb], 0xbb: code[0xb6]},   # unlock before publication
        {0xa0: "je 0xc6"},                     # skip unlock
    ]
    for changes in controls:
        require(not ordered(code | changes), "missed altered listing")
    print("static: acquire, reread, branch, store, persist, publish, unlock")
    print("altered listings rejected:", len(controls))


def check_calls(lib, tmp):
    include = lib.parents[2] / "include"
    header = include / "lean/lean.h"
    require(sha256(header.read_bytes()).hexdigest() == HEADER_SHA256,
            "unsupported Lean header")
    exe = Path(tmp) / "once"
    run(["cc", "-O2", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-pthread",
         "-isystem", include, "-x", "c", "-", "-x", "none", lib,
         "-Wl,-rpath," + str(lib.parent), "-o", exe], tmp, source=CALLER)
    # A inside init, B before cold entry, B's cell state upon return,
    # both results, joined state/lock, warm result and initializer count.
    good = "0 1 0 1 1 7 7 1 0 7 1\n"
    duplicate = "0 1 0 1 1 7 7 1 0 7 2\n"
    for mode, expected in (("shared", good), ("split", duplicate)):
        for _ in range(TRIALS):
            sample = run([exe, mode], tmp, timeout=2)
            require(sample == expected, mode + " unexpected observation")
            require((sample == good) == (mode == "shared"), "wrong verdict")
        print(mode, TRIALS, "accepted" if sample == good else "rejected", sample.strip())


if __name__ == "__main__":
    require(len(sys.argv) == 1, "fixed fixture takes no arguments")
    library = Path(runtime()._name)
    with TemporaryDirectory(dir=HERE, prefix="once-") as directory:
        check_listing(instructions(library, directory))
        check_calls(library, directory)
