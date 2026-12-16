"""Untrusted hints only. No generated text is interpreted as a command."""
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import subprocess
from time import monotonic

MODEL_SHA256 = "2e8040ceae7815abe0dcb3540b9995eaa1fa0d2ca9e797d0a635ae4433c68c2d"
END = b" [end of text]\n\n\n"
STDOUT_BYTES = 48 + len(END)
STDERR_BYTES = 640 * 1024
TIMEOUT = 15


def deterministic(live, fuel):
    return int(not live and fuel >= 2)


def prompt(style, live, fuel):
    state = "live" if live else "dead"
    if style == "baseline":
        return ("RV64 threshold plan. 1 = replace, 0 = keep. "
                "Replace only if a1 is dead and fuel >= 2. Answer one digit.\n"
                "dead fuel=3 -> 1\nlive fuel=3 -> 0\ndead fuel=1 -> 0\n"
                f"{state} fuel={fuel} ->")
    if style == "concise":
        return ("1 if dead and fuel>=2 else 0\n"
                "live 3=0\ndead 3=1\ndead 1=0\n"
                f"{state} {fuel}=")
    raise ValueError("unknown prompt")


def digit(raw):
    return {b"0": 0, b"1": 1}.get(raw.strip())


def envelope(bit):
    symbol = ("reference", "compact")[bit]
    return json.dumps({"v": 1, "task": "count_lt", "threshold": 7, "plan": [symbol]},
                      separators=(",", ":")).encode()


def local_command():
    exe = Path(os.environ.get("LLAMA_COMPLETION", ""))
    model = Path(os.environ.get("SLOP_TINY_MODEL", ""))
    if not (exe.is_file() and os.access(exe, os.X_OK) and model.is_file()):
        raise SystemExit("local executable or model unavailable")
    with model.open("rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != MODEL_SHA256:
            raise SystemExit("different local model, paired trial requires pinned Q4_K_M")
    return [str(exe.resolve()), "--offline", "-m", str(model.resolve()),
            "-ngl", "0", "-dev", "none", "--no-op-offload", "-t", "2", "-tb", "2",
            "-c", "512", "--temp", "0", "--seed", "42",
            "--no-display-prompt", "-no-cnv", "--perf", "--verbose"]


def token_counts(log, limit=2):
    # This completion build accepts both prompt and generated tokens into
    # the sampler. Check the difference against each sampling budget decrement.
    # Bound the search after each label even on one long, malformed line.
    prompts = re.findall(rb"prompt eval time[ \t]*=[^\n]{0,96}?ms /[ \t]*(\d+) tokens", log)
    samples = re.findall(rb"samplers time[ \t]*=[^\n]{0,96}?ms /[ \t]*(\d+) tokens", log)
    remaining = re.findall(rb"\bn_remain: (\d+)\s*$", log, re.M)
    if len(prompts) != 1 or len(prompts[0]) > 3 or not 0 < (n := int(prompts[0])) <= 512:
        return None, None
    expected = [str(i).encode() for i in range(limit - 1, -1, -1)]
    if (len(samples) == 1 and len(samples[0]) <= 3 and remaining
            and remaining == expected[:len(remaining)]):
        if int(samples[0]) - n == len(remaining):
            return n, len(remaining)
    return n, None


def capture(argv, timeout, *, threads=2, started=None):
    """Drain both pipes through EOF. Never return a prefix on failure."""
    deadline = monotonic() + timeout

    def remaining():
        left = deadline - monotonic()
        if left <= 0:
            raise subprocess.TimeoutExpired(argv, timeout)
        return left

    out, log = bytearray(), bytearray()
    with selectors.DefaultSelector() as pipes, subprocess.Popen(
            argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            bufsize=0, env={"CUDA_VISIBLE_DEVICES": "", "OMP_NUM_THREADS": str(threads), "LC_ALL": "C"}
    ) as proc:
        try:
            if started is not None:
                started(proc.pid)
            for stream, dest, cap in ((proc.stdout, out, STDOUT_BYTES),
                                      (proc.stderr, log, STDERR_BYTES)):
                os.set_blocking(stream.fileno(), False)
                pipes.register(stream, selectors.EVENT_READ, (dest, cap))
            while pipes.get_map():
                for key, _ in pipes.select(remaining()):
                    dest, cap = key.data
                    space = cap - len(dest)
                    # At the exact cap still distinguish EOF from one more byte.
                    try:
                        chunk = os.read(key.fd, min(16384, space + 1))
                    except BlockingIOError:
                        continue
                    if len(chunk) > space:
                        raise subprocess.SubprocessError("completion exceeded byte limit")
                    if not chunk:
                        pipes.unregister(key.fileobj)
                    dest.extend(chunk)
            if proc.wait(timeout=remaining()) != 0:
                raise subprocess.SubprocessError("completion failed")
            remaining()
        finally:
            # Popen's context manager closes the pipes and reaps the direct child.
            if proc.returncode is None:
                proc.kill()
    return bytes(out), log


def complete(command, text, limit, grammar=None, *, timeout=TIMEOUT):
    constraint = ["--grammar", grammar] if grammar else []
    try:
        out, log = capture([*command, "-n", str(limit), *constraint, "-p", text], timeout)
    except (OSError, subprocess.SubprocessError):
        return None, None, None, True
    return out, *token_counts(log, limit), False


def infer(command, text):
    raw, *stats = complete(command, text, 2)
    return digit(raw) if raw is not None else None, *stats
