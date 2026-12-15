"""Optional untrusted two-token proposer. Supply a local model explicitly."""
import os
import subprocess
import sys


def propose(path, live, fuel):
    prompt = ("RV64 threshold plan. 1 = replace, 0 = keep. "
              "Replace only if a1 is dead and fuel >= 2. Answer one digit.\n"
              "dead fuel=3 -> 1\nlive fuel=3 -> 0\ndead fuel=1 -> 0\n"
              f"{'live' if live else 'dead'} fuel={fuel} ->")
    try:
        out = subprocess.run(
            [os.environ.get("LLAMA_COMPLETION", "llama-completion"),
             "-m", path, "-ngl", "0", "-t", "2", "-c", "512", "-n", "2",
             "--temp", "0", "--seed", "42", "--no-display-prompt", "-no-cnv",
             "-p", prompt], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            timeout=15, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return None
    return {b"0": 0, b"1": 1}.get(out)


def trial(path):
    correct = 0
    veto = 0
    recovered = 0
    rows = subprocess.check_output(
        ["lake","env","lean","-DwarningAsError=true","--run",
         "runtime/Emit.lean","--decisions"], text=True, timeout=60).splitlines()
    if len(rows) != 8:
        raise RuntimeError("no Lean decision table")
    for row in rows:
        label, budget, plan = row.split()
        hint = propose(path, label=="true", int(budget))
        allowed = plan == "replace"
        correct += hint == int(allowed)
        veto += hint == 1 and not allowed
        recovered += hint != 1 and allowed
        print(row, "hint", hint)
    print("raw decisions correct", correct, "/ 8", "vetoed", veto, "missed", recovered)


if __name__ == "__main__":
    trial(sys.argv[1])
