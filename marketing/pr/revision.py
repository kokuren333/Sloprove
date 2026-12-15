"""PR 66. Offline snapshot checks only. No checkout, PR execution or gate verdict."""
from dataclasses import dataclass, replace
from pathlib import Path
import subprocess
import sys


# Public observations on 2026-12-15. Keep the two sources of "base" separate.
PR_BASE = "af8c545fa556663c3e803fa115690daf52b3f01e"
MAIN = "0660c88cf34e251d14f93e3826314a8765c17309"
HEAD = "966dd97f94748624ec2a9217675d267913f892f0"
MERGE = "742fcc12ede7eff02b07184dbdf575760f27dd5e"
BEFORE = "991df27cd63add8bc90f0ba2ff7e963f43d8ce97"
AFTER = "a4a321a4e85c8ca17a920928af163b2c6c761962"
BOUNDARY = "e66c4394c91ba72ee9a052b2fe66c6ca58164559"
ADDED = "7faf37e56d01a5437e76032c2dd067a385e40401"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def git(*args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "--no-replace-objects", "--no-lazy-fetch", *args],
        cwd=Path(__file__).resolve().parents[2], stdin=subprocess.DEVNULL,
        timeout=5, text=True)


def check_bases():
    git("merge-base", "--is-ancestor", PR_BASE, MAIN)
    require(git("rev-list", "--count", f"{PR_BASE}..{MAIN}") == "4\n", "history")
    paths = ("README.md", "tests/SessionRV64Boundary.lean", "tests/MotionJson.lean")
    for revision, blobs in [(PR_BASE, (BEFORE, BOUNDARY)), (MAIN, (BEFORE, BOUNDARY, ADDED))]:
        rows = git("ls-tree", revision, "--", *paths).splitlines()
        expected = [f"100644 blob {sha}\t{path}" for path, sha in zip(paths, blobs)]
        require(sorted(rows) == sorted(expected), "base snapshot")
    delta = git("diff-tree", "-r", "--no-commit-id", "--no-renames", "--no-ext-diff",
                "--no-textconv", "--name-status", PR_BASE, MAIN).splitlines()
    require(len(delta) == 14 and all(row.startswith("A\t") for row in delta)
            and "A\t" + paths[2] in delta, "base changes")
    print("bases: 4 commits, 14 additions, identical README and boundary test")


@dataclass(frozen=True)
class Record:
    base: str
    head: str
    merge: str | None
    before: str
    after: str
    tested: str | None


def compare(record):
    # For this README-only PR the integration target is the recorded test
    # merge against the independently resolved branch tip. Never infer CI.
    if (record.base, record.head) != (MAIN, HEAD):
        return "revision mismatch"
    if not record.merge or not record.tested:
        return "incomplete"
    if record.merge != MERGE or record.tested != record.merge:
        return "target mismatch"
    if (record.before, record.after) != (BEFORE, AFTER):
        return "blob mismatch"
    return "identifiers match"


def regression():
    # A synthetic positive control. There is no observed integration log.
    example = Record(MAIN, HEAD, MERGE, BEFORE, AFTER, MERGE)
    require(compare(example) == "identifiers match", "positive control")
    cases = [
        (replace(example, base=PR_BASE), "revision mismatch"),
        (replace(example, head=MERGE), "revision mismatch"),
        (replace(example, merge=None), "incomplete"),
        (replace(example, tested=None), "incomplete"),
        (replace(example, tested=HEAD), "target mismatch"),
        (replace(example, tested=PR_BASE), "target mismatch"),
        (replace(example, merge=HEAD, tested=HEAD), "target mismatch"),
        (replace(example, before=AFTER), "blob mismatch"),
        (replace(example, after=BEFORE), "blob mismatch"),
    ]
    for record, reason in cases:
        require(compare(record) == reason, reason)
    missed = sum((r.before, r.after) == (BEFORE, AFTER) for r, _ in cases)
    require(missed == 7, "blob-only control")
    print(f"synthetic: 1 match, {len(cases)} refused, blob-only missed {missed}")
    observed = Record(PR_BASE, HEAD, MERGE, BEFORE, AFTER, None)
    require(compare(observed) == "revision mismatch", "unreconciled PR base")
    require(compare(replace(observed, base=MAIN)) == "incomplete", "missing run")
    print("PR 66: HOLD, conflicting base observations and no tested merge supplied")


if __name__ == "__main__":
    require(len(sys.argv) == 1, "fixed fixture takes no arguments")
    check_bases()
    regression()
