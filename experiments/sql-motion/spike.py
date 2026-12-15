#!/usr/bin/env python3
"""Small offline SQL output experiment. See README.md for trust boundaries."""
import argparse
import hashlib
import json
import re
import sqlite3
import sys
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Repository checkout: reuse existing demos. Standalone archive: use local fixtures.
IN_TREE = HERE.parts[-2:] == ("experiments", "sql-motion")
DEMO = HERE.parent.parent / "demo" if IN_TREE else HERE
LO64, HI64 = -(1 << 63), (1 << 63) - 1
PUBLIC = ("move-100-2", "move-152-1")
REJECT = (0, None)
NUMBER = rb"(0|-?[1-9][0-9]*)"
WIRE = re.compile(rb'\{"op":"move","min":' + NUMBER + rb',"max":' + NUMBER
                  + rb',"step":' + NUMBER + rb'\}\n')


def check(test, message):
    if not test:
        raise AssertionError(message)


def parse(raw):
    """Only canonical bytes, LF included. No arbitrary input text enters SQL."""
    m = WIRE.fullmatch(raw) if len(raw) <= 80 else None
    if not m:
        raise ValueError("noncanonical move config")
    lo, hi, k = map(int, m.groups())
    if not (lo <= hi and 0 < k <= 32767 and -32768 <= lo-k and hi+k <= 32767):
        raise ValueError("unsafe config")
    return lo, hi, k


def reference(config, x, l, r):
    """Independent integer reference, in the style of MotionJson.tick."""
    lo, hi, k = config
    if not all(type(i) is int for i in (x, l, r)):
        return REJECT
    if not (lo <= x <= hi and l in (0, 1) and r in (0, 1)):
        return REJECT
    return 1, max(lo, min(hi, x + k*(r-l)))


# Tiny closed expression tree; movement branches do not use the reference formula.
ACCEPT = ("and", ("int", "x"), ("int", "l"), ("int", "r"),
          ("<=", "lo", "x"), ("<=", "x", "hi"),
          ("<=", 0, "l"), ("<=", "l", 1), ("<=", 0, "r"), ("<=", "r", 1))
MOVE = ("ite", ("=", "l", "r"), "x",
        ("ite", ("=", "l", 1),
         ("ite", ("<", "x", ("+", "lo", "k")), "lo", ("-", "x", "k")),
         ("ite", (">", "x", ("-", "hi", "k")), "hi", ("+", "x", "k"))))


def render(expr, constants=None):
    """SQL with integer literals when constants given; symbolic SMT-LIB otherwise."""
    sql = constants is not None
    if type(expr) is int:
        return str(expr)
    if isinstance(expr, str):
        return str(constants.get(expr, expr)) if sql else expr
    op, *args = expr
    a = [render(v, constants) for v in args]
    if op == "int":
        return f"(typeof({a[0]}) = 'integer')" if sql else "is_" + a[0]
    if not sql:
        return f"({op} {' '.join(a)})"
    if op == "ite":
        return f"(CASE WHEN {a[0]} THEN {a[1]} ELSE {a[2]} END)"
    if op == "and":
        return "(" + "\n          AND ".join(a) + ")"
    return f"({a[0]} {op} {a[1]})"


def compile_sql(raw):
    constants = dict(zip(("lo", "hi", "k"), parse(raw)))
    return f"""-- Bind ?1=x, ?2=left, ?3=right. One row: (1, integer) or (0, NULL).
WITH input(x,l,r) AS (VALUES (?1,?2,?3)),
checked AS (
  SELECT x,l,r, CASE WHEN {render(ACCEPT, constants)}
                     THEN 1 ELSE 0 END AS accepted
  FROM input
)
SELECT accepted,
       CASE WHEN accepted = 1 THEN
         {render(MOVE, constants)}
       ELSE NULL END AS next_x
FROM checked;
"""


def model():
    return f"""; Model check, not a verification of SQLite or of the printers.
(set-logic QF_NIA)
(declare-const lo Int)
(declare-const hi Int)
(declare-const k Int)
(declare-const x Int)
(declare-const l Int)
(declare-const r Int)
(declare-const is_x Bool)
(declare-const is_l Bool)
(declare-const is_r Bool)
(assert (and (<= lo hi) (< 0 k) (<= k 32767)
             (<= (- 32768) (- lo k)) (<= (+ hi k) 32767)))
(define-fun valid () Bool
  (and is_x is_l is_r (<= lo x hi) (or (= l 0) (= l 1)) (or (= r 0) (= r 1))))
(define-fun candidate_ok () Bool {render(ACCEPT)})
(define-fun candidate () Int {render(MOVE)})
(define-fun y () Int (+ x (* k (- r l))))
(define-fun spec () Int (ite (< y lo) lo (ite (> y hi) hi y)))
(define-fun fits ((v Int)) Bool (<= (- 32768) v 32767))
; 1. No disagreement on acceptance, including non-integer tags.
(push)
(assert (xor valid candidate_ok))
(check-sat)
(pop)
; 2. Non-vacuous accepted domain.
(assert candidate_ok)
(check-sat)
; 3. Is there an accepted output unequal to clamp, or outside the interval?
(push)
(assert (or (distinct candidate spec) (< candidate lo) (> candidate hi)))
(check-sat)
(pop)
; 4. Any overflowing intermediate for a signed 16-bit implementation?
(push)
(assert (not (and (fits (- r l)) (fits (* k (- r l))) (fits y)
                  (fits (+ lo k)) (fits (- hi k)) (fits (+ x k)) (fits (- x k)))))
(check-sat)
(pop)
; 5. Negative control: reversing right's sign should yield a counterexample.
(push)
(assert (= lo 0)) (assert (= hi 100)) (assert (= k 2))
(assert (= x 0)) (assert (= l 0)) (assert (= r 1))
(assert (distinct {render(MOVE).replace('(+ x k)', '(- x k)')} spec))
(check-sat)
(pop)
"""


def z3_check(source):
    """Optional: Linux libz3 C API. No binding downloads or shell steps."""
    import ctypes as c
    lib = c.CDLL("libz3.so.4")
    ptr, string = c.c_void_p, c.c_char_p

    def func(name, result, *args):
        fn = getattr(lib, "Z3_" + name)
        fn.argtypes, fn.restype = args, result
        return fn

    config = func("mk_config", ptr)()
    ctx = func("mk_context", ptr, ptr)(config)
    func("del_config", None, ptr)(config)
    try:
        out = func("eval_smtlib2_string", string, ptr, string)(ctx, source.encode())
        results = out.decode().split()
        check(results == ["unsat", "sat", "unsat", "unsat", "sat"], results)
        return dict(version=func("get_full_version", string)().decode(), checks=results)
    finally:
        func("del_context", None, ptr)(ctx)


def run(db, sql, args):
    # Python bool would otherwise become an INTEGER; oversized ints cannot bind.
    for v in args:
        if type(v) not in (int, float, str, bytes, type(None)):
            return REJECT
        if type(v) is int and not (LO64 <= v <= HI64):
            return REJECT
        # UTF-8 cannot represent surrogate code points carried in a Python str.
        if type(v) is str and re.search(r"[\ud800-\udfff]", v):
            return REJECT
    row, = db.execute(sql, args).fetchall()
    return row


def equivalent(a, b):
    # Python compares 1 == 1.0; storage class is part of this contract.
    return a == b and tuple(map(type, a)) == tuple(map(type, b))


def compare(db, sql, cfg, args):
    expected = reference(cfg, *args)
    actual = run(db, sql, args)
    check(equivalent(actual, expected), (cfg, args, actual, expected))
    return actual


def invalid_configs(good):
    bad = [
        good.replace(b"move", b"jump"), good.replace(b":0,", b":-32768,"),
        good.replace(b"}", b',"min":0}'), good.replace(b"}", b',"extra":0}'),
        good.replace(b'"min":0,', b""), good.replace(b"}", b""), good+good,
        good + b" ", good[:-1], good[:-1] + b"\r\n", b"[]\n", b"", b"\xff",
        good.replace(b":0,", b":-0,"), good.replace(b",", b", "), b" " * 81,
    ]
    bad += [good.replace(b"152", alt)
            for alt in (b"false", b"1.0", b"1e2", b'"152"', b"0152", b"-1", b"32767")]
    bad += [good.replace(b":1}", b":" + alt + b"}")
            for alt in (b"0", b"-1", b"32768")]
    for raw in bad:
        try:
            compile_sql(raw)
        except ValueError:
            continue
        raise AssertionError(("config should be rejected", raw))
    return len(bad)


def validate(db, name, raw, sql):
    cfg = lo, hi, k = parse(raw)
    count = 0
    for args in product(range(lo, hi+1), (0, 1), (0, 1)):
        check(compare(db, sql, cfg, args)[0] == 1, args)
        count += 1
    out = dict(name=name, bounds=cfg, in_range=count,
               config_sha256=hashlib.sha256(raw).hexdigest(),
               sql_sha256=hashlib.sha256(sql.encode()).hexdigest())
    # Each of these cases really reaches SQLite via parameter binding.
    probes = [None, 0.0, 1.0, -0.5, float("inf"), float("nan"),
              str(lo), "1", "", b"0", b"", LO64, HI64]
    controls = [(lo-1, 1, 0), (hi+1, 0, 1), (lo, -1, 0), (lo, 2, 0),
                (hi, 0, -1), (hi, 0, 2), (None, None, None),
                (HI64, 0, 1), (LO64, 1, 0)]
    for idx, v in product(range(3), probes):
        row = [lo, 0, 1]
        row[idx] = v
        controls.append(tuple(row))
    for args in controls:
        check(compare(db, sql, cfg, args) == REJECT, args)
    host = [(lo, True, 1), (lo, 0, False), (True, 0, 1),
            (HI64+1, 0, 1), (LO64-1, 1, 0), (lo, 0, 1 << 100),
            ("\ud800", 0, 1), (lo, "\udfff", 1), (lo, 0, "a\ud801b")]
    for args in host:
        check(compare(db, sql, cfg, args) == REJECT, args)
    out.update(sql_rejections=len(controls), host_rejections=len(host))
    return out


def controls(db, sql):
    plain, = db.execute("SELECT typeof(?1+1), typeof(?2-1), typeof(?3+1), ?4+1",
                        (HI64, LO64, None, "1")).fetchall()
    check(plain == ("real", "real", "null", 2), plain)
    # SQLite receives integer 1 if a Python caller binds True directly.
    raw_bool, = db.execute(sql, (True, 0, 1)).fetchall()
    safe_bool = run(db, sql, (True, 0, 1))
    check(equivalent(raw_bool, (1, 3)) and safe_bool == REJECT, (raw_bool, safe_bool))
    # Negative controls touch the actual SQL text, not the integer reference.
    mutants = []
    for name, old, new, args in (
        ("wrong_sign", "(x + 2)", "(x - 2)", (0, 0, 1)),
        ("missing_type_guard", "(typeof(x) = 'integer')", "1", (0.0, 0, 0)),
        ("missing_range_guard", "(x <= 100)", "1", (101, 0, 0)),
    ):
        check(sql.count(old) == 1, (name, old))
        baseline = run(db, sql, args)
        mutant = run(db, sql.replace(old, new), args)
        check(not equivalent(baseline, mutant), name)
        mutants.append(dict(name=name, args=args, baseline=baseline, mutant=mutant))
    return dict(unguarded_sql_examples=plain, raw_bool=raw_bool,
                host_bool=safe_bool, mutants=mutants)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--z3", action="store_true", help="require system libz3.so.4")
    ap.add_argument("--emit", type=Path, metavar="NEW_DIR",
                    help="create a new directory of generated SQL and SMT fixtures")
    args = ap.parse_args()
    raw = {n: (DEMO / (n + ".json")).read_bytes() for n in PUBLIC}
    check(parse(raw[PUBLIC[0]]) == (0, 100, 2), "unexpected public config 1")
    check(parse(raw[PUBLIC[1]]) == (0, 152, 1), "unexpected public config 2")
    for name, lo, hi, k in (
        ("signed-wide", -32767, 32766, 1), ("wide-stride", -1, 0, 32767),
        ("singleton", -4, -4, 3), ("cross-zero", -3, 5, 2),
    ):
        raw[name] = ('{"op":"move","min":%d,"max":%d,"step":%d}\n' %
                     (lo, hi, k)).encode()
    artifacts = {n + ".sql": compile_sql(b) for n, b in raw.items() if n in PUBLIC}
    artifacts["model.smt2"] = model()
    folder = args.emit or HERE / "generated"
    if args.emit:
        folder.mkdir(exist_ok=False)
        for n, s in artifacts.items():
            (folder / n).write_bytes(s.encode())
    # A clean in-tree checkout runs from the in-memory outputs only.
    if args.emit or not IN_TREE or folder.exists():
        for n, s in artifacts.items():
            check((folder / n).read_bytes() == s.encode(), "artifact mismatch: " + n)
    db = sqlite3.connect(":memory:")
    try:
        db.execute("PRAGMA query_only=ON")
        results = []
        for n, b in raw.items():
            sql = artifacts[n + ".sql"] if n in PUBLIC else compile_sql(b)
            results.append(validate(db, n, b, sql))
        total = lambda key, rows: sum(row[key] for row in rows)
        result = dict(python=sys.version.split()[0], sqlite=sqlite3.sqlite_version,
                      public_pairs=total("in_range", results[:2]),
                      synthetic_pairs=total("in_range", results[2:]),
                      sql_rejections=total("sql_rejections", results),
                      host_rejections=total("host_rejections", results),
                      config_rejections=invalid_configs(raw[PUBLIC[1]]),
                      mismatches=0, cases=results,
                      controls=controls(db, artifacts[PUBLIC[0] + ".sql"]),
                      z3=z3_check(artifacts["model.smt2"]) if args.z3 else "not requested")
        print(json.dumps(result, ensure_ascii=True, indent=2))
    finally:
        db.close()


if __name__ == "__main__":
    main()
