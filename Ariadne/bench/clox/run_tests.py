#!/usr/bin/env python3
"""clox's test suite without Dart: a port of upstream's tool/bin/test.dart
(copied as upstream/test.dart) for the "clox" suite, every test under
upstream/test except test/scanning and test/expressions (246 tests).  The 11
benchmarks print timings, not expected output; with --benchmarks they
are run too and pass if they end without a crash or a sanitizer
report.

    python3 run_tests.py CLOX [--benchmarks] [--wrap CMD] [-v]

Prints one line per failing test and a total; exits 1 if any fail.
A test fails if its standard output, its compile or runtime errors on
standard error, or its exit status (0, 65 compile error, 70 runtime
error) differ from the test's comments, exactly as test.dart checks
them.  A sanitizer report on standard error (a line starting '==N==' or
containing 'runtime error:') fails the test as SANITIZER.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.join(HERE, "upstream", "test")
SKIP = ("scanning", "expressions")

EXPECT = re.compile(r"// expect: ?(.*)")
ERROR = re.compile(r"// (Error.*)")
ERROR_LINE = re.compile(r"// \[((java|c) )?line (\d+)\] (Error.*)")
RUNTIME = re.compile(r"// expect runtime error: (.+)")
SYNTAX = re.compile(r"\[.*line (\d+)\] (Error.+)")
STACK = re.compile(r"\[line (\d+)\]")
NONTEST = re.compile(r"// nontest")
SANITIZER = re.compile(r"^==\d+==|runtime error:|^SUMMARY: ")


def parse(path):
    out, errs, rt, rt_line, code = [], set(), None, None, 0
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    for n, line in enumerate(lines, 1):
        if NONTEST.search(line):
            return None
        m = EXPECT.search(line)
        if m:
            out.append((n, m.group(1)))
            continue
        m = ERROR.search(line)
        if m:
            errs.add("[%d] %s" % (n, m.group(1)))
            code = 65
            continue
        m = ERROR_LINE.search(line)
        if m:
            if m.group(2) in (None, "c"):
                errs.add("[%s] %s" % (m.group(3), m.group(4)))
                code = 65
            continue
        m = RUNTIME.search(line)
        if m:
            rt, rt_line, code = m.group(1), n, 70
    return out, errs, rt, rt_line, code


def check(cmd, path):
    t = parse(path)
    if t is None:
        return None
    if os.path.relpath(path, TESTS).startswith("benchmark" + os.sep):
        return run_benchmark(cmd, path)
    exp_out, exp_errs, rt, rt_line, exp_code = t
    p = subprocess.run(cmd + [path], capture_output=True, timeout=600)
    so = p.stdout.decode("utf-8", "replace").splitlines()
    se = p.stderr.decode("utf-8", "replace").splitlines()
    fails = []
    san = [l for l in se if SANITIZER.search(l)]
    if san:
        fails.append("SANITIZER: " + san[0])
    if rt is not None:
        if len(se) < 2:
            fails.append("expected runtime error %r and got none" % rt)
        else:
            if se[0] != rt:
                fails.append("expected runtime error %r, got %r" % (rt, se[0]))
            ln = next((STACK.search(l) for l in se[1:] if STACK.search(l)), None)
            if ln is None:
                fails.append("expected a stack trace")
            elif int(ln.group(1)) != rt_line:
                fails.append("runtime error on line %s, expected %d" % (ln.group(1), rt_line))
    else:
        found = set()
        for l in se:
            m = SYNTAX.search(l)
            if m:
                e = "[%s] %s" % (m.group(1), m.group(2))
                if e in exp_errs:
                    found.add(e)
                else:
                    fails.append("unexpected error: " + l)
            elif l != "" and not SANITIZER.search(l):
                fails.append("unexpected stderr: " + l)
        for e in sorted(exp_errs - found):
            fails.append("missing error: " + e)
    if p.returncode != exp_code:
        fails.append("exit %d, expected %d" % (p.returncode, exp_code))
    if so and so[-1] == "":
        so.pop()
    got = [l for l in so]
    want = [o for _, o in exp_out]
    if got != want:
        fails.append("stdout differs: got %d lines, expected %d; first difference at line %d"
                     % (len(got), len(want),
                        next((i + 1 for i, (a, b) in enumerate(zip(got, want)) if a != b),
                             min(len(got), len(want)) + 1)))
    return fails


def run_benchmark(cmd, path):
    """A benchmark prints timings, so only: no crash, no sanitizer report.
    (string_equality.lox has more than 256 constants in one chunk, a
    compile error, status 65, upstream too.)"""
    p = subprocess.run(cmd + [path], capture_output=True, timeout=3600)
    se = p.stderr.decode("utf-8", "replace").splitlines()
    san = [l for l in se if SANITIZER.search(l)]
    if san:
        return ["SANITIZER: " + san[0]]
    if p.returncode not in (0, 65):
        return ["exit %d" % p.returncode]
    return []


def main(argv):
    args = list(argv)
    verbose = "-v" in args
    bench = "--benchmarks" in args
    wrap = []
    if "--wrap" in args:
        i = args.index("--wrap")
        wrap = args[i + 1].split()
        del args[i:i + 2]
    args = [a for a in args if a not in ("-v", "--benchmarks")]
    if len(args) != 1:
        print(__doc__)
        return 2
    cmd = wrap + [os.path.abspath(args[0])]
    paths = []
    for d, _, fs in os.walk(TESTS):
        rel = os.path.relpath(d, TESTS).split(os.sep)[0]
        if rel in SKIP or (rel == "benchmark" and not bench):
            continue
        paths += [os.path.join(d, f) for f in fs if f.endswith(".lox")]
    passed = failed = 0
    for path in sorted(paths):
        r = check(cmd, path)
        if r is None:
            continue
        name = os.path.relpath(path, TESTS)
        if r:
            failed += 1
            print("FAIL %s: %s" % (name, "; ".join(r[:3] if not verbose else r)), flush=True)
        else:
            passed += 1
            if verbose:
                print("PASS " + name)
    print("%d passed, %d failed" % (passed, failed))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
