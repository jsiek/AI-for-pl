#!/usr/bin/env python3
"""Differential test of the fixed clox (c/ + trusted.c) against upstream.

Builds upstream/c with plain gcc and the fixed sources with ASan + UBSan
+ LSan, runs every .lox under upstream/test on both (benchmarks
included), and requires the same standard output, standard error and
exit status (for benchmark/, which print timings, only standard error
and exit status) and no sanitizer report; the same for three command lines (the REPL
on standard input, a usage error, a missing file).  Then runs the bug
reproducers on the fixed build, expecting the fixed behavior:

  C1  repro/c1_stack_overflow.lox: runtime error "Stack overflow." with
      a stack trace, exit 70;
  C2  `echo 'print 1;' | clox /dev/stdin`: prints 1, exit 0;
  C3  repro/c3_concat_overflow.lox: runtime error "String too long."
      with a stack trace, exit 70 (needs about 4 GB of memory).

    python3 diff_upstream.py [-j N]

Prints PASS/FAIL per check and totals; exits 1 on any FAIL.
"""
import concurrent.futures
import glob
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.join(HERE, "upstream", "test")
SAN = ["-g", "-O0", "-fno-omit-frame-pointer", "-fsanitize=address,undefined",
       "-fno-sanitize-recover=all"]
SANITIZER = re.compile(rb"^==\d+==|runtime error:|^SUMMARY: ", re.M)


def build(out, src, extra, flags):
    cfiles = sorted(glob.glob(os.path.join(src, "*.c"))) + extra
    subprocess.run(["gcc", "-std=c99", "-I", src] + flags + ["-o", out]
                   + cfiles + ["-lm"], check=True)


def run(exe, path, stdin=None):
    p = subprocess.run([exe, path], input=stdin, capture_output=True,
                       timeout=3600)
    return p.returncode, p.stdout, p.stderr


def compare(up, fix, path):
    """Failure messages for one test program."""
    bench = os.path.relpath(path, TESTS).startswith("benchmark" + os.sep)
    a, b = run(up, path), run(fix, path)
    fails = []
    if SANITIZER.search(b[2]) or b[0] == 23:
        fails.append("sanitizer report: %r" % b[2][:200])
    if a[0] != b[0]:
        fails.append("exit %d, upstream %d" % (b[0], a[0]))
    if a[2] != b[2]:
        fails.append("stderr differs: %r vs upstream %r" % (b[2][:120], a[2][:120]))
    if not bench and a[1] != b[1]:
        fails.append("stdout differs")
    return fails


def same_cli(up, fix, args, stdin):
    """The same output and status for a command line (REPL, usage, ...)."""
    a = subprocess.run([up] + args, input=stdin, capture_output=True, timeout=60)
    b = subprocess.run([fix] + args, input=stdin, capture_output=True, timeout=60)
    fails = []
    if SANITIZER.search(b.stderr) or b.returncode == 23:
        fails.append("sanitizer report")
    if (a.returncode, a.stdout, a.stderr) != (b.returncode, b.stdout, b.stderr):
        fails.append("differs: %r vs upstream %r"
                     % ((b.returncode, b.stdout, b.stderr), (a.returncode, a.stdout, a.stderr)))
    return fails


REPL = b"var a = 1;\nprint a + 2;\nprint nil();\nfun f() { return a; }\nprint f;\nprint f() / 3;\n"


def runtime_error(fix, name, message):
    code, out, err = run(fix, os.path.join(HERE, "repro", name))
    lines = err.decode("utf-8", "replace").splitlines()
    fails = []
    if SANITIZER.search(err):
        fails.append("sanitizer report")
    if not lines or lines[0] != message:
        fails.append("first stderr line %r" % (lines[:1],))
    if not any(re.match(r"\[line \d+\] in ", l) for l in lines[1:]):
        fails.append("no stack trace")
    if code != 70:
        fails.append("exit %d" % code)
    return fails


def repro_c2(fix):
    code, out, err = run(fix, "/dev/stdin", stdin=b"print 1;\n")
    fails = []
    if SANITIZER.search(err):
        fails.append("sanitizer report")
    if out != b"1\n":
        fails.append("stdout %r" % out)
    if code != 0:
        fails.append("exit %d" % code)
    return fails


def main(argv):
    jobs = int(argv[argv.index("-j") + 1]) if "-j" in argv else os.cpu_count()
    os.environ.update(ASAN_OPTIONS="detect_leaks=1:exitcode=23",
                      UBSAN_OPTIONS="print_stacktrace=1:exitcode=23",
                      LSAN_OPTIONS="exitcode=23", LC_ALL="C")
    paths = sorted(glob.glob(os.path.join(TESTS, "**", "*.lox"), recursive=True))
    passed = failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        up, fix = os.path.join(tmp, "clox_upstream"), os.path.join(tmp, "clox_fixed")
        build(up, os.path.join(HERE, "upstream", "c"), [], ["-O2"])
        build(fix, os.path.join(HERE, "c"), [os.path.join(HERE, "trusted.c")], SAN)
        checks = [(os.path.relpath(p, TESTS), compare, (up, fix, p)) for p in paths]
        checks += [("REPL on standard input", same_cli, (up, fix, [], REPL)),
                   ("usage (two arguments)", same_cli, (up, fix, ["a", "b"], b"")),
                   ("missing file", same_cli, (up, fix, [os.path.join(tmp, "none.lox")], b"")),
                   ("repro C1 (stack overflow)", runtime_error,
                    (fix, "c1_stack_overflow.lox", "Stack overflow.")),
                   ("repro C2 (clox /dev/stdin from a pipe)", repro_c2, (fix,)),
                   ("repro C3 (string concatenation overflow)", runtime_error,
                    (fix, "c3_concat_overflow.lox", "String too long."))]
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            results = pool.map(lambda c: (c[0], c[1](*c[2])), checks)
            for name, fails in results:
                if fails:
                    failed += 1
                    print("FAIL %s: %s" % (name, "; ".join(fails)), flush=True)
                else:
                    passed += 1
                    print("PASS " + name, flush=True)
    print("%d passed, %d failed (%d test programs, 3 command lines, "
          "3 reproducers)" % (passed, failed, len(paths)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
