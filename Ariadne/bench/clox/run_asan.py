#!/usr/bin/env python3
"""Build clox from SRC (default upstream/c) three ways and run the test
suite (run_tests.py) on each:

  plain    gcc -O2, no sanitizers;
  asan     gcc ASan + UBSan + LSan (-fno-sanitize-recover=all);
  stress   asan with DEBUG_STRESS_GC (a collection on every allocation);
           skipped if SRC has no collector (no `#undef DEBUG_STRESS_GC`
           in common.h, as c/).

SRC/../trusted.c is linked in if it exists (c/'s fmt_number).

    python3 run_asan.py [SRC] [--benchmarks]

Prints each build's failing tests and totals; exits 1 if any build
has a failure.  Sanitizer reports exit 23, never clox's 65 or 70.
"""
import glob
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_tests  # noqa: E402

SAN = ["-g", "-O0", "-fno-omit-frame-pointer", "-fsanitize=address,undefined",
       "-fno-sanitize-recover=all"]
BUILDS = [("plain", ["-O2"]), ("asan", SAN), ("stress", SAN)]


def has_collector(src):
    with open(os.path.join(src, "common.h")) as f:
        return "#undef DEBUG_STRESS_GC\n" in f.read()


def build(src, flags, out, stress):
    if stress:  # a copy whose common.h no longer #undefs DEBUG_STRESS_GC
        copy = out + "_src"
        shutil.copytree(src, copy)
        h = os.path.join(copy, "common.h")
        with open(h) as f:
            text = f.read()
        assert "#undef DEBUG_STRESS_GC\n" in text
        with open(h, "w") as f:
            f.write(text.replace("#undef DEBUG_STRESS_GC\n", ""))
        src = copy
    cfiles = sorted(glob.glob(os.path.join(src, "*.c")))
    trusted = os.path.join(src, "..", "trusted.c")  # c/'s fmt_number
    if os.path.exists(trusted):
        cfiles.append(trusted)
    cmd = ["gcc", "-std=c99", "-I", src] + flags + ["-o", out] + cfiles + ["-lm"]
    subprocess.run(cmd, check=True)


def main(argv):
    bench = "--benchmarks" in argv
    argv = [a for a in argv if a != "--benchmarks"]
    src = os.path.abspath(argv[0] if argv else os.path.join(HERE, "upstream", "c"))
    os.environ.update(ASAN_OPTIONS="detect_leaks=1:exitcode=23",
                      UBSAN_OPTIONS="print_stacktrace=1:exitcode=23",
                      LSAN_OPTIONS="exitcode=23", LC_ALL="C")
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, flags in BUILDS:
            if name == "stress" and not has_collector(src):
                print("== stress: skipped (no collector: common.h has no "
                      "#undef DEBUG_STRESS_GC)", flush=True)
                continue
            exe = os.path.join(tmp, "clox_" + name)
            build(src, flags, exe, name == "stress")
            print("== %s" % name, flush=True)
            bad |= run_tests.main([exe] + (["--benchmarks"] if bench else []))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
