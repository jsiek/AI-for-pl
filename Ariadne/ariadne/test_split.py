"""Tests of split.py and of session.py's meter, with no model call:

  merge    two groups' edits to a shared file merge three ways; edits of
           the same line are reported as a conflict;
  stage    a dry run of a 2-group split of libc-qsort: each group's file
           is in proof_files.txt before the proof file and imported by
           it, and each group's fence denies the other group;
  meter    session.execute with a fake `claude` on PATH (libc-strlen,
           the check in the VST image, about a minute each):
           ok      a session with a result is charged its total_cost_usd;
           killed  a session cut off before its result is charged the
                   meter's estimate from the stream, not $0;
  with     --with: the directories copied to with/<basename>/ without
           build outputs; two directories with one basename refused;
  once     --once: the fake `claude` runs once although the proof stays
           open and budget is left for a restart (the check in the VST
           image).

    python3 test_split.py [case ...]
"""
import json
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import session  # noqa: E402
import split  # noqa: E402
import targets  # noqa: E402

sys.path.insert(0, os.path.join(targets.ARIADNE, "harness"))
import budget  # noqa: E402


def case_merge():
    with tempfile.TemporaryDirectory() as d:
        base = ["a", "b", "c", "d", "e", "f", "g"]
        for n in ("start", "g1", "g2"):
            os.makedirs(os.path.join(d, n))
        w = lambda n, ls: open(os.path.join(d, n, "s.v"), "w").write(
            "\n".join(ls) + "\n")
        w("start", base)
        open(os.path.join(d, "start", "proof_files.txt"), "w").write(
            "s.v\ng1.v\ng2.v\n")
        w("g1", ["a", "c", "d", "e", "f", "g"])              # drops b
        w("g2", ["a", "b", "c", "d", "e", "F", "g"])         # edits f
        groups = [{"name": "g1", "file": "g1.v"}, {"name": "g2", "file": "g2.v"}]
        for g in groups:
            open(os.path.join(d, g["name"], g["file"]), "w").write("x\n")
        runs = {g["name"]: os.path.join(d, g["name"]) for g in groups}
        c = split.merge(os.path.join(d, "start"), runs, os.path.join(d, "m"),
                        ["s.v", "g1.v", "g2.v"], groups)
        got = open(os.path.join(d, "m", "s.v")).read().split()
        assert c == [] and got == ["a", "c", "d", "e", "F", "g"], (c, got)
        w("g1", ["a", "b", "c", "d", "e", "f1", "g"])        # same line as g2
        c = split.merge(os.path.join(d, "start"), runs, os.path.join(d, "m2"),
                        ["s.v", "g1.v", "g2.v"], groups)
        assert c == [("s.v", "g2")], c
    print("merge: ok")


def case_stage():
    with tempfile.TemporaryDirectory() as d:
        plan = os.path.join(d, "plan.toml")
        open(plan, "w").write(
            'usd = 1.0\n[[group]]\nname = "ins"\nfile = "q_ins.v"\n'
            'functions = ["qsort_insertion"]\n'
            '[[group]]\nname = "merge"\nfile = "q_merge.v"\n'
            'functions = ["qsort_merge"]\n')
        out = split.run("libc-qsort", plan,
                        os.path.join(targets.ARIADNE, "libc", "proofs"),
                        dry_run=True)
    try:
        ins = out["groups"]["ins"]
        files = open(os.path.join(ins, "proof_files.txt")).read().split()
        assert files == ["q_ins.v", "q_merge.v", "verif_qsort.v"], files
        v = open(os.path.join(ins, "verif_qsort.v")).read()
        assert "Require Import Libc.q_ins Libc.q_merge." in v
        task = open(os.path.join(ins, "TASK.md")).read()
        assert "Your group: `qsort_insertion`" in task
        f = json.load(open(os.path.join(ins, "fence.json")))
        other = out["groups"]["merge"]
        assert any(other in a for a in f["command"]), "other group not denied"
        assert any(os.path.join(out["split"], "start") in a
                   for a in f["command"]), "start/ not denied"
    finally:
        shutil.rmtree(out["split"])
        for g in out["groups"].values():
            for ext in (".tool", ".spend", ".stderr"):
                if os.path.exists(g + ext):
                    os.remove(g + ext)
    print("stage: ok")


FAKE = r'''#!/usr/bin/env python3
import json, os, sys
def ev(e): print(json.dumps(e), flush=True)
if os.environ.get("FAKE_COUNT"):
    open(os.environ["FAKE_COUNT"], "a").write("x")
u = {"input_tokens": 1000, "cache_read_input_tokens": 100000,
     "cache_creation_input_tokens": 20000, "output_tokens": 1}
ev({"type": "stream_event", "event": {"type": "message_start",
    "message": {"id": "m1", "usage": u}}})
ev({"type": "stream_event", "event": {"type": "message_delta",
    "usage": {"output_tokens": 5000}}})
if os.environ["FAKE_MODE"] == "ok":
    ev({"type": "result", "subtype": "success", "total_cost_usd": 0.5,
        "num_turns": 1, "result": "body_strlen PROVED",
        "usage": dict(u, output_tokens=5000)})
sys.exit(0 if os.environ["FAKE_MODE"] == "ok" else 1)
'''


def case_meter():
    # the stream above, priced: 1000*4 + 100000*0.2 + 20000*8 + 5000*20
    est = (1000 * 4.0 + 100000 * 0.2 + 20000 * 8.0 + 5000 * 20.0) / 1e6
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "bin"))
        fake = os.path.join(d, "bin", "claude")
        open(fake, "w").write(FAKE)
        os.chmod(fake, 0o755)
        path0 = os.environ["PATH"]
        os.environ["PATH"] = os.path.join(d, "bin") + os.pathsep + path0
        try:
            for mode, want in (("ok", 0.5), ("killed", est)):
                os.environ["FAKE_MODE"] = mode
                ledger = os.path.join(d, "budget_%s.json" % mode)
                run = os.path.join(targets.ARIADNE, "runs", "test_split",
                                   "meter-" + mode)
                shutil.rmtree(run, ignore_errors=True)
                ctx = session.stage("libc-strlen", 2.0, os.path.join(
                    targets.ARIADNE, "libc", "proofs"), run=run)
                s = session.execute(ctx, ledger_path=ledger,
                                    done=lambda c: True)
                charged = budget.Ledger(ledger).summary()["usd_by_role"]["prover"]
                assert abs(s["total_cost_usd"] - want) < 1e-6, (mode, s)
                assert abs(charged - want) < 1e-6, (mode, charged)
                print("meter %s: charged $%.4f" % (mode, charged))
        finally:
            os.environ["PATH"] = path0
            shutil.rmtree(os.path.join(targets.ARIADNE, "runs", "test_split"),
                          ignore_errors=True)
    print("meter: ok")


def case_with():
    with tempfile.TemporaryDirectory() as d:
        for f in ("a/x.v", "a/x.vo", "a/.x.aux", "a/.lia.cache",
                  "a/stream_1.jsonl", "a/check_s.json", "a/check_1/r.json",
                  "a/sub/y.v", "a/sub/y.glob", "b/z.v", "o/a/w.v"):
            os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            open(os.path.join(d, f), "w").write("x\n")
        run = os.path.join(d, "run")
        session.stage("libc-strlen", 1.0, run=run, inputs=[
            os.path.join(d, "a"), os.path.join(d, "b") + "/"])
        w = os.path.join(run, "with")
        got = sorted(os.path.relpath(os.path.join(p, f), w)
                     for p, _, fs in os.walk(w) for f in fs)
        assert got == ["a/check_s.json", "a/sub/y.v", "a/x.v", "b/z.v"], got
        try:
            session.stage("libc-strlen", 1.0, run=os.path.join(d, "run2"),
                          inputs=[os.path.join(d, "a"), os.path.join(d, "o/a")])
            raise AssertionError("duplicate basename accepted")
        except ValueError as e:
            assert "named a" in str(e), e
        assert not os.path.exists(os.path.join(d, "run2"))
    print("with: ok")


def case_once():
    # libc-strlen with no starting proof stays open; $5 leaves room for a
    # restart after the fake's $0.50, so only --once stops it
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "bin"))
        fake = os.path.join(d, "bin", "claude")
        open(fake, "w").write(FAKE)
        os.chmod(fake, 0o755)
        path0 = os.environ["PATH"]
        os.environ["PATH"] = os.path.join(d, "bin") + os.pathsep + path0
        os.environ["FAKE_MODE"] = "ok"
        os.environ["FAKE_COUNT"] = os.path.join(d, "count")
        s = None
        try:
            s = session.run("libc-strlen", 5.0, once=True,
                            ledger_path=os.path.join(d, "budget.json"))
            n = len(open(os.path.join(d, "count")).read())
            assert n == 1 and len(s["sessions"]) == 1, (n, s["sessions"])
            assert s["check"]["verdict"] != "PROVED", s["check"]["verdict"]
        finally:
            os.environ["PATH"] = path0
            del os.environ["FAKE_COUNT"]
            if s:
                shutil.rmtree(s["run"])
                for ext in (".tool", ".spend", ".stderr"):
                    if os.path.exists(s["run"] + ext):
                        os.remove(s["run"] + ext)
    print("once: ok")


CASES = {"merge": case_merge, "stage": case_stage, "meter": case_meter,
         "with": case_with, "once": case_once}

if __name__ == "__main__":
    for name in sys.argv[1:] or list(CASES):
        CASES[name]()
