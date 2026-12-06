"""A split run: one fenced, metered prover run per group of functions,
in parallel, from the same starting proof; then a merge and the check
(POLICY.md, "Splitting a program among runs").

The plan is a TOML file:

    usd = 15.0                # per group (default: the target's cap_usd)
    seconds = 18000           # per group (default 10 h)
    [[group]]
    name = "codes"            # the group's run directory
    file = "huff_codes.v"     # the one proof file the group writes
    functions = ["reverse_bits", "new_code"]   # proves body_<f> for each

Staging, no model call (runs/NAME/split-<time>/):
  start/    the starting proof (--from), with every group's file in
            proof_files.txt before the target's proof file (an empty
            placeholder unless the start has it) and imported by that
            file, so a group's edits to shared files are only its own
            stub removals and spec changes;
  <group>/  one ordinary run directory per group (session.stage), from
            start/, its task ending with the group's part.
Then the groups run in parallel (session.execute: each reserves and is
charged its own budget in runs/budget.json, metered from its stream); a
group stops when its own body lemmas are all Qed and every file
compiles.  merged/ is then the three-way merge of each shared file
(start/ the base) plus each group's file, and the check runs on it.
The split's summary.json has each group's cost and lemmas, the
conflicts, the total cost and the verdict.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check as checker  # noqa: E402
import session  # noqa: E402
import targets  # noqa: E402

NOTE = """
## Your part: one group of a split run

This run is one of {n} runs in parallel, each proving one group of the
program's functions from the same starting proof; afterwards their
files are merged.  Your group: {functions}.

* Write your proofs, with their helper lemmas, in `{file}` only.  It is
  already listed in `proof_files.txt` and imported by `{proof}`.  The
  other groups' files ({others}) are theirs: do not edit them.
* In the shared files, change only this: delete the `Admitted` stubs of
  your functions' body lemmas, and (below) a spec of one of your
  functions.  Do not reorder or reformat anything else, so the merge is
  clean.
* You may change the spec of one of YOUR functions only if it is wrong
  (unprovable, or too weak for a caller) and every proved body still
  compiles.  Say in your answer what changed and why, with the input or
  state that shows the problem.  Never change another function's spec.
* If you need a different spec from a function of another group (or a
  caller in another group needs one from you), do not make the change:
  say in your answer which function, what change, and why.
* You are done when every one of your functions' `body_` lemmas ends
  with `Qed` and every file compiles.  The other groups' lemmas and the
  program's goals stay open here; that is expected.
* If a body cannot be proved because the C is wrong, stop on that
  function and give the input that triggers the fault.
"""


def load_plan(path, t):
    p = tomllib.load(open(path, "rb"))
    groups = p.get("group", [])
    assert groups, "a plan needs at least one [[group]]"
    names = [g["name"] for g in groups]
    files = [g["file"] for g in groups]
    fns = [f for g in groups for f in g["functions"]]
    assert len(set(names)) == len(names), "group names repeat"
    assert len(set(files)) == len(files), "group files repeat"
    assert len(set(fns)) == len(fns), "a function is in two groups"
    for g in groups:
        assert re.fullmatch(r"\w+", g["name"]), g["name"]
        assert re.fullmatch(r"\w+\.v", g["file"]), g["file"]
        assert g["file"] != t["proof"] and g["file"] not in targets.files(t)
    return {"usd": p.get("usd") or t["cap_usd"],
            "seconds": int(p.get("seconds", 10 * 3600)), "groups": groups}


def make_start(t, previous, start, groups):
    """start/: the starting proof, with the groups' files placed."""
    os.makedirs(start)
    files = checker.proof_list(t, previous)
    for f in files:
        shutil.copy(os.path.join(previous, f), start)
    proof = t["proof"]
    new = [g["file"] for g in groups if g["file"] not in files]
    for f in new:
        open(os.path.join(start, f), "w").write(
            "(* Proofs of one group of a split run (ariadne/split.py). *)\n")
    files = files[:-1] + new + files[-1:]
    open(os.path.join(start, "proof_files.txt"), "w").write(
        "\n".join(files) + "\n")
    path = os.path.join(start, proof)
    text = open(path).read()
    mods = ["%s.%s" % (t["lib"], g["file"][:-2]) for g in groups]
    missing = [m for m in mods if not re.search(r"\b%s\b" % re.escape(m),
                                                text)]
    if missing:
        goal = "|".join(map(re.escape, t.get("goals", {})))
        m = re.search(r"^(Lemma|Theorem)\s+(%s)\b" % goal, text, re.M)
        assert m, "no goal lemma in %s to import the groups' files before" % proof
        text = (text[:m.start()] + "Require Import %s.\n\n" % " ".join(missing)
                + text[m.start():])
        open(path, "w").write(text)
    return files


def group_done(fns):
    def done(s):
        return (all(s.get("lemmas", {}).get("body_" + f) == "Qed" for f in fns)
                and not any(v.startswith("does not compile")
                            for v in s.get("violations", [])))
    return done


def merge(start, runs, merged, files, groups):
    """merged/: each shared file merged three ways, each group's file
    copied.  Returns the conflicts, [(file, group)]."""
    os.makedirs(merged)
    own = {g["file"]: g["name"] for g in groups}
    conflicts = []
    shutil.copy(os.path.join(start, "proof_files.txt"), merged)
    for f in files:
        if f in own:
            shutil.copy(os.path.join(runs[own[f]], f), merged)
            continue
        base = os.path.join(start, f)
        cur = open(base).read()
        for g in groups:
            theirs = os.path.join(runs[g["name"]], f)
            if not os.path.exists(theirs) or open(theirs).read() == open(base).read():
                continue
            with tempfile.TemporaryDirectory() as tmp:
                mine = os.path.join(tmp, "mine")
                open(mine, "w").write(cur)
                r = subprocess.run(["git", "merge-file", "-p", "-L", "merged",
                                    "-L", "start", "-L", g["name"], mine,
                                    base, theirs], capture_output=True,
                                   text=True)
            if r.returncode:
                conflicts.append((f, g["name"]))
            cur = r.stdout
        open(os.path.join(merged, f), "w").write(cur)
    return conflicts


def run(name, plan_path, previous, dry_run=False, ledger_path=None):
    t = targets.load(name)
    plan = load_plan(plan_path, t)
    groups = plan["groups"]
    previous = os.path.abspath(previous)
    split = os.path.join(targets.ARIADNE, "runs", name.replace("/", "_"),
                         time.strftime("split-%Y%m%d-%H%M%S"))
    start = os.path.join(split, "start")
    files = make_start(t, previous, start, groups)
    shutil.copy(plan_path, os.path.join(split, "plan.toml"))
    ctxs = {}
    for g in groups:
        others = ", ".join("`%s`" % h["file"] for h in groups if h is not g)
        note = NOTE.format(n=len(groups), functions=", ".join(
            "`%s`" % f for f in g["functions"]), file=g["file"],
            proof=t["proof"], others=others or "none")
        ctxs[g["name"]] = session.stage(name, plan["usd"], start, note,
                                        run=os.path.join(split, g["name"]))
    if dry_run:      # fences written, every group staged: nothing runs
        for c in ctxs.values():
            session.fence(c)
        return {"split": split, "groups": {k: c["run"] for k, c in ctxs.items()}}
    results = {}

    def one(g):
        try:
            kw = {"ledger_path": ledger_path} if ledger_path else {}
            results[g["name"]] = session.execute(
                ctxs[g["name"]], seconds=plan["seconds"],
                done=group_done(g["functions"]), **kw)
        except Exception as e:   # recorded; the other groups go on
            results[g["name"]] = {"error": repr(e)}
    threads = [threading.Thread(target=one, args=(g,)) for g in groups]
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    merged = os.path.join(split, "merged")
    conflicts = merge(start, {k: c["run"] for k, c in ctxs.items()},
                      merged, files, groups)
    s = checker.check(name, merged)
    out = {"target": name, "split": split, "plan": plan, "groups": {},
           "conflicts": conflicts, "verdict": s["verdict"],
           "violations": s["violations"], "lemmas": s.get("lemmas", {})}
    total = 0.0
    for g in groups:
        r = results.get(g["name"], {})
        usd = r.get("total_cost_usd") or 0.0
        total += usd
        out["groups"][g["name"]] = {
            "usd": usd, "end": r.get("end"), "refused": r.get("refused"),
            "error": r.get("error"), "seconds": r.get("seconds"),
            "lemmas": {f: (r.get("check") or {}).get("lemmas", {}).get(
                "body_" + f) for f in g["functions"]},
            "answer": (r.get("answer") or "")[-4000:]}
    out["total_cost_usd"] = round(total, 6)
    json.dump(out, open(os.path.join(split, "summary.json"), "w"), indent=1)
    return out
