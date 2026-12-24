"""Offline tests of the budget ledger (budget.py): refusal at the 20%
cap, the warning at 15%, the weekly reset, free models not charged, a
killed call charged its cap, calibration, the parsers of /usage,
Claude Code's JSON result and ccusage's report, `book` of a
transcript, and `snapshot` / `restore`.  No model calls.

    python3 test_budget.py
"""
import datetime as dt
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import budget  # noqa: E402

fails = []


def expect(name, cond, detail=""):
    print(("ok  " if cond else "FAIL") + f" {name}")
    if not cond:
        fails.append(name)
        print("    " + str(detail)[:800].replace("\n", "\n    "))


class Clock:
    def __init__(self, t):
        self.t = t

    def __call__(self):
        return self.t


T0 = dt.datetime(2026, 11, 2, 12, 0, tzinfo=dt.timezone.utc)
USE = {"claude-sonnet-5-5": {"input_tokens": 10, "output_tokens": 1000,
                             "cache_creation_input_tokens": 5000,
                             "cache_read_input_tokens": 30000,
                             "cost_usd": 1.0}}
tmp = tempfile.mkdtemp()
try:
    clock = Clock(T0)
    L = budget.Ledger(os.path.join(tmp, "budget.json"), now=clock)
    s = L.summary()
    expect("new ledger: empty, uncalibrated placeholder, caps 20/15",
           s["usd"] == 0 and not s["calibrated"]
           and s["pct_per_usd"] == budget.PLACEHOLDER_PCT_PER_USD
           and (s["cap_pct"], s["warn_pct"]) == (20.0, 15.0), s)
    # Placeholder 2% per USD: the cap is $10, the warning $7.50.
    r = L.reserve("prover", "claude-sonnet-5-5", 1.0)
    expect("reserve under the cap", r["ok"] and not r["warning"], r)
    L.release(r["id"])
    for _ in range(7):
        c = L.charge("prover", USE)
    expect("charge books USD and all four token kinds",
           L.summary()["usd"] == 7.0 and c["tokens"] == 36010
           and L.summary()["tokens"] == 7 * 36010, L.summary())
    expect("no warning at 14%", not c["warning"] and c["pct"] == 14.0, c)
    r = L.reserve("prover", "claude-sonnet-5-5", 1.0)
    expect("warning when the call may reach 15%",
           r["ok"] and r["warning"] and r["projected_pct"] == 16.0, r)
    c = L.charge("prover", USE, reservation=r["id"])
    expect("warning at 16% after the charge", c["warning"], c)
    L.charge("annotator", USE)
    r = L.reserve("prover", "claude-sonnet-5-5", 1.0)
    expect("reserve up to exactly the cap (18% + 2%)", r["ok"], r)
    L.release(r["id"])
    r = L.reserve("prover", "claude-sonnet-5-5", 1.5)
    expect("refused past the cap (18% + 3%)",
           not r["ok"] and r["projected_pct"] == 21.0, r)
    # Two runs at once: the first run's reservation counts against the
    # second, so together they cannot pass the cap.
    r1 = L.reserve("prover", "claude-sonnet-5-5", 0.75)
    r2 = L.reserve("prover", "claude-sonnet-5-5", 0.75)
    expect("a concurrent reservation counts against the cap",
           r1["ok"] and not r2["ok"] and r2["projected_pct"] == 21.0
           and L.summary()["pending_usd"] == 0.75, (r1, r2))
    L.charge("prover", {"claude-sonnet-5-5": {"cost_usd": 0.0}},
             reservation=r1["id"])
    expect("charging drops the reservation",
           L.summary()["pending_usd"] == 0, L.summary())
    r3 = L.reserve("prover", "claude-sonnet-5-5", 0.75)
    clock.t = T0 + dt.timedelta(hours=7)
    expect("a reservation older than PENDING_TTL stops counting",
           r3["ok"] and L.summary()["pending_usd"] == 0, L.summary())
    clock.t = T0
    snap = L.snapshot()
    expect("the refusals are recorded", len(snap["refusals"]) == 2,
           snap["refusals"])
    expect("roles kept apart",
           L.summary()["usd_by_role"] == {"prover": 8.0, "annotator": 1.0},
           L.summary())
    L.log_free("glm-5.3-flash", {"prompt_tokens": 60000,
                                 "completion_tokens": 3000})
    expect("free model logged, not charged",
           L.summary()["usd"] == 9.0
           and L.snapshot()["free"]["glm-5.3-flash"]["prompt_tokens"]
           == 60000, L.snapshot()["free"])
    c = L.charge("prover", {}, est_usd=1.0, model="claude-sonnet-5-5")
    e = L.snapshot()["week"]["prover"]["claude-sonnet-5-5"]
    expect("a call with no usage is charged its cap",
           c["usd"] == 1.0 and e.get("estimated_calls") == 1, e)
    # The weekly reset.
    clock.t = T0 + dt.timedelta(days=7, seconds=1)
    s = L.summary()
    snap = L.snapshot()
    expect("weekly reset: totals cleared, week archived",
           s["usd"] == 0 and len(snap["past_weeks"]) == 1
           and snap["past_weeks"][0]["usd"] == 10.0
           and snap["free"] == {}, snap["past_weeks"])
    r = L.reserve("prover", "claude-sonnet-5-5", 1.0)
    expect("after the reset calls are allowed again", r["ok"], r)
    clock.t = T0 + dt.timedelta(days=22)
    s = L.summary()
    expect("two missed resets roll twice",
           len(L.snapshot()["past_weeks"]) == 3
           and dt.datetime.fromisoformat(s["resets_at"]) > clock.t, s)
    # A /usage reading sets the reset time.
    L.record_reading({"pct": 30.0, "resets_at": budget.iso(
        clock.t + dt.timedelta(days=2))}, "test")
    expect("a /usage reading sets resets_at",
           L.snapshot()["resets_at_source"] == "/usage", L.snapshot())
    cal = L.calibrate(22.0, 110.0, "2026-11-01", "test")
    s = L.summary()
    expect("calibration: 22% over $110 = 0.2% per USD, stored with inputs",
           s["calibrated"] and abs(s["pct_per_usd"] - 0.2) < 1e-9
           and cal["since"] == "2026-11-01" and cal["usd"] == 110.0, cal)
finally:
    shutil.rmtree(tmp)

# Parsers.
text = ("Current session: 9% used · resets Nov 4, 11:09pm (America/"
        "Indiana/Indianapolis)\nCurrent week (all models): 22% used · "
        "resets Nov 6, 1:59am (America/Indiana/Indianapolis)\n")
u = budget.parse_usage(text, now=dt.datetime(2026, 11, 5, 3, 0,
                                             tzinfo=dt.timezone.utc))
expect("parse /usage: weekly % and reset (EST, UTC-5)",
       u["pct"] == 22.0 and u["resets_at"] == "2026-11-06T06:59:00+00:00", u)
u = budget.parse_usage(
    "Current week (all models): 3% used · resets Jan 2, 2am (UTC)",
    now=dt.datetime(2026, 12, 30, tzinfo=dt.timezone.utc))
expect("parse /usage: reset across the new year",
       u["resets_at"] == "2027-01-02T02:00:00+00:00", u)
expect("parse /usage: no weekly line gives None",
       budget.parse_usage("Current session: 9% used") is None)
res = {"total_cost_usd": 0.0247, "usage": {"input_tokens": 2},
       "modelUsage": {"claude-sonnet-5-5": {
           "inputTokens": 2, "outputTokens": 4,
           "cacheReadInputTokens": 3396, "cacheCreationInputTokens": 6068,
           "costUSD": 0.0247}}}
m = budget.by_model(res, "x")
expect("by_model reads modelUsage",
       m == {"claude-sonnet-5-5": {
           "input_tokens": 2, "output_tokens": 4,
           "cache_read_input_tokens": 3396,
           "cache_creation_input_tokens": 6068, "cost_usd": 0.0247}}, m)
m = budget.by_model({"total_cost_usd": 0.5, "usage": {
    "input_tokens": 1, "output_tokens": 2}}, "claude-sonnet-5-5")
expect("by_model falls back to usage and total_cost_usd",
       m["claude-sonnet-5-5"]["cost_usd"] == 0.5, m)
expect("ccusage: totals.totalCost",
       budget.ccusage_cost({"daily": [], "totals": {"totalCost": 12.5}})
       == 12.5)
expect("ccusage: sum of daily totalCost",
       budget.ccusage_cost({"daily": [{"totalCost": 1.5},
                                      {"totalCost": 2.0}]}) == 3.5)
# RunCap (--max-usd): a call's cap is min(per-call cap, what is left).
d = tempfile.mkdtemp()
try:
    rc = budget.RunCap(budget.Ledger(os.path.join(d, "l.json")), 6.0)
    g1 = rc.reserve("annotator", "m", 3.0)
    g2 = rc.reserve("prover", "m", 3.0)
    g3 = rc.reserve("prover", "m", 1.0)
    expect("run cap: two $3 calls take $6; nothing left, a third refused",
           g1["ok"] and g1["usd"] == 3.0 and g2["ok"] and not g3["ok"]
           and "run cap" in g3["error"], g3)
    rc.charge("annotator", {"m": {"cost_usd": 2.5}}, reservation=g1["id"])
    rc.release(g2["id"])
    g4 = rc.reserve("annotator", "m", 3.0)  # $3.50 left: the full $3
    g5 = rc.reserve("prover", "m", 1.0)     # $0.50 left: a $0.50 call
    expect("run cap: a charge counts what was spent, a release frees",
           g4["ok"] and g4["usd"] == 3.0 and rc.spent == 2.5, g4)
    expect("run cap: the last call gets what is left, not a refusal",
           g5["ok"] and g5["usd"] == 0.5, g5)
    rc.charge("prover", {"m": {"cost_usd": 0.5}}, reservation=g5["id"])
    rc.charge("annotator", {"m": {"cost_usd": 2.97}}, reservation=g4["id"])
    g6 = rc.reserve("prover", "m", 1.0)     # $0.03 left: below the minimum
    expect("run cap: below $0.05 left, refused",
           not g6["ok"] and "0.03 left" in g6["error"], g6)
    big = budget.RunCap(budget.Ledger(os.path.join(d, "l2.json")), 100.0)
    g7 = big.reserve("prover", "m", 1.0)
    expect("run cap: the per-call cap stays an upper bound",
           g7["ok"] and g7["usd"] == 1.0, g7)
finally:
    shutil.rmtree(d)
# book: a Claude Code transcript, each message id once (its largest
# output_tokens), priced with PRICES; a second booking refused.
d = tempfile.mkdtemp()
try:
    def line(mid, model, out, **u):
        return json.dumps({"type": "assistant", "message": {
            "id": mid, "model": model,
            "usage": dict(u, input_tokens=100, output_tokens=out)}}) + "\n"
    cc = {"cache_creation_input_tokens": 3000, "cache_read_input_tokens":
          50000, "cache_creation": {"ephemeral_1h_input_tokens": 1000,
                                    "ephemeral_5m_input_tokens": 2000}}
    tr = os.path.join(d, "agent.jsonl")
    open(tr, "w").write(
        json.dumps({"type": "user", "message": {"role": "user"}}) + "\n"
        + line("m1", "claude-opus-5-5", 10, **cc)
        + line("m1", "claude-opus-5-5", 400, **cc)
        + line("m1", "claude-opus-5-5", 10, **cc)
        + line("m2", "claude-opus-5-5", 200)
        + line("h1", "claude-haiku-5", 50))
    L = budget.Ledger(os.path.join(d, "l.json"))
    c = L.book("prover", tr, "merge of split6")
    m1 = (100 * 4 + 400 * 20 + 50000 * 0.2 + 1000 * 8 + 2000 * 5) / 1e6
    m2 = (100 * 4 + 200 * 20) / 1e6
    h1 = (100 * 4 + 50 * 20) / 1e6
    e = L.snapshot()["week"]["prover"]
    o = e["claude-opus-5-5"]
    expect("book: each message once, its largest output, priced",
           o["output_tokens"] == 600 and o["input_tokens"] == 200
           and o["cache_read_input_tokens"] == 50000
           and abs(o["cost_usd"] - (m1 + m2)) < 1e-9
           and abs(c["usd"] - (m1 + m2 + h1)) < 1e-9, (c, e))
    expect("book: another model priced the same, marked estimated",
           e["claude-haiku-5"].get("estimated_calls") == 1
           and "estimated_calls" not in o, e)
    b = L.snapshot()["bookings"]
    expect("book: the booking recorded with label and path",
           len(b) == 1 and b[0]["label"] == "merge of split6"
           and b[0]["transcript"] == tr, b)
    try:
        L.book("prover", tr)
        twice = True
    except ValueError:
        twice = False
    expect("book: the same transcript refused twice",
           not twice and len(L.snapshot()["bookings"]) == 1
           and abs(L.summary()["usd"] - c["usd"]) < 1e-9, L.snapshot())
finally:
    shutil.rmtree(d)
# snapshot / restore: the committed copy of the ledger.  Only temp paths;
# the CLI is given --ledger, --to and --from, never the defaults.
d = tempfile.mkdtemp()
try:
    live, snap = os.path.join(d, "runs", "l.json"), os.path.join(
        d, "ledger", "budget.json")

    def cli(*args):
        return subprocess.run(
            [sys.executable, os.path.join(HERE, "budget.py"),
             "--ledger", live, *args], capture_output=True, text=True)

    p = cli("snapshot", "--to", snap)
    expect("snapshot: refused with no ledger",
           p.returncode and "no ledger" in p.stderr
           and not os.path.exists(snap), p.stderr)
    L = budget.Ledger(live)
    L.charge("prover", USE)
    r = L.reserve("prover", "m", 1.0)
    p = cli("snapshot", "--to", snap)
    expect("snapshot: refused while a reservation is pending",
           p.returncode and "in progress" in p.stderr
           and not os.path.exists(snap), p.stderr)
    L.release(r["id"])
    p = cli("snapshot", "--to", snap)
    text = open(snap).read() if os.path.exists(snap) else ""
    expect("snapshot: writes the ledger, indent 1, trailing newline",
           p.returncode == 0 and text.endswith("}\n")
           and text.startswith('{\n "version"')
           and json.loads(text) == L.snapshot(), (p.stderr, text[:200]))
    p = cli("restore", "--from", snap)
    expect("restore: refused if the ledger exists",
           p.returncode and "exists" in p.stderr, p.stderr)
    os.remove(live)
    p = cli("restore", "--from", snap)
    expect("restore: the snapshot becomes the ledger",
           p.returncode == 0 and L.summary()["usd"] == 1.0
           and json.loads(text) == L.snapshot(), p.stderr)
finally:
    shutil.rmtree(d)
print(f"{'FAIL' if fails else 'PASS'}: {len(fails)} failed")
sys.exit(1 if fails else 0)
