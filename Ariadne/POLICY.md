# Ariadne: standing policy

The owner's standing decisions, in one place (EVALUATION.md §5 step 5,
§6 step 4).  They apply to every program; a program's
`bench/<program>/HUMAN_STEPS.md` logs only questions not answered here.

## Who decides what

| Decision | Who | Recorded in |
|---|---|---|
| The spec of a program's own function (internal funspec) | the prover agent; reported in its answer, not asked | the run's answer, the program's README |
| A trusted spec (an external function not verified from source) | the owner, once; reused by every later program | `libc/TRUSTED_SPECS.md` |
| A change to a frozen or shared spec (`libc/specs/`, a program's `spec_*.v`) | the owner | `HUMAN_STEPS.md` |
| A change to the C under verification | the owner, on a concrete input (below) | the program's README (numbered fixes), `HUMAN_STEPS.md` |
| A paid run and its budget | the owner | `HUMAN_STEPS.md`, `runs/budget.json` |
| The next target | the owner | `plan.md` §13 |

A wrong internal funspec cannot make a proof unsound: too weak a
precondition fails the function's own proof, too strong one fails its
caller's, and so `semax_prog` fails (plan.md §8, "sglib closes at
stage 1").  So internal specs are
not reviewed.  An agent that chooses a spec resting on an assumption
about its inputs (a size bound, which functions a pointer may hold)
says so in its answer.

## Metering

**Every model call that proves goes through `cli.py run` or `cli.py
split`,** which price it from the stream and charge `runs/budget.json`.
- No proof work in unmetered agents (for example Claude Code
  subagents of the orchestrating session).  huffman's last 18 bodies
  were proved that way (2026-12-01/02), so its cost per line is
  incomplete (EVALUATION.md §1).
- The orchestrating session only stages runs, merges their files,
  runs the free checks and writes the records.  Its own cost is not
  metered.

## Splitting a program among runs

`cli.py split NAME PLAN --from DIR` (`ariadne/split.py`): one fenced,
metered run per group of functions, in parallel, each in its own run
directory, then a merge and the check.
- Each group writes its proofs in one new file and removes only its
  own stubs.
- A group may change the spec of one of its own functions only if every
  proved body still compiles, and it reports the change with the input
  or state that shows the need.  It never changes the spec of another
  group's function.
- Needs across groups (a caller needs a stronger postcondition from a
  callee in another group) are reported in the answer; the next round
  gives them to the callee's group.

## Defects

If a body cannot be proved because the C is wrong, the run stops on
that function and reports a concrete input that triggers the fault,
reproduced under `run_asan.sh` where it can be.  The owner decides the
fix on that evidence.

**A program may rely only on what a callee's contract states.**
Example (huffman fix 15, 2026-12-02): `calculate_huffman_codes`
relied on `qsort` putting NULL entries last; `qsort_spec` promises only
a permutation, which allows `[NULL, N1, Lc]`, and then `m1->count`
dereferences NULL.  Such a dependence is a defect of the caller, fixed
in the caller, unless the callee's documented behaviour gives it, in
which case the spec is too weak and its change goes to the owner.  For
callbacks this is the Callbacks rule
(`bench/sglib_spec/CLIENT_SURVEY.md`, owner 2026-11-20).

## Standing decisions for every program

- **The claim.** Memory safety and leak freedom at `main`'s return:
  `main`'s postcondition holds only the allocator state and the
  globals (`bench/sglib_spec/CLIENT_SURVEY.md`, "Leak freedom", owner
  2026-11-17).  Functional correctness only where safety needs it.
- **libc.** Verify a libc function from source (musl, or Ariadne's own
  in `libc/ariadne/` where musl's cannot be verified); otherwise a
  trusted spec, approved once (`libc/README.md`).
- **libc globals.** `stdin`, `stdout`, `stderr` come from a
  `<program>_vst.c` unit with musl's definitions, as `picol_vst.c`.
- **`main`.** `main(argc, argv)` is proved as `<program>_main` for every
  `argv`, under a `main(void)` wrapper.
- **Shared tactics.** `vst/ariadne_tactics.v` is in every run directory;
  a tactic a proof needed that a later program would need too goes
  there.
- **Questions to the owner** lead with a concrete example (an input, a
  trace), show each option acting on it, and are logged in the
  program's `HUMAN_STEPS.md` with why a machine could not decide.
