# GTSFNu: moving the GTSFImp DGG proof toward the cambridge26 calculus

Status: Steps 0, 1a and 2 done (Step 2 on 2026-12-18); Step 1b put
off; Step 3 (parametricity) done, with free theorems up to `free-k`;
on 2026-12-21 the reflexive-proxy lemma and the composition free
theorem (`free-comp`) were mechanized (draft PR #274).  Step 3's own
relation was later retired: the guarantee's relation gives parametricity
(draft PR #276, [one-relation.md](one-relation.md)).  The relation's
entries and descriptors, as this plan describes them, were later replaced
by runtime imprecision (PR #278,
[runtime-imprecision.md](runtime-imprecision.md)).

Sources:

* **c26**: `papers/cambridge26.lagda.md` (Siek, Thiemann, Wadler,
  version 25 with Phil's notes at the top).  Line numbers below are
  that file's.
* **GTSFImp**: the starting point.  Its dynamic gradual guarantee
  (DGG) is proved by a step-indexed logical relation
  (`GTSFImp/notes/overview.md`, Section 10).
* **GTSF's ν calculus**: `GTSF/Coercions.agda`, `GTSF/NuTerms.agda`,
  `GTSF/NuReduction.agda`, `GTSF/NuStore.agda`, with progress and
  preservation in `GTSF/proof/DGG/Core/NuProgress.agda` and
  `NuPreservation.agda`; rationale in `GTSF/notes.md`, "Strict
  Coercions" (lines 200-650).
* **The comparison**: `GTSFImp/notes/cambridge26-comparison.md`.  It
  cites the copy `GTSF/cambridge26.lagda.md`, so its c26 line numbers
  are that copy's.


## Why: one example

The more precise program (mp) instantiates a polymorphic function twice;
the less precise one (lp) casts it to `★ → ★` once (comparison,
Section 3.1).  The lp's side:

    GTSFImp   V ⟨ inst X. (？X ↦ X!) ⟩
              —→[β₁:=★]   …  (β-inst)
              —→[β₂:=β₁]  …  (β-gen, inside the instantiation)
    GTSFNu    V ⟨ ν̅α. α♯→α♭ ⟩
              —→          να:=★. V α ⟨ α♯→α♭ ⟩
              —→_{β₁:=★}  V β₁ ⟨ β₁♯→β₁♭ ⟩
              (V′⟨να.d[α]⟩) β₁  —→  V′ ⟨ d[β₁] ⟩    (no allocation)

GTSFImp allocates once for every `∀` layer an instantiation passes
through.  GTSF's ν calculus, like c26, allocates once per instantiation
site.  In GTSFImp the lp's instantiation inside a cast allocates, so a
`∀` clause that re-runs it lands in a world it did not choose.  That is
why the relation needs reserved right names and replay (overview,
"Replay: the right may allocate first").  Under GTSF's rules this
re-run allocates nothing.  The paper check
(`notes/step2-paper-check.md`) found that this holds unless the
instantiation reaches a `ν̅`, which a widening `∀X.ν̅γ.i̅` allows; so
Step 2 keeps replay for that case and removes the semantic leaves and
codes of the `∀` clauses (Step 2, "Expected result").


## Goal

A DGG proof, by the GTSFImp logical relation, for a calculus that is
c26's (types, coercions, terms and reduction, lines 2451-2775) except
for the departures listed below, each with a recorded reason.

The proof technique stays the logical relation.  c26's narrowing,
term narrowing and simulation proof (3188-5054) are not adopted: term
narrowing was designed for the simulation proof, and there is reason
to think it is flawed (comparison, Section 3.3: in version 25 it
relates an lp that blames to an mp that is a value).  The relation
keeps its own cast-calculus precision, adapted at each step.

The headline theorem stays GTSFImp's source-level guarantee
(`GradualGuarantee.agda`), with the compiler retargeted at each step.


## Departures from c26

| departure | reason |
|---|---|
| ν and instantiation as in GTSF's ν calculus: coercion typing has a mode for each variable a coercion binds (`id-only`, `tag-or-id`, `seal-or-id`); the binder `να:=A. L α ⟨c[α]⟩` takes any term `L`; the application `V α` exists only at run time, at the newest name, and is created only by the allocation step | type preservation.  Example (`GTSF/notes.md` 251-297): `(V⟨να.α?⟩) β —→ V⟨β?⟩`, and c26 types `β?` only if `β ∉ dom(Σ)` (line 2499), but `β` was just allocated.  Modes check the occurrence against its binder instead. |
| no `RuntimeOK` invariant (GTSF has one): an allocation that shifts a `V α` off the newest name turns it into `blame` (Step 2) | smaller.  Example (overview, "No RuntimeOK"): `(να′:=B. L α′ ⟨e⟩) · (V α) —→[α′:=B] … · blame` is typed, so preservation holds without the invariant; compiled programs never form such a term. |
| keep GTSFImp's restriction on `να.c` (GTSFImp's GenSafe on `gen`, `CastTerms.agda` 62-104): its source type is not `★`, and its body `c` holds no projection or other check that can fail, and does not start with `ν̅`.  Neither c26's coercion typing (only `A ≠ ★`, line 2492) nor GTSF's `cast-gen` (`GTSF/Coercions.agda` 685) has the second half; c26's narrowing grammar (`i ::= g \| να.i`, 3195) excludes the leading `ν̅`. | otherwise a failing check hides under `να` and runs at instantiation instead of at the cast.  Example (c26, lines 72-93): `0⟨ℕ!⟩⟨(★→★)?⟩` blames, but `0⟨ℕ!⟩⟨να.(★→★)?;(α!→α?)⟩` is a value, so the guarantee fails for the pair.  GenSafe forces `(★→★)?; να.(α!→α?)`, which blames at the cast as the lp does.  (`GTSFImp/Rationale.md`, "Instantiation does not perform observable computation".)  A leading `ν̅` would make `(V⟨να.ν̅γ.d⟩) α` allocate `γ`, a second case for replay (paper check, Section 6). |
| a cast's typing `⊢⟨⟩` has two parts where c26 has one judgment `c : A ⇒_Σ B`: the coercion is typed intrinsically, `c : μ ⊢ A ⇝ B` (types and modes, no store), and a separate predicate, validity `Σ ⊢♯ c` (`Coercion.agda` 365), checks it against the store (every seal's representation) and checks that the body of every `νX. c` is GenSafe | the store is kept out of the coercion's type because instantiation reuses a coercion in a new store.  Example: `(W⟨∀X.c⟩) α —→ (W α)⟨c⟩` keeps the same `c`, valid at `Σ, X` before the step and needed at `Σ, α:=A` after; preservation moves the validity proof (`⊢♯-transport`, `proof/TypeSafety/Preservation.agda` 191-196), whereas a store in `c`'s type would make the step rewrite `c`.  GenSafe does not depend on the store, but it is checked in validity, not in the constructor `νᶜ_`, so that the embedding `⌈_⌉` stays total on evidence.  Example: the evidence `gen X. inst Y. (？Y ↦ ？X)` is not eager and embeds to `νX. ν̅Y. …`, whose `ν` body is not GenSafe; with GenSafe in `νᶜ_`, `⌈_⌉` would need an `Eager` premise at every use, including every row of the cast lemma (`⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)`, `proof/LR/CastLemma.agda` 966), where now `Eager` is needed only where validity is produced. |
| keep `∀⊑★`, the ground `∀★` and the rules for `∀X.X` (`bot-elim`, `bot⊑★`, `bot-intro`), for now | they decide which source programs type-check (without them `∀X. ℕ ⊑ ★` fails); `∀★` exists so that a `∀` below `★` by `∀⊑★` can be injected.  Revisit after Step 2. |
| keep GTSFImp's source language, compiler and source-level theorem | c26 has no source language |
| keep GTSFImp's cast-calculus precision, not c26's narrowing and term narrowing | see Goal |
| keep GTSFImp's sides inside the proof (more precise on the left; c26 puts it on the right) | avoids rewriting every lemma |


## Notation

As close to c26 as possible, in the notes and in the Agda, above all
for the ν forms.  GTSFImp's and GTSF's names are replaced, not kept as
aliases:

| c26 | GTSFImp | GTSF | GTSFNu |
|---|---|---|---|
| `να.c[α]` | `gen X. c` | `gen A c` | `να.c[α]` |
| `ν̅α.c[α]` | `inst X. c` | `inst B c` | `ν̅α.c[α]` |
| `να:=A. L α ⟨c[α]⟩` | — | `ν A L c` | `να:=A. L α ⟨c[α]⟩` |
| `V α` | `V ⦂∀ B [A]` | `V •` | `V α` (run time only) |
| `α♯`, `α♭` | `seal α A`, `unseal α A` | `seal A α`, `unseal α A` | `α♯`, `α♭` |
| `G!`, `G?ℓ` | `c !`, `？ c` (fused) | `G !`, `G ？` | fused, written `c;G!`, `G?;c`; `G!`, `G?ℓ` only if Step 1b is done |
| `id_A`, `c;d`, `c→d`, `∀X.c` | `id`, —, `c ↦ d`, `∀ᶜ c` | `id A`, `c ︔ d`, `c ↦ d`, `` `∀ c `` | `id_A`, `c;d`, `c→d`, `∀X.c` |
| `—→_{α:=A}` | `—→[ bind A ]` | `—→[ bind A ]` | `—→_{α:=A}` in the notes |

Where Agda cannot follow c26, the Agda uses the nearest symbol and the
table in the development's README records it.  Known cases: `;`, `→`
and `:=` are reserved in Agda (so `c ⨟ d`, `c ↦ d`, and a separate
argument for the type of `να:=A`); bound variables are de Bruijn
indices, so `να.c[α]` is `ν c` and `V α` is applied at index 0.
Agda accepts `ν̅` (with the combining macron), `α♯` and `α♭` in
names (checked with Agda 2.8.0, `--safe`).


## The directory

**`GTSFNu`**: "GTSF" for the lineage; "Nu" for the ν binder, as in
`GTNF` and `PolyNuBar`.


## How every step is run

1. A branch `gtsfnu-step-N` and a draft PR at the start.
2. First commit: the step's design section in `GTSFNu/notes/overview.md`,
   with the before/after trace of an example program.
3. Counterexample hunt before the bulk Agda work: run the step's risk
   list on concrete programs (the O1 programs of the comparison,
   Section 3.1; c26 Examples 8, 19, 20, 21).  If a lemma the step
   needs is false, stop and bring the counterexample back for a
   design decision.
4. Definitions, then type safety, then the relation's definitions
   (`proof/LR/Relation.agda` checks, termination included), then the
   proofs bottom-up, committing and pushing each group of modules that
   checks.
5. Done when `make check` passes (`--safe`, no postulates).  The PR
   records the full build's time, the relation's definition size (code
   lines and declared names of `Steps`, `Desc`, `World`, `Relation`,
   `Precision`), the development's total size, and what was deleted.
6. Merged before the next step starts.

Long proof repairs go to background agents with complete briefs that
carry the repository's Bash rules.

Recorded timing, for scale: a full check of GTSFImp's
`GradualGuarantee.agda` took 223 to 275 s (PR #257).

Blast-radius figures are grep counts over GTSFImp's 135 Agda files
outside parametricity (69,152 lines): lines that mention the step's
constructs.  They are rough and overlap.


## Step 0: set up

Copy into `GTSFNu/` the part of GTSFImp that the DGG uses: the import
closure of `GradualGuarantee.agda` and `TypeSafety.agda`, plus the
examples.  Leave out parametricity (`Parametricity*`, `Param*`,
`FreeTheorems`, `Resizing`, `proof/Param`), `alt/` and `experimental/`.
Add `README.md`, `Makefile`, `All.agda`, `notes/overview.md`
(GTSFImp's, trimmed to the DGG) and a root README entry.

No language change.  Exit: `make check` passes; baseline time and
sizes recorded.


## Step 1a: seals as coercions

Step 1 was split in two (2026-12-15): 1a, seals, is the part this
experiment needs; 1b, c26's tags, projections and `;`, may not be
needed and is decided later (see Step 1b).

**Change.**
* Coercions: GTSFImp's (`id`, `↦`, `∀ᶜ`, the fused `c !` and `？ c`,
  `inst`, `gen`) plus the seals `α♯` and `α♭`.  Notation as in c26 for
  the forms that exist (`id_A`, `c→d`, `∀X.c`, `να.c`, `ν̅α.c`, `α♯`,
  `α♭`); the fused tags keep GTSFImp's constructors and are written
  `c;G!` and `G?;c` in the notes, which is what they are in c26.
* Removed: GTSFImp's separate conversions (`↑`, `↓`, `Conv↑`,
  `Conv↓`) and the reveal/conceal steps (`β-reveal-*`, `β-conceal-*`,
  `id-reveal`, `id-conceal`), whose work `c→d` and `∀X.c` now do.
* Reduction: c26's rules for `α♯ α♭`; the rest as in GTSFImp.
* Allocation stays as in GTSFImp: `β-Λ` allocates and wraps the
  generated coercion `B[α♯]` (GTSF's `reveal`, `GTSF/Coercions.agda`
  79-100), as GTSF's earlier store-allocating rule did
  (`GTSF/notes.md` 288-292).  `B[α♯]` is built from `id`, `→`, `∀`,
  `α♯`, `α♭` only, with no `;`.  `να.c` and `ν̅α.c` keep GTSFImp's
  `gen` and `inst` semantics for now (`ν̅α.c` still closes its body at
  `★`); Step 2 gives them c26's.
* Coercion typing: GTSFImp's consistency modes carry over, with a rule
  for each seal; GTSF's mode-typed judgment is the reference.
* GenSafe is restated for the seals: the body of a suspended `να.c`
  holds no projection `？ c`, and does not start with `ν̅`; seals are
  allowed.

**Example.**  `(ΛX. λx.x) ⦂∀ (X⇒X) [ℕ]` steps, allocating `α:=ℕ`, to
`(λx.x) ⟨α♯→α♭⟩` instead of `(λx.x) ↑ (seal α ℕ ↦↑ unseal α ℕ)`.

**Relation and proofs.**  The conversion lemmas (`ConvLemma`,
`ConvMain`, `ConvRight`, `ConvClose`, `ConvLambda`) become the `α♯`
and `α♭` rows of the cast lemma.  The codes' right wrapper `rseal`
describes `⟨α♯⟩` as before.

**Risks.**
* Seals are not consistency evidence, so
  `consistency-iff-common-lower` (stated for cross-free evidence) may
  need restating for seal-free coercions.
* `B[α♯]` walks the whole type and leaves proxies such as `id_ℕ→α♭`;
  whether an oracle-like closure is still needed is open (comparison,
  Section 5).
* Mixing `α!` and `α♯` on one name: c26's own example (2520-2542)
  breaks its invariant (i).  The modes must rule this out, or the
  relation must not depend on it.

Blast radius: conversions 3,395 lines in 73 files.


## Step 1b: c26's tags, projections and `;` (to be decided)

**Undecided whether to do it.**  Decide after Step 1a merges, or
after Step 2 if Step 1a shows no need.

**What it would change.**  Split the fused `c !` and `？ c` into
`c;G!` and `G?;c` with a general `c;d`; c26's rules for `id`, `;`,
`→`, `G! G?`, with blame labels; remove the steps `ground` and
`expand`; choose a normal form for casts.

**Against.**  GTSFImp's fused forms already have the shape of c26's
normal forms `i̅;G!` and `G?;i` (3194-3200), so the gain may be only
notation.  A general `;` is a risk for the cast lemma, which now
inducts on consistency evidence, where every cast is in normal form:
splitting `M⟨c;d⟩` into `M⟨c⟩⟨d⟩` needs the intermediate type to be
related by precision to the other side's type, and in general it is
not.

**If done**, start with a paper check: does the proof need a general
`;`, or only `G?;i` and `i̅;G!`?  Do the `ground`/`expand` steps then
go, and does c26's reduction ever build a `;` outside the normal
forms?  The normal form would be GTSF's normal coercions
(`narrowing-determinedᵐ`) or c26's grammar; whichever is chosen must
keep GenSafe and `EagerCast`'s role.

**Relation and proofs**, if done: the cast lemma gains `;` rows and
loses the `ground`/`expand` rows; the code wrapper `rtag` describes
`⟨α!⟩` as before.

Blast radius: fused tags and projections 1,531 lines in 58 files.


## Step 2: ν and instantiation, as in GTSF

**Done (2026-12-18), draft PR #265.**  `make check` passes (`--safe`,
no postulates, no holes; clean build 171 s).  The design, the local
choices and the findings F1-F4 are in `notes/overview.md` (Sections 5,
6 and 10).

**Change.**
* Terms: the binder `να:=A. L α ⟨c[α]⟩`; the application `V α`, at
  run time only.
* Reduction (c26, 2737-2762; as mechanized in `GTSF/NuReduction.agda`):
  * `(ΛX.V) α —→ V[α]`
  * `(V⟨∀X.c⟩) α —→ V α ⟨c[α]⟩`
  * `(V⟨να.c⟩) α —→ V⟨c[α]⟩`: no allocation, no reveal
  * `V⟨ν̅α.c⟩ —→ να:=★. V α ⟨c[α]⟩`
  * `E[να:=A. V α ⟨c[α]⟩] —→_{α:=A} E[V α ⟨c[α]⟩]`: the only allocation
* Deleted: Step 1a's temporary `∀♯X.c` and its allocating rule `β-∀♯`,
  together with `β-Λ`'s, `β-inst`'s and `β-gen`'s allocation.
* Typing: GTSF's typing of the binder and of `V α` (`⊢ν`, `⊢•`)
  (GTSF's run-time invariant `RuntimeOK`, `GTSF/NuTerms.agda`, turned
  out not to be needed; see Departures); GTSF's modes for coercions; `Λ`-bound variables get no store entry
  (`GTSF/NuStore.agda`).  GTSF's `cast-gen` gains GenSafe (Step 1a), so
  GTSF's preservation proof must be redone with it; check that
  `(V⟨να.c⟩) α —→ V⟨c[α]⟩` preserves it, since `V⟨c[α]⟩` must again be
  a value or step without a hidden check.
* Compilation: the source `L [A]` becomes `να:=A. L α ⟨B[α♯]⟩`, where
  `B[α♯]` is the coercion from `B[α]` to `B[A]` (c26's embedding of
  System F, 2466-2471).
* Type safety: port GTSF's `NuProgress` and `NuPreservation`.

**Expected result** (paper check, `notes/step2-paper-check.md`,
decided 2026-12-15).  A `∀` clause quantifies over futures with one
new name on each side, the newest, relating `Vl α` to `Vr β` (to `Vr`
for a left-only binder), instead of over codes `S`.  The bound
variable is then a name with a world entry, so the following go:
* the semantic leaves (`sem`, `RelΩ`, `leafBelow`, `descBelow`,
  `leafG`, `descG`, `onlyLeaf`, `laterΩ`, `leafBelowS`, `onlyLeafS`);
* the codes of the `∀` clauses (`SDesc`, `WFS`, `OnlyS`, `leftTyS`,
  `rightTyS`, `peelSL`, `peelSR`), `∸1-≤′`, and probably `𝒱<`.

That is the part of the relation the simplification experiments
(PRs #258, #259) could not reach.

**Result.**  As expected, the semantic leaves, the codes and `∸1-≤′`
went, and so did the conversion lemma's oracles (`ConvClose`);
`Monotone` went from 1,539 to 1,028 lines and `ConvLemma` from 5,102
to 2,372.  The relation's definitions went from 601 code lines and
166 definitions (main) to 543 and 149, and then, with option Q
(Decision 5), to 615 and 172 (`metrics_nu.py`).  Two changes were not
expected: the producer of a `∀` clause chooses the new left name's
tag (F2, Decision 4), and correspondences gained linked variables
(`rvar`, `link`, rule `∀⊑ᴸ`, clause `allLink`) with lemma L and one
cast-lemma row for every right `ν̅` (F3, Decision 5).  Deleted: Step
1a's `ConvMain`, `ConvLambda`, `CaseBUnwrap`, `CaseBClose`, `CaseBV6`,
`StarAgree`, and in the F3 work `Case6`, `Case6Ob`, `CaseBAllInst`,
`caseGenInstO`, the `NotAllᶜ` shapes, `instAllOP`, `genAllOP`,
`instAllAll`, `caseInstInst` and `F3Rows`.

**Replay stays** (option B of the paper check).  Re-running an
instantiation allocates when it reaches a `ν̅` under a `∀X` cross.
Example: the lp casts `U = ΛX.ΛY.λx.λy.x` by `∀X.ν̅γ.(id_X→γ♯→id_X)`
and then to `★→★→★`; each run of `W β₁` allocates a new `γ`, so a
re-run from a world that holds the program's `β₂` produces `β₃`
(paper check, "The counterexample").  The reserved scope (`Prefix`,
`pres`, `consumeᴾ`, `Steps`, `Grows`) and replay (`Replay.agda`,
`AtReplay`, `PreTy`, case 6) are kept, and replay is re-proved for
this path.  The reduction rules are as above, with no change.

**Open items, as resolved.**
* The cast lemma uses its hypothesis in an intermediate world where
  the lp's new name is the newest (paper check, Section 4); whether
  this works in the replay cases.  It does once the producer copies
  the hypothesis's tag (finding F2, Decision 4); it is lemma L's case
  `here` (overview, Section 15, R3).
* F2's failing case (the `•⊑` case at `B = ★`) with a name in place
  of a semantic leaf (paper check, Section 1).  It works: the entry,
  read at the same stage after peeling the left seal, gives the budget
  the target needs (overview, Section 15, R4).

Blast radius: allocation and replay 597 lines in 43 files; `gen`/`inst`
(to become `να`/`ν̅α`) 1,397 lines in 53 files; every user of a `∀` clause.


## Step 3: relational parametricity

**Status (2026-12-18).**  Paper check done
(`notes/param-paper-check.md`, runs checked in
`notes/ParamNuRuns.agda`); no lemma the port needs is false.  Stop case
1 is gone (the run below, checked, returns `g`).  Stop case 2 has an
analogue only at non-atomic types:
`k2 [ℕ⇒ℕ] [𝔹] g true` returns `g ⟨id_ℕ→id_ℕ⟩ ⟨id_ℕ→id_ℕ⟩`.  So
`R≈`, `Close` and `sem` entries leave the relation, and `free-id` is
exact at every closed `A`.  `free-k` is not exact; three alternatives
are recorded there (Section 3) for a decision.  The binder's case is
the cast lemma plus weakening, with no reveal lemma, closure lemma or
compositionality.  The Agda port followed; its result is below.

**Result (2026-12-21), draft PR #272: done.**  `make check` passes
(`--safe`, no postulates, no holes; clean build 192 s).  Design
note: `notes/parametricity.md`.
* Proved: the open fundamental property (`fundamental`, contexts
  `liftsᵗ Δ`), `parametricity` for closed terms,
  `parametricity-compileᴱ`, and the free theorems in binder form,
  exact for every closed type and every value argument: `free-id`
  (`W ≐ V`), `free-id-compileᴱ`, `free-choice`, `free-const`,
  `free-empty`, `free-iter-id`.
* `free-k` (alternative (a)): the result is the first argument under
  reflexive proxies (`IdWrap`), which admits run 2's `g ⟨p⟩ ⟨p⟩`;
  design note, Section 10.  No lemma was found false.
* Size: 5,690 lines in 24 files (top-level `ParamWorld`,
  `ParamRelation`, `Parametricity`, `FreeTheorems`, `Resizing`, and
  `proof/Param/`), against GTSFImp's 9,847 lines in 37 files; the free
  theorems are 1,529 of them.
* Deleted relative to GTSFImp's `proof/Param`: `Reveal`, `RevealKit`,
  `RevealPair`, `RevealR`, `RevealSyntax`, `Closure`, `ClosureR`,
  `Comp`, `CompatConv`, `CompatTyApp`, `CompatTyAbs`, `CastInst`,
  `CastGen`, `BindSide`; from the relation, `R≈`, `Close`, `IdStep`,
  `Refl`, `SealFree` and the semantic entries.  Added: `CastBind` (the
  binder, shared by `compat-ν` and the cast lemma's `ν̅` row).

**IdWrap ⊆ 𝒱 paper check (2026-12-21), draft PR #274.**  The lemma
"a value under reflexive proxies is related to the bare value" holds if
each proxy's type is the relation's type
(`notes/idwrap-paper-check.md`, runs in `notes/IdWrapRuns.agda`);
without that premise `$3 ⟨id_ℕ → id_ℕ⟩` against `$3` at `ℕ` is a
counterexample.  Composition (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`) would follow
relationally: `F [ℕ⇒ℕ] [ℕ⇒ℕ] (λh. λx. h x) g` returns
`λx. (g ⟨p⟩ ⟨p⟩) x`, related at `ℕ ⇒ ℕ` to `f g`'s `λx. g x`, not equal
to it under proxies.  Mechanized (2026-12-21): the lemma
(`proof/Param/ReflProxy.agda`), a typed `IdWrap`, and `free-comp` /
`free-comp-base` (`FreeTheorems.agda`); nothing on paper was false.

**Goal.**  GTSFImp's parametricity result (`GTSFImp/notes/parametricity.md`,
PR #247) for GTSFNu: the fundamental property of a relational
interpretation for cast-calculus terms typed in a source-shaped
context, its corollary for `compileᴱ`, and the free theorems.  Judged
by the general fundamental property; the free theorems are a barometer.

**Why it may come out simpler than GTSFImp's.**  GTSFImp's two stop
cases came from substitution into casts (`β-∀`, Section 1 there) and
from identity conversions (Section 9), and its relation reads a type
variable up to identity wrappers (`R≈`, `IdWrap`).  GTSFNu has neither
mechanism: instantiation substitutes nothing and conversions are gone.
GTSFImp's Section 1 program, run in GTSFNu (hand trace):

    f = (ΛX. λx. x) ⟨ ∀X. (id_X → id_X) ⟩     g = λy. y : ℕ ⇒ ℕ

    (να:=ℕ⇒ℕ. f α ⟨α♯ → α♭⟩) · g
    —→[α:=ℕ⇒ℕ]  (f α) ⟨α♯→α♭⟩ · g                          ν-step
    —→          ((ΛX.λx.x) α) ⟨id_α→id_α⟩ ⟨α♯→α♭⟩ · g      β-∀•
    —→          (λx.x) ⟨id_α→id_α⟩ ⟨α♯→α♭⟩ · g             β-Λ•
    —↠          g ⟨α♯⟩ ⟨α♭⟩                                β-⇒, β, β-id
    —→          g                                          seal-unseal

returns exactly `g`, where GTSFImp returns `g ⟨c⟩ ⟨c⟩`.

**Route.**
1. Paper check (`notes/param-paper-check.md`), before any Agda: re-run
   GTSFImp's stop cases and its paper check of the cast cases on GTSFNu's
   rules; decide whether `R≈` and `IdWrap` can go; design the `∀`
   clause over a new name pair carrying an arbitrary relation; check
   `ν̅` (a pair carrying `𝒱⟦★⟧`), tags at names (partial bijection),
   the binder's compatibility case and the reveal lemma for
   `B⟪α↑R⟫`.  A counterexample stops the step for a decision.
2. Port `GTSFImp/proof/Param` (with `ParamWorld`, `ParamRelation`,
   `Parametricity`, `FreeTheorems`, `Resizing`; 9,847 lines in 37
   files) as a relation separate from the DGG's, keeping the
   one-direction relation, the stage-indexed worlds that store
   relations, and `Resizing` as a module parameter (`--safe`).
3. Free theorems restated for the binder; aim at `free-id` exactly.

**Done later:** one relation for both the DGG and parametricity
([one-relation.md](one-relation.md)).  The relation, the files and
`Resizing` described in this step are retired.


## Later: allocating a `ν̅` under `∀X` once

Fix A of the paper check: `V⟨∀X.ν̅γ.i̅⟩ —→ νγ:=★. V⟨∀X.(@γ ; i̅)⟩`,
with a new coercion `@γ` (type application at a name), so that no
re-run allocates and replay goes too.  A departure from c26 (one seal
shared across instantiations of `X`); consider it only after Step 2
builds, with replay's size measured.


## Later: thread well-typedness through the relation

Experiment, queued 2026-12-18; not started.  Type both sides in every
clause of `𝒱`, in `ℰ` and in the auxiliary definitions, instead of
only the right argument of the function clause and `𝒱ᵀ`.  GTSFImp
types only the right ("Typing the right",
`GTSFImp/notes/logrel-dgg.md`) and decided against threading typing
everywhere for proof cost.  Jeremy's position: every top-level theorem
may assume well-typed terms, and type preservation is proved, so the
cost is only threading the premises.

Measure what it deletes against what it adds:

* deletes, for example: `⊥` clauses for ill-typed shapes;
  `inst-value` and validity premises such as `CastHyp`'s `okR` and
  `igR` and `ValidR`; the `Typedᴿ` plumbing;
* adds: premises in the producers of `𝒱` (monotonicity, substitution,
  the cast lemma's cases).

Both on the relation's definition size (`metrics_nu.py`) and on the
proofs.


## Later: the remaining type-level departures

After Step 2, decide whether `∀⊑★`, the ground `∀★` and the `∀X.X`
rules go (bringing the grounds to c26's `α | ι | ★→★`, line 2454), with
their cost measured on the Step 2 development.


## Design alternatives to consider later

### `id_A` at every type (c26's design)

`notes/alt-id-at-every-type.md`, recorded 2026-12-21.  Example: run 2
of the Step 3 paper check, `k2 [ℕ⇒ℕ] [𝔹] g true`, returns
`g ⟨p⟩ ⟨p⟩` with `p = id_ℕ → id_ℕ`; if `id_A` exists at every `A`, the
generator emits `id_{ℕ⇒ℕ}` in place of `p`, `β-id` removes it, and the
run returns `g`.  Then `free-k` is exact and `IdWrap` goes.  The catch:
`V ⟨id_{★⇒★} !⟩` is stuck; the note recommends two new rules that
rewrite it to the canonical tag (fix (b1)), as a step of its own.


## Decisions

1. **Directory name**: `GTSFNu` (decided 2026-12-14).
2. **Step 1 split** into 1a (seals) and 1b (tags, projections, `;`)
   (decided 2026-12-15).  Step 1a is done (PR #264).  Step 1b is put
   off (decided 2026-12-15): 1a went through with the fused tags
   unchanged; revisit only if Step 2 runs into them.
3. **Instantiations that reach a `ν̅`** (Step 2): keep replay
   (decided 2026-12-15); fix A is recorded under "Later".
4. **Who chooses a new left name's tag** (Step 2, finding F2 in
   `notes/overview.md`, Section 10): the producer of each `∀` clause,
   after it has its hypothesis in hand (fix A+, decided 2026-12-16;
   `notes/step2-f2-options.md`).  Restricting the fix to the left-only
   clause fails on the pair clause (counterexample C1 there).
5. **A right `ν̅` that runs before the left instantiates** (Step 2,
   finding F3 in `notes/overview.md`, Section 10): option Q (decided
   2026-12-18; `notes/step2-q-check.md`).  Correspondences gain a right
   variable bound to an existing right name (`rvar`) and a left
   variable linked to it (`link`, rule `∀⊑ᴸ`, clause `allLink`), so
   that the fact between two binder levels is a `𝒱` fact; lemma L
   produces it, and one cast-lemma row (`rightInstRow`) covers every
   right `ν̅`.  Option P (down to the innermost bodies,
   `notes/step2-f3-check.md`) needed an inner induction whose
   invariant is not a `𝒱` fact.  Q keeps replay.  With Q the
   relation's definitions are 615 code lines and 172 definitions,
   against 601 and 166 on main (Q's estimate: about 600 and 168).


## Out of scope

c26's narrowing, term
narrowing, simulation and Catchup; `GTSF/`'s simulation proof of the
DGG (only its ν calculus and type safety are used); space efficiency.
