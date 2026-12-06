# A logical relation for graduality and parametricity: design note

Issue #249, PR #250.  A third logical relation for GTSFImp, next to the
graduality relation of `proof/LR/` (#238, `notes/logrel-dgg.md`) and
the parametricity relation of `ParamRelation.agda` (#247,
`notes/parametricity.md`), which both stay as they are.

**Current status: Section 7.**  (B) is paused; the composition of the
two existing relations is proved for closed programs
(`ParametricGraduality.agda`).  Sections 1–6 record the earlier stop
and the check of repair (B).  Section 17: the parametricity relation's
fundamental theorem over runtime stores (repair (R2)) is proved, and
the old source-shaped theorem is its corollary.  Section 18: values are
related in the given world (`fundamental𝒱`), so the composite takes
any typed value in the environment, not only λ, Λ and constants.
Section 19: the general right-alone cast lemma (rows `rowInstR`,
`rowGenPairR`) and upcast entries in the composite.  Section 20:
graduality over runtime stores; the composite's environments are
runtime values.  Section 21: the composite's middle copy is computed
from each entry's derivation, for every root but `∀⊑`.  Section 22: at
a `∀⊑` root the eta-expanded copy is refuted by a checked run.
Section 23: the composite over any correspondence, for left
environments over the paired variables.

**Earlier status: stopped at the paper check (Section 3).**  The relation as
specified (indexed by precision, the guarantee's blame direction, every
type variable read through an arbitrary `Prop`-valued Kripke relation
chosen at allocation, worlds of semantic relations stratified by stage
as in `ParamWorld.agda` and in New, Jamner and Ahmed) works in the
direction `≺`, which counts the left program's steps.  In the direction
`≻`, which counts the right program's steps and which the guarantee's
parts 3 and 4 need, the `∀⊑` clause fails: a left-only variable that a
left `gen` tags must be read at the stage it was tagged at, and a
stratified world cannot store a relation that is read at its own stage.
The counterexample is a pair of programs (Section 3); its core is
checked in `notes/MergedStageCounterexample.agda`.  Section 4 gives
three candidate repairs, each on that example.  No relation Agda was
written; the decision is Jeremy's.

## 1. The relation, by example

Notation as in `notes/logrel-dgg.md`: `d ∈ {≺, ≻}` is the direction,
`n` the stage, `w` the world, `δ` the interpretation of the precision
derivation's type variables.  `p : A ⊑ B` is a two-context derivation
(`proof/LR/Precision.agda`), so a left variable is paired (`X ⊑ Y`),
left-only (`X ⊑ ★`, bound by `∀⊑`) or dead (bound by `∀⊑★`).

**Example 1 (mixed types, from the issue).**

```text
M  = (λx:ℕ. x) 3            ↠  3
M′ = (λx:★. x) (3 ⟨ℕ !⟩)    ↠  3 ⟨ℕ !⟩
```

At `ι⊑★` the left is a constant and the right the same constant
injected: `(3, 3 ⟨ℕ !⟩)` is related at `ℕ ⊑ ★` in both directions (in
`≻` under the guard, Section 2).  The parametricity relation has no
such clause; the graduality relation has it (`baseInj`).

**Example 2 (blame, from the issue).**

```text
M  = (λx:ℕ. x) ((λy:★. y) true)   ↠  blame
M′ = (λx:★. x) ((λy:★. y) true)   ↠  true ⟨𝔹 !⟩
```

`ℰ≺` relates them: the left blames within the stage, and then nothing
is asked of the right.  `ℰ≻` relates them: a left blame in any number
of steps is allowed.

**Example 3 (parametricity is the reflexive case).**  `f = Λ (ƛ x. x)`
against itself at `∀X. X ⇒ X ⊑ ∀X. X ⇒ X` (`∀⊑∀`, `X ⊑ X`).  The `∀⊑∀`
clause hands the proof two types and an arbitrary relation; take `ℕ`,
`𝔹` and `R = {(1, true)}`:

```text
   (f ⦂∀ (X⇒X) [ℕ]) · 1
—→ ((ƛ x. x) ↑ (seal α ℕ ↦↑ unseal α ℕ)) · 1      β-Λ, α := ℕ
—→ ((ƛ x. x) · (1 ↓ seal α ℕ)) ↑ unseal α ℕ        β-reveal-⇒
—→ (1 ↓ seal α ℕ) ↑ unseal α ℕ                     β
—→ 1                                               conceal-reveal
```

and on the right `true` the same way, with `α′ := 𝔹`.  The world pairs
`(α, α′)` with `R`; values at `X` are sealed by the pair, so the
function body cannot inspect them, and the results `(1, true)` are in
`R`.  Up to blame this is the free theorem of `Parametricity.agda`: if
the left blames, `ℰ≺` asks nothing of the right, where #247 asks the
right to blame too.  Example of the difference: the relation as
designed does not rule out a pair in which `f [ℕ] 1` blames and
`f [𝔹] true` returns, although no such `f` exists.

**Example 4 (the `∀⊑` rule).**  `f = Λ (ƛ x. x) : ∀X. X ⇒ X` against
`g = ƛ y. y : ★ ⇒ ★` at `∀X. X ⇒ X ⊑ ★ ⇒ ★` (`∀⊑`, X left-only).
The clause instantiates the left alone, at any `T` and any relation ℓ
between values of `T` and values of `★`:

```text
left   (f ⦂∀ (X⇒X) [ℕ]) · 1    ↠  1
right  g · (1 ⟨ℕ !⟩)             ↠  1 ⟨ℕ !⟩
```

With `T = ℕ` and `ℓ = {(1, 1 ⟨ℕ !⟩)}` both results are related by ℓ.
The left's allocation `α := ℕ` has no partner: α is left-only.

## 2. The clauses as designed

The graduality relation's clauses (`proof/LR/Relation.agda`, notes
Sections 6.5 and 7) with every descriptor replaced by a semantic
relation, in the style of `ParamRelation.agda`:

| precision | related values at stage n |
|---|---|
| `ι⊑ι` | `$ κ`, `$ κ` |
| `★⊑★` | both injections; equal base grounds and constants; `★⇒★` or `∀★` with payloads at stage n − 1; a left name α: the relation the world stores for α, at stage n − 1 in `⌊ w ⌋`, on the payload and on the right value (untagged if α has a right partner α′, as is) |
| `X⊑Y`, `X⊑★` | X's leaf, the relation δ gives it, up to identity wrappers (`ParamRelation.Close`, decision A′ of #247) |
| `⇒⊑⇒` | in every future world, related arguments (the right one typed) give applications in `ℰ` |
| `⇒⊑★`, `ι⊑★`, `∀★⊑★`, `∀⊑★` | the right is injected at the ground, payload by the corresponding clause; in `≻` one stage down (the guard of logrel-dgg Section 6.6) |
| `∀⊑∀` | in every future world, at all `T`, `T′` (`T′` in the right store) and every Kripke relation R: the two instantiations in `ℰ`, X's leaf R |
| `∀⊑` | in every future world, at all `T` and every Kripke relation ℓ: the left instantiation against the right value itself in `ℰ`, X's leaf ℓ; into `★`, the right is injected at the ground the body predicts (`injOf`) |
| `bot-elim`, `bot⊑★` | empty |

Worlds are `ParamWorld`'s stratified worlds with the graduality
relation's right scope (replay, `proof/LR/World.agda`, Design (W)) and
right store typing: a world of stage `n` stores, for each left name, its
right partner (if any) and a relation at the stages below `n`
(`Rel n`); `⌊ w ⌋` drops the top component.  `ℰ≺` and `ℰ≻` are
`proof/LR/Relation.agda`'s `ℰᵍ`, `Prop`-valued, with `Resizing` at the
three places of `ParamRelation` (the function and `∀` clauses and the
arrival world).

In `≺` this goes through on paper: every left-only operation is counted
(a left untag `tag-untag` is a step), so a name's stored relation can be
read one stage down, as in `ParamRelation.Sealed`.  In `≻` the paired
clauses go through the same way (the right untags and unseals too, and
its steps are counted).  The left-only clause in `≻` is the stop.

## 3. The stop: a left-only variable in `≻`

**The programs.**  `idDyn = λy:★. y`.

```text
arg   = (λh:∀Y. Y ⇒ ★. h [★ ⇒ ★] idDyn) idDyn                 : ★
left  = (λf:∀X. X ⇒ X. (f [★]) arg) idDyn                     : ★
right = (λf:★ ⇒ ★.     f arg)       idDyn                     : ★
```

`left ⊑ right` by `∀⊑` at `∀X. X ⇒ X ⊑ ★ ⇒ ★`, then `•⊑` at `X := ★`
(`f [★] ⊑ f`), then `·⊑·` with `arg ⊑ arg`.  Compiled, the left `f` is
`g = (ƛ y. y) ⟨ gen (X! ↦ ？X) ⟩`, and `arg`'s `h` is
`(ƛ y. y) ⟨ gen (Y! ↦ id ★) ⟩`.

**The left run** (`left-allocs`: two allocations, α then β):

```text
   (g ⦂∀ (X⇒X) [★]) · arg
—→ ((ƛ y. y) ⟨α! ↦ ？α⟩ ↑ (seal α ★ ↦↑ unseal α ★)) · arg      β-gen, α := ★
—→* … · u        arg allocates β := ★ ⇒ ★ (h's instantiation) and returns
                 u = (idDyn ↓ seal β (★⇒★)) ⟨β !⟩
—→ ((ƛ y. y) ⟨α! ↦ ？α⟩ · (u ↓ seal α ★)) ↑ unseal α ★         β-reveal-⇒
—→ (((ƛ y. y) · ((u ↓ seal α ★) ⟨α!⟩)) ⟨？α⟩) ↑ unseal α ★    β-⇒
—→ ((u ↓ seal α ★) ⟨α!⟩ ⟨？α⟩) ↑ unseal α ★                    β
—→ (u ↓ seal α ★) ↑ unseal α ★                                 tag-untag
—→ u                                                           conceal-reveal
```

**The right run** (`right-allocs`: one allocation, β′):

```text
(ƛ y. y) · arg′  —→*  (ƛ y. y) · u′  —→  u′        u′ = (idDyn ↓ seal β′ (★⇒★)) ⟨β′ !⟩
```

The two `h [★ ⇒ ★]` are related by `•⊑•`, so `(β, β′)` is a name pair
whose stored relation is `𝒱≻⟦★⇒★ ⊑ ★⇒★⟧`, which depends on the stage.

**The relation along the run, in `≻`** (the stage counts right steps;
the left's steps are free).  Inside the `∀⊑` clause for `g`:

| | left | right | related at | stage |
|---|---|---|---|---|
| 1 | `u` | `u′` | X's leaf ℓ | n |
| 2 | `(u ↓ seal α ★) ⟨α!⟩` | `u′` | `★⊑★`: α's stored relation `t_α` | n |
| 3 | the same, returned by `ƛ y. y` | `u′`, returned by `ƛ y. y` | `★⊑★` | n − 1 |
| 4 | `u` | `u′` | X's leaf ℓ | n − 1 |

* Rows 1→2 (seal, tag) and 3→4 (untag, unseal) are left steps only, so
  they keep the stage.  Row 2 reads α's stored relation at stage
  n − 1 in `⌊ w ⌋`, because that is all a world of stage n can store
  (`Rel n`).  So the clause's proof for `g` (the cast lemma's case 5)
  needs `ℓ(n)(w) ⊆ t_α⁽ⁿ⁻¹⁾(⌊w⌋)` and `t_α⁽ⁿ⁻²⁾(⌊w₁⌋) ⊆ ℓ(n−1)(w₁)`, for
  every argument and every future world (the function clause quantifies
  over both, and the hypothesis about `ƛ y. y` may return any related
  pair).  Hence ℓ at stage k + 1 is determined by `⌊ w ⌋`: ℓ must be a
  *later* relation.
* `•⊑` (`f [★] ⊑ f`) instantiates the clause and must read the result
  at `★ ⇒ ★ ⊑ ★ ⇒ ★`.  X occurs on both sides of the arrow, so ℓ must be
  exactly `𝒱≻⟦★⊑★⟧`.
* `𝒱≻⟦★⊑★⟧(n)(w)(u, u′)` is the pair `(β, β′)`'s relation, stage n − 1
  component, on `(idDyn, idDyn)` at `⌊ w ⌋`.  That component is in `w`
  and not in `⌊ w ⌋`; `t_α` was stored when α was allocated, before β
  existed, so it cannot hold it either.  Two futures of the clause's
  world that differ only in that component have the same truncation and
  disagree on row 1.  So no later ℓ is `𝒱≻⟦★⊑★⟧`, and no ℓ at all
  serves both case 5 and `•⊑`.

**Checked** (`notes/MergedStageCounterexample.agda`, with `ParamWorld`
and `ParamRelation` as they are): two worlds of stage 1 with one name
pair each, relations `⊤` and `⊥` at the top, have the same truncation
(`same-truncation`, `refl`), and the payload clause of `★`
(`ParamRelation.Sealed`) holds in the first and fails in the second
(`sealedT`, `notSealedF`), so no relation of the truncated world is that
clause (`not-later`).  The same file compiles and runs `left` and
`right`: both return a value (`left-returns`, `right-returns`), the
left after two allocations, the right after one (`left-allocs`,
`right-allocs`).

**Why `proof/LR/` does not have the problem.**  Its tags are
descriptors, syntax that is interpreted at whatever stage it is read
at.  α's tag there is the entry `seals α [] [] (desc ★⊑★ [] [])`, and
the `★` clause reads it at stage n in the current world by peeling the
left term (`entry`, `G`; well founded on the left term's size).  The
semantic paper design of `notes/logrel-dgg.md` (Sections 6.4 and 6.6)
made the left-only leaf in `≻` "▷ (tag)" and claimed `𝒱≻⟦q⟧` is guarded
for every `q : T ⊑ ★`; with stratified worlds that claim fails at
`★⊑★`, as above.  The switch to descriptors (Section 6.11) hid it.

**What is not affected.**  `≺`: row 3→4's `tag-untag` is a counted
step there, so `t_α := ℓ` read one stage down works, and `•⊑`
instantiates ℓ unguarded.  Paired variables in either direction: the
right untags and unseals as well, and its counted step pays for the
stage.  Left-only variables behind a right wrapper in `≻` (the cast
lemma's case 7, `(W′ ↓ seal α′) ⟨α′!⟩` on the right): the right's
untag pays, as in `proof/LR/`'s `laterΩ` (D-1).  `Λ`-bound left-only
variables: never tagged.  So the stop is exactly: a left-only variable,
created by a left `gen` (or reached by one), with no right wrapper, in
`≻`.

## 4. Candidate repairs, on the example

**(A) Split by direction.**  `≺` is the new relation, semantic at every
variable; `≻` is `proof/LR/`'s relation, unchanged.  The fundamental
theorem is the pair of the two fundamental lemmas.

* On the example, in `≻`: α's tag is the descriptor entry above and X's
  leaf is `leafG (desc ★⊑★)`, both read at stage n in `w`, so row 2 sees
  `(β, β′)`'s stage n − 1 relation and rows 1–4 hold (this is
  `proof/LR/CaseLGen.agda` and `CompatTyApp`, already proved).  In `≺`
  every left step is counted; with `t_α := ℓ = 𝒱≺⟦★⊑★⟧`, row 2 at stage
  m reads `ℓ(m−1)(⌊w⌋)`, which row 1 gives by downward closure, and the
  untag of row 3→4 is itself a counted step, so row 4 is needed exactly
  at the stage and world that row 3's read gives.
* Corollaries: parametricity is `≺` at `A ⊑ A` (the form of
  `Parametricity.parametricity`, blame weakened); the guarantee's parts
  1 and 2 from `≺`, parts 3 and 4 from `proof.LR.Guarantee` as now.
* Cost: the semantic proofs for `≺` only.  Loss: `≻` is not parametric,
  so "one relation" holds for `≺` only.

**(B) Hybrid `≻`.**  In `≻`, left-only names' tags, and left-only
leaves with no right wrapper, stay descriptors (read at the same stage
by peeling); paired variables and left-only leaves behind a right
wrapper are semantic.  A descriptor entry gets one more kind: "sealed by
a world name pair, payload by the pair's stored relation", read one
stage down (the right unseals too).  `≺` as in (A).

* On the example: α's tag is the descriptor `desc ★⊑★`, read at stage n
  in `w`; the payload `u` is tagged by the semantic pair `(β, β′)`,
  whose relation the descriptor's `★` reads at stage n − 1 from `w`.
  Rows 1–4 hold.
* Cost: `proof/LR/`'s `≻` proofs adapted to semantic pairs.  Loss: in
  `≻`, the `∀⊑` clause quantifies over descriptors, so left-only
  variables are not read through arbitrary relations there.

**(C) Two-level stages in `≻`.**  Stages `(n, s)`, ordered
lexicographically; worlds stratified by them.  `n` counts right steps;
`s` pays for uncounted left-only tag reads; the relation at stage `n` is
"at `(n, s)` for every `s`".  At `(n, s)` the `★` clause reads a paired
name at `(n − 1, ·)` and a left-only name at `(n, s − 2)`; a left-only
leaf is `ℓ(n, s)(w) = L(n, s − 1)(⌊ w ⌋₍ₙ,ₛ₋₁₎)`.

* On the example: `⌊ w ⌋₍ₙ,ₛ₋₁₎` keeps every relation of main stage
  n − 1, including `(β, β′)`'s, so `𝒱≻⟦★⊑★⟧(n, s)` is a function of it
  and `•⊑` takes L to be that function.  Row 1→2 goes from `(n, s)` to a
  read at `(n, s − 2)` (downward closure); row 3→4 costs one sub-stage,
  which "for every s" absorbs; row 2→3 is the right's step, from main
  stage n to n − 1.
* Cost: a new world stratification (recursion on `ω²`), and its own
  paper check of every case.  Gain: arbitrary relations at every
  variable in both directions, as specified.

Not a repair: counting the left's untags in `≻`.  Part 3 of the
guarantee needs `ℰ≻` to constrain the left whenever the right returns;
a left that runs out of counted untags would satisfy `ℰ≻` without
returning.

## 5. Theorem statements, for when the design is decided

For any of (A)–(C), with `Resizing` as a module parameter:

```text
fundamental : Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p      (proof/LR/CastPrecision)
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p                 (both directions)

dynamic-gradual-guarantee : the statement of GradualGuarantee.agda

parametricity : (M⊢ : 0 ∣ [] ⊢ M ⦂ A) → ∀ n
  → ℰ ≺ n (refl⊑ A) w₀ ∅ (compileᴱ M⊢) (compileᴱ M⊢)
```

`refl⊑ A : pairs Δ ⊢ A ⊑ A` is new (every variable paired); `M ⊑ M`
for a typed source program needs source precision to be reflexive
(`GradualTermImprecision` has no such lemma yet), then
`elaboration-preserves-precision`.  The audit surface: the statement
needs `proof/LR/Precision.agda` (two-context precision) and
`proof/LR/CastPrecision.agda` at the top level, or a top-level
statement over source precision only, as `GradualGuarantee.agda` does.

## 6. Is a left-only variable's relation forced? (check for repair B)

Jeremy's decision (PR #250): one relation, with `∀⊑`; (A) is out.
Claim to check before (B): a left-only variable never needs a chosen
relation; at `f [T]` against the right's `★` its relation is forced to
be the relation at `T ⊑ ★`.

**Result: true without a right wrapper, false behind one.**  The
literal claim fails at the cast lemma's case 7.  There the leaf is the
relation of a variable present on both sides, behind the right's tag
and seal, so it is still not a relation chosen for the left-only
variable itself.

**Case 7, the exception.**  Left
`(ƛ y. y) ⟨gen (X! ↦ ？X)⟩ ⟨∀ᶜ (id X ↦ id X)⟩`, right
`(ƛ y. y) ⟨gen (X! ↦ ？X)⟩`, from `∀X. X⇒X ⊑ ★⇒★` (`∀⊑`, X left-only)
to `∀X. X⇒X ⊑ ∀X. X⇒X` (`∀⊑∀`).  The goal's pair clause hands the
proof `ℕ`, `𝔹` and an arbitrary R, say `{(1, true)}`.  Applied to `1`
and `true`:

```text
left   β-∀, then the inner β-gen, α := ℕ:  1 ↓ seal α ℕ, tagged α!, …
right  β-gen, α′ := 𝔹:  ƛ y. y receives (true ↓ seal α′ 𝔹) ⟨α′!⟩
```

The hypothesis is the source's `∀⊑` clause at `T = ℕ`.  Its leaf for X
must relate `1` to `(true ↓ seal α′ 𝔹) ⟨α′!⟩`: right tagged and sealed
by α′, payload related by R.  `𝒱⟦ℕ ⊑ ★⟧` relates `1` only to
`1 ⟨ℕ!⟩`, so the leaf is not the relation at `T ⊑ ★`.  (`proof/LR/`
uses `sdesc [] [rtag α′ , rseal α′] c` here, c the goal's descriptor;
its deleted `Case7Probe` checked this leaf.)  R belongs to a variable
present on both sides, and the right wrapper pays the one stage that
reading a stored relation costs in `≻` (`laterΩ`, D-1), so the stop of
Section 3 does not arise: α's tag is a descriptor with the two right
wrappers around "the relation the world stores for α′", read one stage
down.  This needs the world to store relations for names a right `gen`
allocates (in `proof/LR/` right names have no entries).  The `∀ᶜ` /
`inst` row from `∀⊑` to `∀⊑∀` (`∀instOnly`, `notes/outer-replay.md`)
has the same shape: a right `gen` inside the right cast, its name around
the goal's pair relation.

**Every place a left-only clause is used** (`proof/LR/`'s cases, which
the merged relation repeats):

| use | leaf | forced? |
|---|---|---|
| `•⊑` (fundamental lemma), `f [T] ⊑ f` | `𝒱⟦q : T ⊑ ★⟧` | yes |
| case 4, left `inst` | `𝒱⟦★⊑★⟧` (X := ★) | yes |
| case 6, `∀ᶜ` / `inst`, `∀⊑∀` to `∀⊑` | the goal's leaf (the pair clause gets "sealed by α′, then it") | passed through |
| `∀ᶜ` against `∀ᶜ`, `↦`, `gen`, `inst`, `∀⊑` to `∀⊑`; `Λ⊑`'s replays | the goal's leaf | passed through |
| case 7, `∀instOnly` (`∀⊑` to `∀⊑∀`) | a right `gen` name's wrappers around the goal's pair relation | no; behind a right wrapper |
| producers: `Λ⊑`, case 5 (left `gen`) | proved for every leaf offered | — |

So every chain of left-only leaves ends at `•⊑` or case 4 (forced) or
at case 7 (a pair relation behind a right wrapper).

**Reflexive derivations have no left-only variable.**  `⊑-unique`
(`proof/LR/PrecisionUnique.agda`; `ImprecisionProperties.⊑-unique` for
single-context precision) refutes `∀⊑∀` against `∀⊑` at the same types,
so the only derivation of `A ⊑ A` is the all-`∀⊑∀` one.  In `M ⊑ M`
after `compileᴱ` every type pair is `C ⊑ C`, hence reflexive, and the
cast lemma's recursion stays at reflexive casts (`gen`/`gen` and
`inst`/`inst` pair their names).  So the parametricity corollary never
reads a left-only clause; it uses pair clauses with arbitrary R only.

**Both directions.**  Which leaves the proofs pass is the same in `≺`
and `≻`, so the table holds in both.  In `≺` it does not matter: the
semantic left-only clause works there (Section 3, "What is not
affected"), so `≺` keeps arbitrary relations at every variable.

**(B), stated so that it covers case 7.**  In `≻` a left-only leaf is
either a descriptor read at the same stage (`leafG`), or right wrappers
of a right name around the relation the world stores for that name,
read one stage down.  Variables on both sides, and every variable in
`≺`, take arbitrary Kripke relations.  Descriptor entries gain one
kind: a world name (left, right or pair) whose payload is read by the
world's stored relation, one stage down.

**(B) loses nothing against (C).**  The public theorems have the same
statements: the guarantee of `GradualGuarantee.agda`, the reflexive
parametricity, and the fundamental theorem read at closed programs.
The two relations differ only in the `≻` `∀⊑` clause, which (C) proves
for every relation and (B) for the leaves of the table.  Nothing outside
the relation reads that clause, and every consumer inside the proofs
instantiates it at one of those leaves.  So (C)'s stronger clause gives
no theorem that (B)'s does not.

## 7. Composition of the existing relations

Jeremy's decision: pause (B); test whether composing the two relations
on main gives the same results.  It does, for closed programs; proved in
`ParametricGraduality.agda` (proofs `proof/Compose/`).

**The example** (`cross-k`, programs in `CrossPrograms.agda`).  For
every `F ⊑ F′` at `∀X. ∀Y. X ⇒ Y ⇒ X`:

```text
left    F  [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3
middle  F′ [ℕ ⇒ ℕ] [★] (λx:ℕ. x) 3       left ⊑ middle (Y: ℕ ⊑ ★)
right   F′ [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3       middle ~ right: X ↦ R
R = {(λx:ℕ. x, λx:𝔹. x)} (compiled, with their argument casts); at Y
anything
```

If the left returns, then the right returns `λx:𝔹. x` (as compiled) up
to identity wrappers.  The left and the right differ in `F`'s precision,
in X's type argument, and in the precision of Y's.  The chain:

1. the left returns, so the middle returns (`dynamic-gradual-guarantee`,
   part 1);
2. the middle and the right are related by the parametricity relation
   (`free-k-rel`, at R), so the right returns a value related by R to
   the middle's, up to identity wrappers.

`ParametricGradualityExamples.agda` runs it with
`K = ΛX. ΛY. λx:X. λy:Y. x` on both sides (`K ⊑ K` by `Λ⊑Λᴳ`).

The example asked for, `f = ΛX. λx:X. λy:X. x ⊑ f′ = ΛX. λx:X. λy:★. x`,
is not a precision pair: `∀⊑∀` binds X with `X ⊑ X` (`extᵐ`), and
`X ⊑ ★` needs a left-only X (`X⊑★` checks `μ X ≡ X⊑★`).  Making a
paired variable `★` in one place is exactly what precision forbids (it
would break parametricity).  So `cross-k` varies Y's precision through
its type argument (`ℕ ⊑ ★` by `[]⊑[]ᴳ`) instead.

**The composite.**  `M` (left) and `N` (right) are related when there is
a middle `M′` with `M ⊑ M′` (source precision, compiled) and `M′`
related to `N` by `ParamRelation.ℰ` at every stage, at some type C under
some closed interpretation ρ.  The middle is the less precise program;
it is well typed, so parametricity applies to it.

* *Left returns* (`parametric-graduality-forward`): the guarantee's
  part 1 gives the middle's run to `V′`; adequacy of `ℰ` at every stage
  (`proof/Compose/Adequacy.agda`, `adequateK`) gives, for every k, a run
  of N to `N′` with `𝒱 (k + 1)` relating `V′` and `N′` under ρ weakened
  to the final stores.  Any type, higher order included: the relation
  is `𝒱` itself, so `free-k-rel`'s reading-back applies at a variable.
* *Right returns* (`parametric-graduality-backward`): with N on the
  left of the parametricity relation (the fundamental theorem gives
  both orders: choose the converse relation), adequacy gives the
  middle's run; the guarantee's part 3, at that run, gives a left value
  or a left blame.  No determinism argument is needed beyond the one
  inside `adequacy`: the middle's run is the one adequacy produced.
* *Divergence*: by contraposition of the two value parts.  If the right
  returns, the left returns or blames; if the left returns, the right
  returns.  A middle that blames is not covered by the public guarantee
  (its part 3 is about a returning right side), so "left diverges, so
  right diverges or blames" is not stated.
* *Stages*: both relations hold at every stage, and the composite never
  compares their stages: the guarantee is used only through its
  observational statement, the parametricity relation through
  `adequateK` at each k separately.

**Alignment, where it could fail, and why it does not here.**

* *Worlds and allocation.*  The two relations have different worlds
  (descriptor tags and replay scopes in `proof/LR/`, stratified name
  pairs in `ParamWorld`).  The composite never builds a world for both:
  the middle is a closed program, its run is shared, and each relation
  is read at its own empty world.
* *The middle's type environment.*  Open terms would need the middle's
  type variables read as `Φ`'s right variables (store variables `ηR`
  with entries in `proof/LR/`'s world) and as `Param`'s name pairs
  (paired in `ParamWorld`).  Both read them as store variables of the
  same store, so a shared closing exists; but the open statement is the
  conjunction of the two fundamental theorems at a shared middle
  closing, and stating it puts `proof/LR/`'s semantic judgment (`FundI`,
  `𝒢`, worlds with `Prefix`) on the audit surface.  The public theorems
  are for closed programs, as `GradualGuarantee.agda` is.
* *Free type variables, `lifts Δ`.*  Closed programs have none; type
  generality comes from `∀` types and from ρ (any closed interpretation,
  arbitrary Kripke relations at its variables).
* *`∀⊑` (left-only variables).*  They occur only in `M ⊑ M′`, where the
  guarantee handles them; the parametricity relation sees only the
  middle, which has no left-only variables.  So the composite needs no
  relation for them at all, and the stop of Section 3 does not arise.

**Gaps.**  None for the closed-program theorems: the guarantee (as
stated) and parametricity at `A ⊑ A` hold separately, and the composite
adds cross-precision free theorems such as `cross-k`.  What the
composite is not: a single relation closed under program contexts with
the right's relations chosen directly against the left's types.  A
relation chosen for the right must relate the middle's values (at the
middle's types), so an argument where the middle has `★` must be related
to the right's at `★` by the parametricity relation.  In `cross-k` the
second arguments are `3` on both sides, and the theorem places no
condition on them beyond that.

## 8. The composite for open terms

Jeremy: the open-term limitation of Section 7 was premature; settle
what is possible, decide the audit surface later.  Proved in
`proof/Compose/Open.agda` (no top-level wrapper; checked through
`proof/Compose/ParametricGraduality.agda`'s import).

**Example.**  One paired type variable X, two term variables:

```text
left    X; x:X, n:ℕ ⊢ (λz:ℕ. x) n : X
middle  X; x:X, n:★ ⊢ (λz:★. x) n : X        left ⊑ middle (n: ℕ ⊑ ★)
```

A shared middle closing: the middle store is `[α′]` and X is `α′`.

```text
graduality world    left store [α], α tagged by α′ with X's entry
  σL = {x ↦ U ↓ seal α,  n ↦ 3}      σM = {x ↦ U′ ↓ seal α′, n ↦ 3 ⟨ℕ!⟩}
parametricity world left store [α′] (the middle's), right store [β],
  (α′, β) paired with a relation R, (U′, U″) ∈ R
  σN = {x ↦ U″ ↓ seal β, n ↦ 3 ⟨ℕ!⟩}
```

`open-forward`: the left closing returns `U ↓ seal α`, so the middle
returns `U′ ↓ seal α′`, and the right closing of the *middle term*
returns `U″ ↓ seal β`, related to the middle's at every stage.

**Statements** (`proof/Compose/Open.agda`):

* `both` (line 75): a cast-precision derivation
  `Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p` gives `Φ ∣ γ ⊨ M ⊑ M′` and
  `Sem (rightCtx γ) M′ B`.  No separate typing of the middle is needed:
  the graduality judgment carries it (`typedR`), in exactly the context
  that `proof/Param/`'s fundamental theorem takes (`liftsᵗ Δ′`).
* `open-forward` (line 139).  Given the derivation; a graduality
  instance, world w, `ηL`, `ηM : Δ′ ↪ᵗ storeR w`, δ with `FundI Φ w ηL
  ηM δ`, closings `σL`, `σM`, `𝒢 ≺ n γ w δ σL σM` for every n; a
  parametricity world `wP k` for every k with left store `storeR w`, an
  embedding `ηN`, `Paired (wP k) ηM ηN` and
  `𝒢 k (wP k) (ρᴺ ηM ηN) (rightCtx γ) σM σN`: if `close ηL σL M`
  returns, then `close ηM σM M′` returns `V′` and, for every k,
  `close ηN σN M′` returns a value related to `V′` at stage k + 1 under
  `ρᴺ ηM ηN` weakened to the final stores (`ArrivesG`).
* `open-backward` (line 156).  The same graduality instance with
  `𝒢 ≻`, and a parametricity instance with the middle on the *right*
  (`Paired (wQ k) ηN ηM`, `𝒢 k (wQ k) (ρᴺ ηN ηM) … σN σM`): if
  `close ηN σN M′` returns, then for every k the middle returns a value
  related to it, and `close ηL σL M` returns or blames.
* `midRun` (line 90), `leftRes` (line 104): the observations of
  `proof/LR/`'s `ℰ` in any world (`proof.LR.Guarantee` reads them only
  in the initial world); `adequateG` (`proof/Compose/Adequacy.agda`):
  adequacy of `ParamRelation.ℰ` in any world and interpretation.

**Can a middle closing always be shared?**  The two conditions are on
different worlds and meet only in the middle store, its embedding and
its values:

* graduality: `ηM` is the middle's store variables in the world's
  *right* store; `FundI` constrains the *left* store's tags (`tagP`:
  the left name of X is tagged by X's middle name) and the entries; the
  middle's values are typed in the world's right store typing `ΣR`
  (`𝒱ᵀ`);
* parametricity: `ηM` is the middle's store variables in the world's
  *left* store; `Paired` pairs each with a right name.

Nothing in one condition mentions the other's world, and both read the
middle's type variables as store variables of the same store, so they
line up whenever the store, embedding and values agree; allocation
order and `liftsᵗ` play no role (both judgments rename the term's
variables into the store and substitute values, by the same `close`).
What is not proved is that every graduality instance *extends* to a
composite one: that needs middle values related to some right values by
the parametricity relation, which holds when they are themselves
closings of well-typed terms (by `proof/Param/`'s fundamental theorem),
but not for arbitrary values related by `𝒱ᵀ`.  So the shared closing is
a hypothesis, as above; for closed programs (Section 7) it always holds.
No obstruction was found.

**Divergence.**  By contraposition: if the closing `(ηN, σN)` of `M′`
diverges, then the left closing of `M` does not return
(`open-forward`); if the left closing of `M` diverges, then the closing
`(ηN, σN)` of `M′` does not return (`open-backward`: it would make the
left return or blame).

**Contexts.**  There is no separate congruence lemma: term precision is
closed under contexts by its rules, so for `C ⊑ C′` (a derivation for
the plugged terms `C[M] ⊑ C′[M′]`) the theorem applies to that
derivation directly, and the right side is a closing of the plugged
middle `C′[M′]`.  The right side is always a closing of the middle
*term*: the parametricity judgment `Sem` relates two closings of one
term, so a right term N different from the middle enters only through
its free variables (as `σN`), or through a `∀` clause as in `cross-k`.

## 9. Discharging the shared closing

Proved in `proof/Compose/Diag.agda` (checked through
`proof/Compose/ParametricGraduality.agda`'s import).

**Example.**  Section 8's pair, with `x` bound to a λ:

```text
left    X; x:X⇒X ⊢ (λz:ℕ. x) 3 : X ⇒ X
middle  X; x:X⇒X ⊢ (λz:★. x) 3⟨ℕ!⟩ : X ⇒ X
σM = {x ↦ λy. y}   (the closing, by X's middle name α′, of λy:X. y)
```

The diagonal world pairs `α′` with itself under any relation `r`;
`λy. y` is related to itself at `α′ ⇒ α′` there (`refl𝒱`, from
`proof/Param/`'s `𝒱-ƛ`).  So if the left closing returns, the middle
returns `V′`, and `V′` is related to itself at `X ⇒ X` with `X` read
through `r`, for every choice of `r`: no parametricity hypothesis is
left.

**Statements** (`proof/Compose/Diag.agda`):

* `diagW` (line 95), `diag-paired` (line 98): for any store Θ and any
  relations `r ℓ`, the world pairing every name of Θ with itself; every
  embedding `η` is `Paired` with itself there.  So `Paired` can always
  be met.
* `forward₀` (line 118), `backward₀` (line 130): for a derivation with
  no term variables (`γ = []`), every graduality instance composes with
  the diagonal parametricity instance at any relations `r`; no
  hypothesis beyond the graduality instance (both `𝒢`s are vacuous).
* `Syn` (line 147), `refl𝒱` (line 154): a λ, a Λ or a constant, typed
  in a source-shaped context with no term variables and closed by two
  name embeddings, is related to itself in every world that pairs them.
* `SynEnv` (line 171), `refl𝒢` (line 176): an environment whose values
  are such closings (by the middle's own `ηM`) is related to itself.
* `forward₁` (line 200), `backward₁` (line 214): for any derivation,
  any graduality instance whose middle environment is a `SynEnv`
  composes with the diagonal instance at any relations `r`; the only
  hypothesis left is graduality's own `𝒢` (left and middle
  environments related).

**The boundary of the class, and why.**  `refl𝒱` needs the value
relation at the *same* world.  `proof/Param/`'s fundamental theorem
gives the expression relation; for a value its value case supplies `𝒱`
only at some future world, which does not give `𝒱` at the world itself.
`𝒱-ƛ`, `𝒱-Λ` and `𝒱-const` do give it, hence the class.  Outside it:

* inert-cast values (`V ⟨ c ↦ d ⟩`, `V ⟨ G ! ⟩`, `gen`): related to
  themselves by `compat-⟨⟩` as expressions only;
* values in a runtime store (names bound to types, e.g. after `β-Λ`)
  with seal or unseal conversions: `proof/Param/`'s fundamental theorem
  covers source-shaped stores (`liftsᵗ`, seal-free conversions) only.
  Example: `ƛ z. z ↑ unseal α ℕ : α ⇒ ℕ` in the store `α := ℕ`.

Neither is a counterexample: no value related by graduality's `𝒱ᵀ` was
found whose middle cannot be related by parametricity to anything.
`ƛ z. z ↑ unseal α ℕ` is related to itself when `α` is paired with
itself under "sealed, payloads related at ℕ" (the relation `PairRel`
records); proving it in general needs a fundamental theorem of the
parametricity relation for runtime stores, which the development does
not have.  The right closing need not be the middle itself:
`open-forward`/`open-backward` take any `(ηN, σN)` related to the
middle, which is parametricity's own premise (related environments).

## 10. Does the composite miss free theorems that (B) would give?

**No gap found.**  Example of the reduction:

```text
left   (λf:∀X. X⇒ℕ⇒X. (λu:ℕ. f [ℕ] 3 4) (f [ℕ] 1 2)) F
right  (λf:∀X. X⇒★⇒X. (λu:𝔹. f [ℕ] 3 4⟨ℕ!⟩) (f [𝔹] true 2⟨ℕ!⟩)) F′
```

The right instantiates `f` at a different type at one of two sites.
Statement wanted: if the left returns, the right returns the same as
the left's second site.  The right is not a closing of a middle term
for the left: the two programs are not related by precision (`ℕ ⋢ 𝔹` at
`u`'s binder and at the type argument).  The same holds for (B): its
fundamental theorem is indexed by a precision pair `M ⊑ N` and relates
closings of exactly those two terms, so (B) does not relate them
either.  Both reach the statement the same way, by abstracting the
difference into a variable:

```text
G  = ΛZ. λa:Z. (λf. (λu:Z. f [ℕ] 3 4) (f [Z] a 2)) F
G′ = ΛZ. λa:Z. (λf. (λu:Z. f [ℕ] 3 4⟨ℕ!⟩) (f [Z] a 2⟨ℕ!⟩)) F′
left′ = G [ℕ] 1  ⊑  middle = G′ [ℕ] 1,   right = G′ [𝔹] true
```

(`cross-k`'s route: the `∀` clause at `(ℕ, 𝔹, {(1, true)})`.)  What
neither development has is a lemma that `left′` behaves as `left`
(β-expansion at a type application; in GTSFImp `G [ℕ]` reveals through
conversions, so the two runs differ syntactically).  That lemma is
about the language, not about the relations, and (B) would need it
too.

**Where (B) is stronger, and why it reduces.**  (B)'s premise relates
the two environments `(σL, σN)` directly; the composite needs a middle
environment `σM` with `σL ⊑ σM` (graduality) and `σM ~ σN`
(parametricity).  Example (one paired X, `γ = [x : X ⊑ X]`,
`M = M′ = (λy. y) x`, X read as `(ℕ, 𝔹, R)` with `R = {(1, true)}`):

```text
(B)          σL = {x ↦ 1 ↓ seal α ℕ},   σN = {x ↦ true ↓ seal β 𝔹}
composite    σM = {x ↦ 1 ↓ seal α′ ℕ},  α tagged by α′ with the entry for ℕ ⊑ ℕ,
             (α′, β) paired with {(1, true)}
```

The middle copies the left's instance and values, upcast where the
middle's type is less precise.  This factorization needs each relation
to be reflexive at the copied values: graduality at `σL` against its
own upcast, parametricity at the middle's values (`refl𝒢` for the
`Syn` class, Section 9).  Graduality reflexivity of values is not in
`proof/LR/`: it relates terms by a precision *derivation*, and the
development has no reflexivity of cast precision (`M ⊑ M`) nor a lemma
for a right upcast alone (`⊑⟨⟩` was narrowed to one cast).  So every
(B) statement about precision-related programs reduces to the
composite plus reflexivity lemmas; the composite is not weaker in what
it can state, only in what the development proves about environments.

## 11. Graduality reflexivity

Proved in `proof/Compose/Refl.agda` (checked through
`proof/Compose/ParametricGraduality.agda`'s import).

**Example.**  `K = Λ Λ ƛ x. ƛ y. x` at `∀X. ∀Y. X ⇒ Y ⇒ X`, and the
compiled `(λh:∀X. X⇒X. h) (ΛX. λx:X. x)`: each is more precise than
itself, `K ⊑ K` at `∀⊑∀ (∀⊑∀ (⇒⊑⇒ X⊑Y (⇒⊑⇒ X⊑Y X⊑Y)))` with every
variable paired with itself, and hence related to itself by the
graduality relation at every direction, stage, world and closing.

**Statements** (`proof/Compose/Refl.agda`):

* `diag` (line 39), `reflᵖ` (line 47): every variable paired with
  itself; `reflᵖ A : diag Δ ⊢ A ⊑ A`.
* `Plain` (line 70): no conversion, no `blame`, only eager casts: the
  terms that cast precision has rules for.  `compileᴱ-plain` (line 81):
  every compiled source program is `Plain`.
* `refl⊑` (line 102): a `Plain` term typed in `⟨ Δ , liftsᵗ Δ , Γ ⟩` at
  A is in `diag Δ ∣ reflCtx Γ ⊢ M ⊑ M ⦂ A ⊑ A ∶ reflᵖ A`.
* `refl⊨` (line 121): hence `diag Δ ∣ reflCtx Γ ⊨ M ⊑ M ⦂ A ⊑ A ∶ reflᵖ A`
  (graduality's fundamental theorem).

No right-only upcast lemma was needed: reflexivity uses the two-sided
cast rule with the same cast on both sides.

**Where reflexivity stops (stop).**  Cast precision has no rule for a
conversion, for `blame`, or for a cast that is not eager.  Example:

```text
(ƛ z. z) ↑ (seal α ℕ ↦↑ unseal α ℕ)       typed at ℕ ⇒ ℕ in the store α := ℕ
```

which a type application leaves behind (`β-Λ`).  No derivation
`M ⊑ M` exists for it, so `refl⊨` does not apply; and it is typed in a
runtime store, outside the source-shaped contexts of both fundamental
theorems.  Semantically it is related to itself; proving that needs the
two fundamental theorems for runtime terms, which neither development
has.

**The factorization is not finished.**  Copying the left environment
to the middle (`σM := σL`, environment types equal on both sides) needs
graduality's `𝒢` between `σL` and its copy, i.e. `𝒱ᵀ` of each value
with itself *at the given world*.  `refl⊨` gives `ℰ`; for two values,
`proof/LR/`'s `ℰ` arrives at a world rebuilt from the (empty) runs, with
tags fixed only by the extension condition, so `𝒱` at the original
world needs an inversion lemma (the rebuilt world equals the given one
up to identity embeddings, then `𝒱-resp`/monotonicity), which
`proof/LR/` does not have (its adequacy reads values at the arrival
world, `proof.LR.Guarantee.RelAt`).  The other factorization
(`σM := σN`, middle = right) is `forward₁`/`backward₁` of Section 9,
already proved for syntactic right environments.  (Superseded by
Section 12: the inversion lemma is proved.)

## 12. Value inversion and the middle copied from the left

Proved in `proof/Compose/ValInv.agda` and `proof/Compose/Factor.agda`.

**Example.**

```text
left    X; x:X⇒X ⊢ (λz:ℕ. x) 3 : X ⇒ X        σL = {x ↦ λy. y}  (by X's left name α)
middle  X; x:X⇒X ⊢ (λz:★. x) 3⟨ℕ!⟩ : X ⇒ X    σM = {x ↦ λy. y}  (by X's middle name α′)
right   the middle term, σN = {x ↦ g}         (by X's right name β)
```

`σM` is built from `σL`: the same value `λy:X. y`, closed by the middle's
names.  The only premise is parametricity's, between `λy. y` (at α′) and
`g` (at β) under the relation of `(α′, β)`: the left and right
environments are related directly.  If the left returns, the middle
returns, and the right returns a related value at every stage.

**The world lemma** (`proof/Compose/ValInv.agda`).  It holds as stated.

* `back` (line 47): the world rebuilt from two empty runs (the given
  stores, the right run's steps `done`, tags equal to the given world's
  up to identity renamings, by the extension condition) has the given
  world as a future.
* `arrive` (line 63): monotonicity along `back`, then the terms
  (`renameᵗᵐ-id`) and the interpretation (`transportI-id`, `≈ᴵ`) come
  back.
* `valInv` (line 81): two values related by `ℰ d (k + 1)` in w are
  related by `𝒱 d (k + 1)` in w, for both directions (`≺`: the left's
  run is `none`, the right's `↠-refl`; `≻` the mirror; every other
  disjunct contradicts a value).
* `valInv∀` (line 113): related as expressions at every stage, related
  as values at every stage in w (stage 0 by `𝒱-down`).

**The factorized composite** (`proof/Compose/Factor.agda`).

* `LeftEnv` (line 70): each variable's value is a typed λ, Λ or constant
  (`Syn`) with a `Plain` body, in a source-shaped context.
* `copy𝒢` (line 79): graduality's `𝒢 d n (reflCtx Γ) w δ σL σM` for
  `σL x = close ηL `_ (V x)` and its copy `σM x = close ηM `_ (V x)`,
  at every direction and stage: `refl⊨` at the value, `valInv∀`, and
  the copy typed by `closeTyped`.
* `forward₂` (line 113), `backward₂` (line 128): for
  `d : diag Δ ∣ reflCtx Γ ⊢ M ⊑ M′`, a left environment `LeftEnv Γ V`,
  a graduality instance (`FundI (diag Δ) w ηL ηM δ`), and the right
  closing `(ηN, σN)` related to the copy by parametricity (`Paired`,
  `𝒢`): the composite observations of `open-forward`/`open-backward`,
  with no graduality premise left.

**Restrictions.**  Type variables are paired with themselves (`diag`)
and the environment's types are the same on both sides (`reflCtx`), so
that the copy has the middle's types.  An environment type that is less
precise in the middle (`x : ℕ ⊑ ★`) would need the copy to be upcast
(`1 ⟨ℕ!⟩` for `1`); that needs the one-sided right cast lemma, which
`proof/LR/` narrowed to `？(id ★ ↦ id ★)`.  Environment values are
syntactic (Section 9's class) for the same reason as there.

## 13. Scoping: fundamental theorems for runtime stores (no proofs)

**Goal, on the example.**  In the store `α := ℕ`,

```text
R = (ƛ z. z) ↑ (seal α ℕ ↦↑ unseal α ℕ)   : ℕ ⇒ ℕ
```

should be related to itself by both relations.  Paper check under the
natural world (α paired with itself, payloads related at ℕ): applied to
related `(n, n)` at ℕ, both sides run
`((ƛ z. z) · (n ↓ seal α ℕ)) ↑ unseal α ℕ —→ (n ↓ seal α ℕ) ↑ unseal α ℕ
—→ n`, so the results are related at ℕ.  **No obstruction found**: no
runtime term was found that is not related to itself under the natural
world (Section 13.5).

### 13.1 The world builder

A runtime store `Σ = store-bind (… (store-bind store-empty A₁) …) Aₘ`
binds name i to `Aᵢ : Ty (i − 1)`, a type over older names only
(`TyStore.agda`:24), so recursion on the store is well founded.

* **Parametricity** (`ParamWorld`).  `natW Σ k`: every name α paired
  with itself (as `diagW`, `proof/Compose/Diag.agda`:95), with the
  relation `PairRel A A (RA ρΣ A)` (`proof/Param/Pairs.agda`:72;
  `RA` from `proof/Param/Comp.agda`), where `ρΣ` reads the older names
  by the same construction.  Stratification: a pair in a world of stage
  `k + 1` stores `Rel (k + 1)`, whose top component is `𝒱 k` at the
  truncated world, so the recursion is on the stage first and the store
  second; `PairRel-kripke` gives Kripke, `𝒱-down`/`mono𝒱`
  (`proof/Param/Mono.agda`) give the rest.  `Paired (natW Σ k) id id`
  by `diag-paired`.
* **Graduality** (`proof/LR/World.agda`:240).  A world with left store
  Σ, right scope and store Σ (`pid`), `ΣR = Σ`, and the tag of each name
  α equal to `(just α , seals α [] [α] (desc (reflᵖ A) env envR))`:
  the name is its own right partner, and its payloads are read by the
  descriptor of the binding's reflexive precision, whose environment
  gives the older names their own entries (recursion on the store).
  `FundI` (`proof/LR/Semantic.agda`:63) would then hold for
  `Δ := m` (all store names are the term's type variables), `ηL = ηR =
  id`, with `tagP` by construction and `rsealP` from the right seal list
  `[α]`.  Pre-existing names are thus treated exactly as the names
  `Λ⊑Λ` creates (`proof/LR/CompatLam.agda`), except that their entries
  are built from the store instead of from a clause's descriptor.

### 13.2 Graduality: precision rules, or semantic reflexivity

`proof/LR/CastPrecision.agda` has no rule for `↑`, `↓`, `blame` or a
non-eager cast.  A precision judgment for runtime terms is not needed:
reflexivity only needs `⊨`, which can be proved by induction on runtime
*typing* (as `proof/Param/Fundamental.agda` does), reusing the
compatibility lemmas rule by rule and adding three:

* `blame`: the left blames; allowed by both directions (in `≻` the right
  blames too, which `≻` allows when the left blames).  New, small.
* `M ↑ c`, `M ↓ c` at a paired name, both sides converting at the same
  name: the conversion lemma in mode pair
  (`proof/LR/ConvLemma.agda`, `revC`/`conC`) does the reveal at a name
  whose entry is in the world; it is stated for the `Λ` instances
  (`proof/LR/ConvLambda.agda`) and needs restating for a conversion in
  the term.  New, medium.
* casts: `compat-⟨⟩` (`proof/LR/CompatCast.agda`:336) and the cast lemma
  (`proof/LR/CastLemma.agda`:726, `Eager c → Eager c′`) need eager
  casts.  Reachable runtime casts are eager (`β-∀` and `β-inst` keep
  eagerness, `eager-close`; `β-⇒`, `ground`, `expand` split eager casts
  into eager ones); a typed term with a non-eager cast is not reachable
  from a compiled program.  Restricting the theorem to eager casts is
  the cheap option.

### 13.3 Source-shaped assumptions, file:line

| place | assumption | tag |
|---|---|---|
| `proof/LR/Semantic.agda`:99–101 | `liftsᵗ`: every type variable bound to nothing | needs a new argument (typing in `Σ`) |
| `proof/LR/Semantic.agda`:115 | `typedR` in `⟨ Δ′ , liftsᵗ Δ′ , … ⟩` | generalizes mechanically, given 13.1 |
| `proof/LR/Semantic.agda`:63 (`FundI`) | type variables are store variables with entries | generalizes mechanically (13.1) |
| `proof/LR/CompatBase.agda`:237–242 (`lifts-empty`, `lifts-ren`) | renaming out of `liftsᵗ` is a store renaming | needs a new argument (`StoreRen` of the bindings) |
| `proof/LR/CompatBase.agda`:254–262 (`closeTyped`) | via `lifts-ren` | generalizes mechanically after the above |
| `proof/LR/CompatLam.agda`:106, `proof/LR/CompatLamOnly.agda`:547 | `store-lift (liftsᵗ Δ′)` under `Λ` | generalizes mechanically (`store-lift Σ`) |
| `proof/LR/Guarantee.agda`:118–148 (`w₀`, `fund₀`, `closedℰ`) | empty initial world | generalizes mechanically (start from the world of 13.1) |
| `proof/LR/CastPrecision.agda` (whole) | no `↑`, `↓`, `blame`; eager casts | needs a new argument (13.2; semantic route) |
| `proof/LR/Elaboration.agda`:135, 178 | compiled terms | unaffected (source programs) |
| `proof/LR/Relation.agda`:165, 501, 666; `Monotone.agda`:231–263, 833–837; `IdentityCast.agda`:363–385, 704–711; `ConvClose.agda`:182–193, 446; `ConvLemma.agda`:1199–1242; `ConvRight.agda`:668–686 | `closedI`: the closed interpretation of `★`'s payloads, not a store assumption | unaffected |
| `proof/LR/DropId.agda`:107–167 | examples at `w₀` | unaffected |
| `proof/Param/Fundamental.agda`:43–66 | statement over `liftsᵗ Δ`; `⊢reveal`/`⊢conceal` via `sealFree↑`/`↓` | needs a new argument (seal/unseal cases) |
| `proof/Param/CompatConv.agda`:43–60 (`lifts∌`, `sealFree↑`, `sealFree↓`) | no name bound, so conversions are seal-free | needs a new argument: a seal or unseal at a bound name |
| `proof/Param/CompatConv.agda`:62, 73 (`compat-↑`, `compat-↓`) | `c : Conv↑ Δ A A` (identity conversions) | needs a new argument (compat at `seal α A`, `unseal α A` with the pair's `PairRel`; the kit of `proof/Param/RevealKit.agda` reads it) |
| `proof/Param/Compat.agda`:122–150 (`Paired`, `Sem`) | names paired with *some* relation | needs a new argument: record that bound names carry `PairRel` of their binding |
| `proof/Param/Closure.agda`:72–80, 181–187, 328–355; `ClosureR.agda`:180–189 | `SF↑-eq`: identity wrappers are seal-free | unaffected (identity wrappers only) |
| `proof/Param/CompatTyAbs.agda` (`compat-Λ`) | `store-lift` body | generalizes mechanically |
| `proof/Param/FreeKit.agda`:311, `FreeTheorems.agda`:98–322 | `∅ʷ` for closed programs | unaffected (consumers) |

### 13.4 Size, as counts

* Parametricity: 1 new world builder (`natW`, with its `Paired` and
  Kripke facts: about 4 lemmas); `Sem` restated with the bound names'
  relations (1 definition, and every compatibility lemma's statement
  re-read: 12 lemmas, mostly unchanged proofs); 2 new compatibility
  lemmas (seal, unseal); the fundamental theorem's two conversion cases
  rewritten.  About 7 new lemmas, about 14 touched.
* Graduality: 1 new world builder with entries from the store (about 5
  lemmas: tags, `FundI` fields, `GoodI`, typing of the store); a
  semantic fundamental theorem over runtime typing (1 new theorem, by
  induction on typing, 13 cases, 10 of them existing compatibility
  lemmas re-indexed from precision to typing); 3 new compatibility
  lemmas (`blame`, reveal, conceal); `lifts-ren`/`closeTyped`
  generalized (2).  About 10 new lemmas, about 15 touched.
* No change to `proof/LR/Relation.agda`, `proof/LR/World.agda`,
  `ParamRelation.agda` or `ParamWorld.agda` is expected.

### 13.5 Risks

* **Graduality reveal at a pre-existing name.**  The conversion lemma's
  hypotheses (`ConvI`, `SealI`) were shaped by the `Λ` instances, where
  the name is new and the reveal is the first thing that happens.  At a
  runtime conversion the name is old, its entry is already in the
  world, and other names created later may occur in the conversion's
  type.  Freshness hypotheses (`NewRC`, the `nb′` of `ConvI-newP`) may
  not hold as stated.  Unclear.
* **Stage accounting for a runtime reveal in `≻`.**  A left
  `conceal-reveal` is not counted in `≻`; paired names unseal on both
  sides, so the right pays (R1).  Expected fine; to check against the R1
  table of `notes/logrel-dgg.md`.
* **Non-eager casts.**  If the theorem must cover every typed term (not
  only reachable ones), the cast lemma needs non-eager casts, which it
  was never designed for.  Unclear; avoidable by restricting to eager
  casts.
* **Identity wrappers in graduality.**  Runtime terms carry the
  reflexive casts of `β-∀` and the seal-free conversions of reveals
  (Sections 1 and 9 of `notes/parametricity.md`); graduality handles them
  by `proof/LR/IdentityCast.agda` and the closure oracle
  (`ConvClose`), so they are expected to be fine, but only on
  relations `proof/LR/` itself built.

## 14. Gap 1: a less precise middle environment

Proved in `proof/Compose/FactorDyn.agda` for base types into `★`.

**Example.**

```text
left    x:ℕ ⊢ M      σL = {x ↦ 3}
middle  x:★ ⊢ M′     σM = {x ↦ 3 ⟨ℕ!⟩}      (x : ℕ ⊑ ★)
right   x:★ ⊢ M′     σN = {x ↦ 3 ⟨ℕ!⟩}, or any value related to it at ★
```

The middle's value is the left's constant injected.  No cast lemma is
needed: graduality's relation at `ι ⊑ ★` is that injection itself
(`baseInj`, in `≻` under the guard).

**Statements** (`proof/Compose/FactorDyn.agda`):

* `Kind` (line 62), `mixCtx` (line 70): an environment entry is
  `same A` (`A ⊑ A`) or `dyn ι` (`ι ⊑ ★`).
* `Good` (line 85), `LeftEnvK` (line 90): at `same A` a typed syntactic
  value with a `Plain` body; at `dyn ι` a constant of type ι.
* `copy` (line 102): the middle's environment (the left's value closed
  by the middle's names, injected at `dyn` entries).
* `copy𝒢K` (line 120): graduality's `𝒢` between the left environment and
  `copy`, every direction and stage.
* `forward₃` (line 174), `backward₃` (line 187): the composite over such
  contexts; only parametricity's premise (copy against σN) is left.

**Not done (superseded by Section 19 for value casts): the general
right-only upcast.**  Upcasting a value at a
function type or a `∀` type needs a cast on the right alone that is not
`？(id ★ ↦ id ★)`, and these are exactly the rows `proof/LR/` left open
when it narrowed the rule (the deleted `CastInductionR`, open fields
`rowInstR` and `rowGenPairR`; logrel-dgg, "The right cast alone").
Examples of where the copy needs them:

```text
x : (∀X. X⇒X) ⊑ ★⇒★        the upcast is inst (…)                rowInstR
x : (∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ  the upcast is gen (X! ↦ ？X) ↦ id ℕ:
                            its domain is a right-only gen          rowGenPairR
```

No counterexample was found: both are expected to hold (the left-only
counterparts, cases 4 and 5, are proved), but they are not proved.
Non-diagonal type-variable correspondences (left-only variables) fall
under the same rows.

## 15. Gap 2: runtime stores (stopped at the main risk)

**The freshness hypotheses do not hold at pre-existing names, as
stated.**  `proof/LR/ConvLemma.agda`'s conversion lemma asks every
*other* leaf of the interpretation to be closed under conversions at the
converted variable (`ConvI`, line 749, through `FreshP`, line 338), and
`FreshP` quantifies only over variables that are new for the leaf's world
(`NewL e β`, line 311; on the right `NewRC`, line 315).  At a conversion
in a runtime term, the converted variable already exists in the world
where the other leaves live.

**Concrete term.**  Store `β := 𝔹` (older), `α := ℕ` (newer); values
`V : β ⇒ α`.

```text
V ↑ 〖 α , ℕ ↑ ＇β ⇒ ＇α 〗  =  V ↑ (id↓ (＇β) ↦↑ unseal α ℕ)      : β ⇒ ℕ
```

The conversion lemma at α needs `FreshP` of β's leaf at the conversion
at α, i.e. with `NewL e α` for an extension e out of the world where
β's leaf lives.  That world already contains α, so `NewL e α` is false
for every e, and the hypothesis cannot be supplied.  (The relation does
hold: at β's position the conversion is `id↓ (＇β)`, an identity step.)

A second gap of the same kind: a typed conversion may mix names, e.g.
in the same store

```text
W ↑ (seal α ℕ ↦↑ unseal β 𝔹)      : ℕ ⇒ 𝔹,   W : α ⇒ β
```

which is not a generated conversion `〖 γ , R ↑ T 〗` at a single name,
so the conversion lemma does not apply to it at all.  Reduction never
produces such a term (each reveal is at one name), but typing allows it.

**Candidate repairs, on the two terms.**

* **(R1) Weaken `FreshP` at store-variable leaves.**  Every leaf of the
  runtime world (13.1) is an entry at a store variable, whose type is
  atomic, so a conversion at another name passes over it as `id↑`/`id↓`,
  one identity step, with no freshness needed.  Ask `ConvI` for this
  weaker hypothesis at such leaves.  On the first term: β's position is
  `id↓ (＇β)`, closed by one `id-conceal` step.  Does not handle the
  second term.
* **(R2) A conversion lemma by induction on the typed conversion**, with
  each name's world entry (paired with itself, payloads at its binding):
  `unseal γ R` reads γ's entry, `seal γ R` writes it, `↦↑`/`↦↓` split as
  in `β-reveal-⇒`/`β-conceal-⇒`, `` `∀↑ `` allocates as `β-reveal-∀`.
  Handles both terms: on the second, the argument is sealed at α (α's
  entry), the result unsealed at β (β's entry).  New lemma, of the size
  of `proof/LR/ConvMain.agda`.
* **(R3) Restrict to reachable runtime terms** (single-name generated
  conversions) and use (R1).  Covers the first term and every term
  reduction produces; excludes the second.

Parametricity's side has the analogous gap but no freshness issue:
`proof/Param/CompatConv.agda`'s `compat-↑`/`compat-↓` cover only
seal-free conversions; (R2)'s induction is the natural repair there too,
reading pairs through `PairRel` (`proof/Param/Pairs.agda`).  Not
started, per the order (graduality's risk first decides the design).

The "values must be syntactic" restriction of Diag/Factor stays until
Gap 2 is done.

## 16. Repair (R2) and the open right-only rows: paper checks

Jeremy chose (R2) for Gap 2 and asked for the two right-only rows for
Gap 1.  This section checks both on paper and fixes the statements; the
Agda is not written yet (Section 16.4).

### 16.1 The two terms of Section 15

Store `β := 𝔹` (older), `α := ℕ` (newer).  The natural world pairs each
name with itself; the pair carries "sealed at the name, payloads related
at its binding" (`PairRel A A (RA ρ A)`, `proof/Param/Pairs.agda`:72;
for graduality the entry `seals α [] [α] (desc (reflᵖ A) …)`).

**First term**, `V : β ⇒ α` related to itself:

```text
V ↑ (id↓ (＇β) ↦↑ unseal α ℕ)            : β ⇒ ℕ
applied to (W, W′) related at β (sealed at β, payloads related at 𝔹):
—→ (V · (W ↓ id↓ (＇β))) ↑ unseal α ℕ      β-reveal-⇒
—→ (V · W) ↑ unseal α ℕ                    id-conceal    (β's position: an identity step)
—↠ (U ↓ seal α ℕ) ↑ unseal α ℕ             V's clause: results sealed at α
—→ U                                       conceal-reveal: α's entry gives U, U′ related at ℕ
```

Each name is read through its own entry; nothing about α being new is
used.  Stages: in `≺` the left's steps are counted and the reads are one
stage down after a counted step; in `≻` the right takes the same steps
(the right's `conceal-reveal` pays for reading α's entry one stage
down, R1).  Holds.

**Second term**, `W : α ⇒ β` related to itself:

```text
W ↑ (seal α ℕ ↦↑ unseal β 𝔹)             : ℕ ⇒ 𝔹
applied to (n, n) at ℕ:
—→ (W · (n ↓ seal α ℕ)) ↑ unseal β 𝔹       β-reveal-⇒
   (n ↓ seal α ℕ, n ↓ seal α ℕ) related at α: payloads related at ℕ (writing α's entry)
—↠ (U ↓ seal β 𝔹) ↑ unseal β 𝔹             W's clause: results sealed at β
—→ U                                       β's entry gives U, U′ related at 𝔹
```

Holds; the two names are read and written independently.

### 16.2 (R2), the statements

Parametricity (`proof/Param/`), for a conversion typed in a runtime
store `Σ : TyStore Δ` whose names are the interpretation's variables:

```text
Bound w ηL ηR Σ  =  every X with Σ ∋ X ⦂ R has its pair (ηL X, ηR X) in w,
                    carrying PairRel (R closed) (R closed) (RA ρ₀ R) as
                    created (ρ₀ = ρᴺ at the creation stores, ρ its weakening)
convRT↑ : Bound w ηL ηR Σ → Σ ⊢↑ c → Value V → Value V′
        → 𝒱 k w (ρᴺ ηL ηR) A V V′
        → ℰ k w (ρᴺ ηL ηR) B (V ↑ rename↑ ηL c) (V′ ↑ rename↑ ηR c)
convRT↓ : the same for Σ ⊢↓ c and ↓
```

by mutual induction on the typing of c (`Conversion.agda`:128–163):

* `unseal X R`: `Close-var`, `SealedS`, then `Sealed-use`
  (`proof/Param/Pairs.agda`) at the stored relation, `conceal-reveal`
  on both sides, `fromClose` (`proof/Param/Comp.agda`:253) to `𝒱` at R;
* `seal X R`: the value `V ↓ seal α R` is in `𝒱` at `＇X` by
  `Sealed-make` from `𝒱` at R one stage down;
* `id↑`/`id↓`: one identity step (`id-reveal`/`id-conceal`);
* `↦↑`/`↦↓`: the wrapped value is a function value; its function clause
  in a future world runs `β-reveal-⇒` and binds the argument's opposite
  conversion (the other lemma) and the result's (this lemma), as
  `dec⇒`/`wrapLℰ` do for identity wrappers (`proof/Param/Closure.agda`);
* `` `∀↑ ``/`` `∀↓ ``: the body is typed in `store-lift Σ`
  (`Conversion.agda`:140), so its own variable is never sealed or
  unsealed; at the instantiation `β-reveal-∀` allocates a fresh pair and
  reveals it with a generated conversion, which is the existing reveal
  lemma (`proof/Param/Reveal.agda`, `RevealPair.agda`); the body's
  conversion is this lemma under one more name.

Then `SemΣ Σ Γ M A` (as `Sem`, `proof/Param/Compat.agda`:146, plus
`Bound`), the fundamental theorem over `⟨ Δ , Σ , Γ ⟩` with `compat-↑`,
`compat-↓` by `convRT↑`, `convRT↓`, and a natural-world builder `natW Σ`
(diagonal pairs carrying `PairRel`, Section 13.1) giving `Bound`.

Graduality (`proof/LR/`): the same induction with the world's tags as
entries; `unseal` reads the entry one stage down (counted on both
sides), `seal` builds it; `↦` by the existing function-proxy pattern
(`FunConv`, `proof/LR/ConvLemma.agda`); `∀` by the existing pair
reveal (`PairRev`) at the fresh name.  `ConvI`/`FreshP` are not used,
so the freshness obstruction of Section 15 does not arise.

### 16.3 The right-only rows (Gap 1)

* **`rowInstR`**, example `x : (∀X. X⇒X) ⊑ ★⇒★`, left `F`, middle
  `F ⟨inst c⟩`.  It is case 6 (left `∀ᶜ`, right `inst`,
  `proof/LR/Case6.agda`) with no left cast: the right allocates
  `α′ := ★` at the cast; the goal's left-only clause, at the left's
  later instantiation `F [T]`, uses the hypothesis's pair clause (from
  `F ⊑ F`, reflexivity) at `(T, ＇α′, "sealed at α′, then the goal's
  leaf")`, with the right's run replayed from the store after α′
  (`proof/LR/Replay.agda`).  The left takes no `β-∀` step, which only
  removes case 6's left wrapper.  Expected to hold; the replay is the
  bulk of the work.
* **`rowGenPairR`**, example `x : (∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ`, the upcast
  `gen (X! ↦ ？X) ↦ id ℕ`: applied, the right casts its argument by the
  `gen` alone, from `★⇒★` to `∀X. X⇒X`, against a left argument at
  `∀X. X⇒X`: a right `gen` against a left value at `∀⊑∀` from `∀⊑`
  (`∀X. X⇒X ⊑ ★⇒★` to `∀X. X⇒X ⊑ ∀X. X⇒X`).  It is case 7
  (`proof/LR/Case7.agda`, left `∀ᶜ`, right `gen`) with no left cast:
  at the pair clause `(T, T′, R)` the right's `β-gen` allocates
  `α′ := T′`; the hypothesis's left-only clause at T, with the leaf
  "tagged and sealed by α′, then R" (one stage down behind the right
  wrapper).  Expected to hold.

### 16.4 Status and counts

Not written in Agda in this round.  Counts, from the templates:

| piece | new lemmas | template (lines) |
|---|---|---|
| Param `Bound`, `Bound-wk`, `Bound-lift`, `natW` | 4 | `Pairs.agda` (176), `Diag.agda` |
| Param `convRT↑`/`convRT↓` (5 cases each) | 2, with ~6 helpers | `Closure.agda` (429), `Reveal.agda` (738) |
| Param `SemΣ`, fundamental over `Σ` | 1 + 12 compat lemmas restated | `Compat.agda` (340), `Fundamental.agda` |
| LR conversion lemma by induction | 2, with ~8 helpers | `ConvLemma.agda` (5028, of which `FunConv`/`PairRev` reused) |
| LR runtime world, `FundI` | ~5 | `Semantic.agda`, `CompatBase.agda` |
| LR semantic fundamental over runtime typing | 1 + 13 cases (10 existing compat lemmas re-indexed), `blame` new | `Fundamental.agda`, `CompatTerm.agda` |
| `rowInstR` | 1 + replay obligations | `Case6.agda` (938), `Replay.agda` (444) |
| `rowGenPairR` | 1 | `Case7.agda` (1764) |

## 17. Parametricity over runtime stores (Milestone A, proved)

Repair (R2) for parametricity, as fixed in Section 16.2, is proved.
Both terms of Section 15 are related to themselves:

```text
store  β := 𝔹 (older), α := ℕ (newer)
term₁  (λx:β. 3 ↓ seal α ℕ) ↑ (id↓ (＇β) ↦↑ unseal α ℕ)       : β ⇒ ℕ
term₂  (λx:α. true ↓ seal β 𝔹) ↑ (seal α ℕ ↦↑ unseal β 𝔹)    : ℕ ⇒ 𝔹
term₀  (λz. z) ↑ (seal α ℕ ↦↑ unseal α ℕ)  (store α := ℕ)   : ℕ ⇒ ℕ
```

`proof/Param/RuntimeExamples.agda`: `rel₁`, `rel₂`, `rel₀` give
`∀ k → ℰ k (natW Σ k) ρΘ A term term` (lines 82, 94, 108); `conv₁`,
`conv₂` (lines 59, 64) give the conversions of *any* values related at
`β ⇒ α` (resp. `α ⇒ β`).  `term₂` is the mixed-name conversion that the
graduality conversion lemma does not cover (Section 15).

### 17.1 What a bound name carries

`BoundAt w ρ α α′ R` (`proof/Param/Bound.agda`:68): the pair (α, α′)
is in w with some relation S, and

* `use`: from stage 1 on, `S` relates `T, T′, U, U′` only if
  `T = R` closed on the left, `T′ = R` closed on the right, `U`, `U′`
  are values, and `𝒱` at R relates them (in every weakening);
* `make`: `𝒱` at R (values) gives `S` at the closed types.

This is the property form of Section 16.2's "`PairRel (R closed)
(R closed) (RA ρ₀ R)` as created": the natural world's relation is that
`PairRel` (`natS`, line 250), and `natW-bound` (line 272) proves its
`use` and `make` (by `fromClose`).  Stating the properties instead of
the relation makes weakening (`BoundAt-wk`), truncation and the shift
under a binder (`BoundAt-ext`, by `𝒱-ren`) one lemma each, with no
creation-time stores to track.

`Bound w ηL ηR Σ` (line 174): every `Σ ∋ X ⦂ R` has
`BoundAt w (ρᴺ ηL ηR) (ηL X) (ηR X) R`.  Preserved by extension
(`Bound-wk`, 178), truncation (`Bound-⌊⌋`, 186), and the binder of a `Λ`
or a `∀` conversion after both allocations (`Bound-lift`, 194: the body
is typed in `store-lift Σ`, so the new name needs nothing); vacuous for
`liftsᵗ Δ` (`Bound-lifts`, 209).

`natW Σ k` (line 265) is the diagonal world (`diagW`, moved from
`proof/Compose/Diag.agda` to `proof/Param/DiagWorld.agda` so that
`proof/Param/` does not depend on `proof/Compose/`) with relation
`natS ρΘ (bindingAt Σ (ofLvl Θ ℓ))` at level ℓ; `natW-paired` (268),
`natW-bound` (272).

### 17.2 The conversion lemma

`proof/Param/ConvRT.agda`:338, 352:

```text
convRT↑ : ∀ k → Σ ⊢↑ c → Bound w ηL ηR Σ → Value V → Value V′
  → 𝒱 k w (ρᴺ ηL ηR) A V V′
  → ℰ k w (ρᴺ ηL ηR) B (V ↑ rename↑ ηL c) (V′ ↑ rename↑ ηR c)
convRT↓ : the same for Σ ⊢↓ c and ↓
```

by mutual induction on the conversion's typing, with `contConv↑`,
`contConv↓` (368, 383: the conversion as a `Cont` in every future world):

* `unseal X R` (`unsealℰ`): stage 1 is trivially related (the left is
  neither a value nor blame); from stage 2, `Close-var`, `Sealed-use`
  at X's pair, the pair's `use` (types and `𝒱` at R one stage down),
  `conceal-reveal` on both sides;
* `seal X R` (`seal𝒱`): `Sealed-make` with the pair's `make`;
* `id`: one identity step on each side;
* `↦↑`/`↦↓` (`app↑`, `app↓`): `β-reveal-⇒`/`β-conceal-⇒` on both
  sides, then the argument's opposite conversion (the other lemma) and
  the result's (`contConv`) bound;
* `` `∀↑ ``/`` `∀↓ `` (`instGen`, line 238): both sides allocate at the
  instance (`β-reveal-∀`/`β-conceal-∀`); the new pair is created with
  `PairRel T T′ R` exactly as in `compat-Λ`; the value's `∀` clause is
  used at the new pair, the body's conversion bound under `keep η`
  (`Bound-lift`), and the pair revealed by `rev2ℰ`.

No freshness hypothesis: each name is read through its own pair,
which is the point of (R2).

### 17.3 The fundamental theorem

`SemΣ Σ Γ M A` (`proof/Param/CompatRT.agda`:79) is `Sem` with
`Bound w ηL ηR Σ` added.  Its compatibility lemmas carry `Bound` along,
and `compatΣ-↑`/`compatΣ-↓` are `contConv`.

```text
fundamentalΣ : ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → SemΣ Σ Γ M A
                                     (proof/Param/Fundamental.agda:68)
closedΣ : ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A → ∀ k → ℰ k (natW Σ k) ρΘ A M M  (145)
```

**Cleanup (done).**  The source-shaped theorem is now a corollary:

```text
fundamental : ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Sem Γ M A        (131)
fundamental d k w ηL ηR γ γ′ pr g =
  fundamentalΣ d k w ηL ηR γ γ′ pr Bound-lifts g
```

and `closed` (136) is unchanged.  The old simply typed compatibility
lemmas (`compat-var`, `compat-$`, `compat-blame`, `𝒱-ƛ`, `compat-ƛ`,
`compat-·`, `compat-⊕` and their continuations in `Compat`; `𝒱-Λ`,
`compat-Λ` in `CompatTyAbs`; `compat-•`; `compat-⟨⟩`; the whole of
`CompatConv`: `sealFree↑`/`↓`, `compat-↑`/`↓`) are deleted;
`FundamentalRT.agda` is merged into `Fundamental.agda`.  What stayed in
those files are the store-independent helpers (`Sem`, `𝒢`, `Paired`,
`𝒱-const`, `extend𝒢`, `Cont-app₂`, `Cont-prim₂`, `ρᴺ-keep`, `annBody`,
`Cont-•`, `readsᴺ`); `lifts∌` moved to `proof/Param/Bound.agda`.  Every
public statement (`Parametricity.agda`, `FreeTheorems.agda`) and every
free-theorem example checks unchanged; net −320 lines.

### 17.4 What remains

* **Milestone B, graduality over runtime stores.**  Done: Section 20.
* **Milestone C, lifting the syntactic-values restriction.**  Done:
  Section 18.
* **Milestone D, the right-only rows.**  Proved, and the composite
  takes entries upcast by a value cast (Section 19).  Open: an upcast
  whose head is `inst` (Section 19, last paragraph).
* **Cleanup.**  Done (Section 17.3).

## 18. Values related in the given world (Milestone C, proved)

**Example.**  A middle environment whose value is an inert cast:

```text
middle  x : ℕ ⇒ ★ ⊢ x 3 : ★        σM = {x ↦ (λy. y) ⟨ id ℕ ↦ ℕ! ⟩}
```

Before, `refl𝒢` (`proof/Compose/Diag.agda`) related only a λ, a Λ or a
constant to itself, so this σM was outside `forward₁`/`backward₁`.
Now `(λy. y) ⟨ id ℕ ↦ ℕ! ⟩` is related to itself at `ℕ ⇒ ★` *in the
given world*: applied to related `(n, n)`, both sides take `β-⇒`, run
`(λy. y) (n ⟨id ℕ⟩)`, and inject the result at `ℕ`, which `𝒱` at `★`
relates.  The point is "in the given world": the cast lemma
(`proof/Param/CastLemma.agda`) concludes `ℰ`, whose value clause only
gives `𝒱` in some future world (it may add pairs), and `𝒱` is not
anti-monotone; `𝒢` asks for `𝒱` in the world itself.

**Statements.**

* `castV𝒱` (`proof/Param/CastValue.agda`:59): if c is inert and V, V′
  are values related at A in w, then `V ⟨ c ⟩` and `V′ ⟨ c ⟩` (closed by
  sL, sR, under the cast lemma's `Reads`) are related at B in w.  By
  cases on `Inert c`: `fun` is `fun𝒱`, `all` is `all𝒱`, `genᵥ` is
  `gen𝒱` (the closed source type is not `★`, as in `caseGen`), an
  injection at a name is `nameTo𝒱` (`injVar𝒱`, 48), at `ι`, `★⇒★`,
  `∀★` it is `tag𝒱ι`, `tag𝒱⇒`, `tag𝒱∀`.  All of them existed inside the
  cast lemma's cases; no new proof obligation.
* `fundamental𝒱` (`proof/Param/Fundamental.agda`:93): for a value V
  typed in `⟨ Δ , Σ , Γ ⟩` (any runtime store Σ), the closings by
  related environments in a world with `Paired` and `Bound` are related
  by `𝒱` in that world.  By induction on `Value V`: λ (`𝒱Σ-ƛ`), Λ
  (`𝒱Σ-Λ`), constants (`𝒱-const`), inert casts (`castV𝒱`, with
  `readsᴺ`), conversion values `↑ (c ↦↑ d)`, `↑ ∀↑`, `↓ seal`,
  `↓ (c ↦↓ d)`, `↓ ∀↓` (`fun↑𝒱`, `all↑𝒱`, `seal𝒱`, `fun↓𝒱`, `all↓𝒱`
  of `proof/Param/ConvRT.agda`).
* `ValEnv` (`proof/Compose/Diag.agda`:102) replaces `Syn`/`SynEnv`:
  each environment value is the closing of *any* typed value in a
  source-shaped context.  `refl𝒢` (109) is `fundamental𝒱` with
  `Bound-lifts`; `forward₁`/`backward₁` (132, 146) take `ValEnv`.
* `LeftEnv` (`proof/Compose/Factor.agda`:70) and `Good`
  (`proof/Compose/FactorDyn.agda`:84) ask `Value` instead of `Syn`: any
  `Plain` value (so an eager inert cast such as
  `(λy. y) ⟨ id ℕ ↦ ℕ! ⟩` too), since graduality's `refl⊨` takes any
  `Plain` term.

**What is still restricted.**  Superseded by Section 20: the
graduality half now takes any value with eager casts typed in a runtime
store Σ (given `BoundI`).  What stays source-shaped is the precision
derivation `M ⊑ M′` itself (cast precision has no conversion rules).

## 19. The right cast alone, in general (Milestone D, rows proved)

**Example** (`rowGenPairR`).  Left `Λ ƛ x`, right
`(ƛ y) ⟨gen ((Y!) ↦ (？Y))⟩`, from `∀X.X⇒X ⊑ ★⇒★` (X left-only) to
`∀X.X⇒X ⊑ ∀Y.Y⇒Y` (X paired).  At a clause `(T, T₀, R)` of the target's
pair value the left instantiates without a step; the right takes
`β-gen`, allocating α′ := T₀; the hypothesis's left-only clause is read
at T with the leaf "tagged and sealed by α′, then R"; the lemma at the
`gen`'s body (a smaller cast) runs inside the right's reveal of α′.

**Example** (`rowInstR`).  Left `Λ ƛ x` at `∀X.X⇒X`, right
`(Λ ƛ y) ⟨inst c⟩`, c from `Y⇒Y` to `★⇒★`, from `∀X.X⇒X ⊑ ∀Y.Y⇒Y` to
`∀X.X⇒X ⊑ ★⇒★`.  The right takes `β-inst` (α′ := ★) and runs its
revealed instantiation to a value P; the value-level case 6
(`proof/LR/CaseBV6.agda`, `v6`) relates the left value to P at the
source closed at ★; the lemma at `c [ ★/0 ]ᶜ` (smaller, eager)
finishes.  No replay is needed.

**Statements.**

* The general right-alone induction deleted in 1afb0020 is restored
  (`proof/LR/CastInductionR.agda`, `CaseR*.agda`; imports renamed, no
  other change), and its two open fields are proved: `rowGenPairR`
  (`proof/LR/CaseRGenPair.agda`:877; case 7's `Main` without the left
  `∀ᶜ`, with right-only base cases `genFromBaseR`, `genToBaseR` and
  `VarIR-extG`, `VarIR-extGF`) and `rowInstR`
  (`proof/LR/CaseRInst.agda`:260; `CaseBClose.RightInst` without the
  left cast).
* `castLemmaR : CastLemmaR` (`proof/LR/CastInductionR.agda`:155) is
  closed: for every eager right cast c′, values related at the source
  derivation give the left value against `Vr ⟨ c′ ⟩` in `ℰ` at the
  target derivation, under the hypotheses `CastHypR`.
* The rule `⊑⟨⟩` of `proof/LR/CastPrecision.agda` is unchanged (still
  only `？(id ★ ↦ id ★)`); the general lemma is for the composite.

**The composite with upcast entries** (`proof/Compose/FactorDyn.agda`).
Example: `x : (∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ`, left value F, middle
`F ⟨ gen (X! ↦ ？X) ↦ id ℕ ⟩` (a value: the head `↦` is inert).  The
entry kind `up r c ec ic` of this section, whose cast the caller
supplied, is superseded by Section 21: the casts are computed from the
entry's derivation, and the copy is related by `castAtR` and `valInv∀`
as described here.

**Open: an upcast whose head is `inst`** (Section 22: the eta-expanded
copy is refuted).  `x : (∀X. X⇒X) ⊑ ★⇒★`, left
F: the only upcast is `F ⟨inst c⟩`, which is not a value; it takes
`β-inst` (allocating α′ := ★ in the middle store) and only then runs to
a value P.  Graduality's `𝒢` asks the middle's value in `storeR w`,
related in w itself, so no such copy fits the middle environment;
`castLemmaR` relates the pair only at the run's arrival world.
Candidate repairs (not attempted): the eta-expanded copy
`ƛy. (F ⟨inst c⟩) · y` (a value in w; needs a lemma from the
`rowInstR` argument), or a middle environment built after the copies'
allocations (the composite's w the arrival world).

## 20. Graduality over runtime stores (Milestone B, proved)

**Example.**  Store `β := 𝔹` (older), `α := ℕ` (newer):

```text
term₂ = (λx. true ↓ seal β 𝔹) ↑ (seal α ℕ ↦↑ unseal β 𝔹)    : ℕ ⇒ 𝔹
```

is related to itself by the graduality relation in the runtime world
`natW Σ₂`, at `reflᵖ (ℕ ⇒ 𝔹)`, in both directions and at every stage
(`rel₂`, `proof/LR/RuntimeExamples.agda`:97).  This is the mixed-name
conversion of Section 15 that the old conversion lemma did not cover;
`term₁ = (λx. 3 ↓ seal α ℕ) ↑ (id↓ (＇β) ↦↑ unseal α ℕ)` (`rel₁`, 85,
the freshness obstruction of Section 15) and Section 13's
`(λz. z) ↑ (seal α ℕ ↦↑ unseal α ℕ)` (`rel₀`, 111) are checked too;
`conv₁`, `conv₂` (62, 67) give the two conversions for any related
values.

**Statements.**

* `BoundI Σ w ηL ηR δ` (`proof/LR/ConvRT.agda`:135): every name Σ binds
  to R satisfies `SealB`: in every future world its leaf holds exactly of
  values sealed at the name whose payloads are related at `reflᵖ R` one
  stage down; and the right store binds the names as Σ does.  The
  property form (as Param's `BoundAt`, Section 17.1) makes extension
  (`BoundI-↑`, 166) and the binder of a `Λ` or `∀` conversion
  (`BoundI-lift`, 356) one lemma each.
* `convRT↑`, `convRT↓` (`proof/LR/ConvRT.agda`:554, 573): repair (R2)
  for graduality, by mutual induction on `Σ ⊢↑ c` / `Σ ⊢↓ c`:
  `unseal` reads the leaf (`unsealℰ`), `seal` writes it, `id` is one
  identity step, `↦` binds the argument's and the result's conversions,
  `∀` allocates on both sides and reveals the new names with the
  existing `revC` (`ConvI-newP` only at the freshly allocated name).
  `ConvI`/`FreshP` are never used at a pre-existing name, so the
  obstruction of Section 15 does not arise (risk 1 of Section 13.5 is
  resolved).
* `natW Σ` (`proof/LR/WorldRT.agda`:269): left and right store Σ, each
  name its own right partner, the tag of a name bound to A the entry
  `seals α [] [rseal α] (desc (reflᵖ A) env envR)`; `natFund` (413)
  gives `FundI`, `natBound` (380) gives `BoundI`, `natSeal` (209) is the
  general lemma that such an entry satisfies `SealB`.  A name bound by
  an enclosing `Λ` gets a placeholder entry that no typed conversion
  reads.
* `fundamentalRT` (`proof/LR/FundamentalRT.agda`:572): a term typed in
  `⟨ Δ , Σ , Γ ⟩` whose casts are eager (`Eagerᵗ`) satisfies
  `Σ ∣ Γ ⊨ᴿ M ⦂ A` (121: related to itself at the reflexive derivation,
  every direction, stage, `FundI` instance with `BoundI`, related
  closings).  The compatibility lemmas are re-indexed from precision to
  typing (`•` by `tyAppPair`, casts by `castAt`); `↑`, `↓` by
  `convRT`, and `blame`.  `closedRT` (590): the closed instance in
  `natW Σ`.  `BoundI-lifts` (608): at a store of lifts `BoundI` follows
  from `FundI`, so the source-shaped case is an instance.
* The composite: `LeftEnv Σ Γ V` (`proof/Compose/Factor.agda`:76) and
  `Good Σ` (`proof/Compose/FactorDyn.agda`:99) ask a value with eager
  casts typed in any runtime store Σ (`Plain` and source-shaped typing
  are no longer asked); `copy𝒢`/`copy𝒢K` use `fundamentalRT`, and the
  composites take `BoundI` as one more argument.  Example now covered:
  a left environment `x ↦ (λz. z) ↑ (seal α ℕ ↦↑ unseal α ℕ)` in the
  store `α := ℕ`.
* Moved for the dependency order: `diag`, `diag∋`, `reflᵖ` to
  `proof/LR/Precision.agda`; `reflCtx`, `refl∋`, `refl-lift` to
  `proof/LR/Semantic.agda`; `closeTyped` is the `liftsᵗ` instance of
  the new `closeTypedΣ` (`proof/LR/CompatBase.agda`).  `refl⊨`
  (`proof/Compose/Refl.agda`, Section 11) is no longer used by the
  composite; it is kept as the source-shaped statement of Section 11.

**What is open.**  Nothing in Milestone B.  In the composite: the
precision derivation `M ⊑ M′` is cast precision over source-shaped
terms, and an environment entry upcast by an `inst`-headed cast
(Section 19).

## 21. The copy computed from the derivation (G1, proved)

The composite takes any context `γ : PrecCtx (diag Δ)` whose entries
are not rooted at `∀⊑` (`Copyable γ`); there is no `Kind` any more.
The middle's copy of an entry `x : A ⊑ A′` is the left value V cast
along the entry's own derivation r.

**The upcast of a derivation** (`proof/Compose/Upcast.agda`).
`up h r : μ ⊢ A ∼ ⌊ Φ ⌋ B` (160) and `down h r : ν ⊢ ⌊ Φ ⌋ B ∼ A`
(213), for any `r : Φ ⊢ A ⊑ B` and any correspondence Φ, by mutual
recursion on r; `⌊ Φ ⌋ B` is B embedded into the left context.  The
environments send each left-only variable to `X∼★` (`UpEnv`, 43) or to
`★∼X` (`DownEnv`).  Into `★` from a type that is neither `★` nor a
variable, the upcast goes through a closed ground (`groundOf`, 138;
`upG`, 198) and injects there; the downcast projects first (`downG`,
252).  Both are eager (`eagerUp`, 309; `eagerDown`, 361).

```text
(∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ      up = gen (X! ↦ ？X) ↦ id ℕ
ℕ⇒ℕ ⊑ ★                     up = (？ℕ ↦ ℕ!) !
∀X. X⇒X ⊑ ★⇒★              up = inst (？X ↦ X!)
∀X. X⇒X ⊑ ★                 up = (inst (？X ↦ X!)) !   ground ★⇒★
```

**The copy** (`proof/Compose/FactorDyn.agda`, `copyTm`, 179), by the
root of r:

```text
root                        copy of V                    example
★⊑★, ι⊑ι, X⊑Y               V
⇒⊑⇒, ∀⊑∀, ι⊑★, ∀★⊑★         V ⟨ up r ⟩                   x : ℕ ⊑ ★: 3 ⟨ℕ!⟩
⇒⊑★, ∀⊑★                    V ⟨ upG r ⟩ ⟨ G! ⟩           x : ℕ⇒ℕ ⊑ ★:
                                                           F ⟨？ℕ ↦ ℕ!⟩ ⟨(★⇒★)!⟩
bot-elim, bot⊑★             (vacuous: no value has type ∀X.X, no-bot-value)
∀⊑                          excluded (Section 22)
```

In each non-vacuous row the copy is a value of the middle store: every
cast in it is headed by `↦`, `∀ᶜ` or the injection of a ground.

**Relatedness** (`Entry`, 198).  Reflexivity gives V against itself at
`reflᵖ A` (`refl𝒱`: `fundamentalRT`, `valInv∀`).  Each cast is then
one use of the general right cast alone at the `FundI` instance
(`castAtR`, Section 19) followed by value inversion (`valInv∀`, Section
12): `oneCast` (225) from `reflᵖ A` to r; `twoCasts` (240) through the
intermediate derivation `⇒⊑⇒ p q` (for `⇒⊑★ p q`) or `∀⊑∀ p′` (for
`∀⊑★ p`, with p's dead variable read as paired, `retarget★`, 120).
`at` (264) dispatches on the root; `copy𝒢` (422) assembles `𝒢`.

**The statement** (Section 23 states it over any correspondence).  For
`Φ = diag Δ`, `forward₃` and `backward₃` take `Copyable γ`, any
`d : diag Δ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p`, a left environment of values
with eager casts typed in a runtime store, a `FundI`/`BoundI` instance,
and parametricity's premises for the copies.  Covered beyond Section
19: the roots `⇒⊑★` (`x : ℕ⇒ℕ ⊑ ★`), `∀⊑★` (`x : ∀X. ℕ⇒ℕ ⊑ ★`),
`∀★⊑★`, `bot-elim`, `bot⊑★`, and every derivation below a covered root
(an inner `∀⊑` too: `x : (∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ`); the casts are
computed, not supplied.

## 22. A `∀⊑` root: the eta-expanded copy is refuted (G2, stopped)

**Counterexample** (`notes/EtaCopyCounterexample.agda`, checked by
running the elaborated programs).  The entry and the left value:

```text
x : ∀X. X ⇒ ★ ⇒ X  ⊑  ★ ⇒ ★ ⇒ ★                (root ∀⊑)
U = λa:★. λb:★. b a                            left value: U ⟨gen c⟩,
                                               c = X! ↦ id★ ↦ ？X
B₁(A) = λz:★. (λ_:A. z) (g 2 (λz₂:★. z))
left    (λg:ℕ⇒★⇒ℕ. g 1 B₁(ℕ)) (x [ℕ])          returns 1
middle  (λg:★⇒★⇒★. g 1 B₁(★)) x,
        x ↦ λy. (x ⟨inst c′⟩) y   (eta copy)    blames
middle  same, x ↦ the value x ⟨inst c′⟩ ran to  returns
```

* Left: `x [ℕ]` allocates one name β, and g is called twice, the second
  call inside the first call's callback.  The first call tags its
  argument 1 at β (`X!` in c); the second call's callback returns that
  tagged value, and the second call untags it at β (`？X`): it succeeds,
  and the left returns 1 (`left-returns`, `left-value`).
* Middle with the eta copy: each call runs `x ⟨inst c′⟩` again, so the
  first call tags at γ₁ and the second untags at γ₂ ≠ γ₁: tag mismatch,
  blame (`middle-blames`).
* So the eta copy is not related to the left value: if it were, `copy𝒢`
  would hold and graduality (`open-forward`'s `midRun`) would make the
  middle return.  The same holds for any copy that instantiates at each
  use; one left instantiation is shared by all uses.
* Middle with the copy instantiated once, before the program runs
  (`x ↦ P` where `x ⟨inst c′⟩ —↠ P`, allocating α, γ in the middle
  store): returns (`once-returns`).

**Paper check of the brief's corner cases.**  Under `∀⊑` the body's
target is never a base type or a variable: `A ⊑ ι` forces `A = ι`,
against `X ∈ A`; `A ⊑ Y` forces A to be a variable, against `NonVar A`.
After a `∀Y` prefix (`∀⊑∀`) the inner target can be `★` at a variable
body, and that case is not vacuous: `x : ∀X. ∀Y. X ⊑ ∀Y. ★` has the
value `(Λ 3⟨ℕ!⟩) ⟨gen (∀ᶜ (？X))⟩` (every full instantiation of it
blames).  These are moot once the eta copy is refuted.

**What would cover `∀⊑` roots** (not attempted; a change of the
composite's statement).  The copy instantiated once is the value P the
upcast `V ⟨inst c′⟩` runs to, which lives in a middle store extended by
the run's allocations.  `castAtR` (Section 19, through `rowInstR`)
already relates V to `V ⟨inst c′⟩` by `ℰ`; its value clause gives
`𝒱 r V P` in the run's arrival world.  The composite would then:

* build the middle store and world by running each `∀⊑` entry's upcast
  in turn (determinism fixes P, the store changes and the arrival world
  at every stage: `det-value-run`, `Steps-func`);
* move the earlier entries' relations to the later world (`𝒱-mono`)
  and `FundI`/`BoundI` along it;
* state `forward₃`/`backward₃` at that world, with σM over its store,
  so parametricity's premises are about the copies there.

## 23. Any correspondence (G3)

**Example.**  One left-only variable X (`Φ = only (diag 0)`: left
context `X`, right context empty), as in the body of a left-only `Λ`
(source syntax; the cast-calculus terms are their elaborations):

```text
x : ℕ⇒ℕ ⊑ ★   ⊢   λz:X. x 3  ⊑  λz:★. x 3        (covered)
left    x ↦ λn. n + 1
middle  x ↦ (λn. n + 1) ⟨？ℕ ↦ ℕ!⟩ ⟨(★⇒★)!⟩

y : X⇒X ⊑ ★⇒★ ⊢   y        ⊑  y                 (open: the left type
left    y ↦ λz. z                                   mentions X)
```

**What each kind of variable of Φ means for the composite.**

* `pair`: as before; the middle has the partner.
* `gonly`: cannot appear.  `FundI` requires that no right variable is
  an orphan (`noOrphan`), and `gonly Φ` always has one (`orph-here`),
  so no `FundI (gonly Φ)` instance exists and the composite is
  vacuous there.  No precision rule binds it; it belongs to the cast
  lemma.
* `dead`: no precision rule relates a dead variable (`X⊑Y` needs a
  pair, `X⊑★` a left-only one), so it occurs in no type of γ, of M's
  derivation, or of the entries.  Only a left environment value's code
  could mention its store name; the covered case excludes that.
* `only`: occurs in M and may occur in the entries' left types
  (`y : X⇒X ⊑ ★⇒★` above).

**What changes.**  `FundI Φ` is already general (left-only variables
tagged `(nothing , entry)`).  `BoundI` and graduality's runtime
reflexivity (`fundamentalRT`) are stated for the reflexive
correspondence; they are used at the restriction of the instance to
Φ's paired variables (`restrictI`, `restrictF`,
`proof/Compose/Restrict.agda`:196, 208).  Parametricity's side
(`Paired`, `ρᴺ`, `PC.𝒢`) is over the middle context Δ′ only: no
change.

**Proved: left environments over the paired variables**
(`proof/Compose/FactorDyn.agda`).  Each entry carries a value over Δ′
whose type the entry's left type embeds (`LeftVal`, 300; `LeftEnv`,
311): `leftTy ≡ embed Φ A₀`.  The left closing is through the
embedding, `close (ηL ∘↪ embedᶜ Φ)`.

* `unembed` (`Restrict.agda`:185, by `unren`, 114): a derivation
  `Φ ⊢ embed A₀ ⊑ B` gives `diag Δ′ ⊢ A₀ ⊑ B` (the entry's root is
  kept).  The copy is Section 21's at that derivation (`base`, 319;
  `copyAt`, 331).
* Relatedness at the paired variables by Section 21's `Entry` at the
  restricted instance, then back to Φ by `𝒱-ren` along the embedding
  (`embedR`, `Restrict.agda`:188) and uniqueness of precision
  (`𝒱back`, 383; `notOnlyBack`, 371 for the root).
* `forward₃` (446), `backward₃` (459): any Φ, any
  `d : Φ ∣ γ ⊢ M ⊑ M′`, `Copyable γ`, a `LeftEnv`, `FundI Φ`, and
  `BoundI` at the restricted instance.  For `Φ = diag Δ` the entries'
  `ty₀` is the left type itself (`⌊diag⌋`).

**Open: entries that mention a left-only variable.**  `y : X ⊑ ★` with
left value `W ↓ seal α R` (α the store name of X), or
`y : X⇒ℕ ⊑ ★⇒ℕ` with `λz. (z ↑ unseal α ℕ) + 1`.  The middle copy is a
term over Δ′, so it must erase α: the copy of `W ↓ seal α R` is the
copy of W at `R ⊑ ★`, and the copy of `λz. (z ↑ unseal α ℕ) + 1` is
`λz. (z ⟨？ℕ⟩) + 1`.  Relating them needs

* a fixed reading of α's leaf: `FundI` only says its tag is
  `(nothing , ent X)`, for an arbitrary entry; a hypothesis like
  `BoundI`'s `SealB` for left-only names ("sealed at α, the payload
  related at `R ⊑ ★`"), and
* an erasure counterpart of `fundamentalRT`: every typed left value
  related to its α-erasure at the derivation `A ⊑ A[★/X]`, with
  compatibility lemmas for `seal α`/`unseal α` against casts at `★`.

Neither is in the development; no counterexample was found.  The same
erasure, at source-shaped (Plain) values, would also give `∀⊑` roots a
copy with no allocation (Section 22's `U ⟨gen c⟩` copied as `U` with
identity casts: in `notes/EtaCopyCounterexample.agda`'s program the
middle with `x ↦ U` returns, as with the once-instantiated copy,
`erased-returns`), through the rules `Λ⊑`
and `⟨⟩⊑⟨⟩` of cast precision and the fundamental lemma at Φ.
