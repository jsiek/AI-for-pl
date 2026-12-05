# Which cast-lemma rows do compiled programs reach?

Question: the fundamental lemma uses the cast lemma at the casts of
compiled programs (`compileᴱ`, `LR/Elaborate.agda`) and, through the
lemma's own recursion, at casts that reduction creates from them.  Do
the four open shapes of `notes/logrel-dgg.md` arise there?

Checked in Agda: `proof/LR/ReachProbe.agda` (not in `All.agda`).  For
each row it type-checks two source programs, proves them related by
source term precision, compiles both with `compileᴱ`, reads the
argument casts off the compiled terms by `refl`, and runs them.

| row | arises? | why |
|---|---|---|
| 1. `∀instOnly` into `∀⊑∀` | yes, statically | program pair p3 below |
| 2. `genInstPair` | yes, statically | program pair p4 below |
| 3. right-alone `inst` | no | the only right-alone cast is `？(id ★ ↦ id ★)` |
| 4. right-alone `gen` | no | same |

## Row 1: left `∀ᶜ (inst …)` against right `inst (gen …)`

Types: `∀XWW = ∀X.∀W.X→W→W`, `∀★YY = ∀Y.★→Y→Y`,
`∀Z★★ = ∀Z.Z→★→★`.  `h T = (λf:T. f) (λy:★. λw:★. w)` is a value of
type T (a `gen` proxy; see "No `Λ` needed" below).

    left  (p3L):  (λf:∀Z★★. f[ℕ] 3 true) (h ∀XWW)
    right (p3R):  (λf:∀Z★★. f[ℕ] 3 true) (h ∀★YY)

* Source precision: the arguments at `∀XWW ⊑ ∀★YY`, which is
  `∀⊑ (∀⊑∀ (⇒⊑⇒ X⊑★ (⇒⊑⇒ W⊑Y W⊑Y)))` (X left-only); the parameter at
  `∀Z★★ ⊑ ∀Z★★`, `∀⊑∀`.  So the elaborated `⟨⟩⊑⟨⟩` has source `∀⊑`
  and target `∀⊑∀`.
* Compiled argument casts (`p3L-cast`, `p3R-cast`):
  * left `∀ᶜ (inst (id X ↦ (？W ↦ W!))) : ∀XWW ∼ ∀Z★★`
  * right `inst (gen ((Z!) ↦ (？Y ↦ Y!))) : ∀★YY ∼ ∀Z★★`
* Both programs return (`p3L-runs`, `p3R-runs`).
* The notes' exact example (`∀ᶜ (inst (id X ↦ W!))` against
  `inst (gen ((Z!) ↦ (Y!)))`) is p1, with `∀X.∀W.X→W` and `∀Y.★→Y`;
  the casts come out exactly as in the notes, but no value of those
  types returns, so both runs blame (`p1L-runs`, `p1R-runs`).

## Row 2: left `gen (∀ᶜ …)` against right `inst (gen …)`

    left  (p4L):  (λf:∀XWW. f[ℕ][𝔹] 3 true) (h ∀★YY)
    right (p4R):  (λf:∀Z★★. f[ℕ] 3 true)    (h ∀★YY)

* Source precision: the arguments at `∀★YY ⊑ ∀★YY` (`∀⊑∀`); the
  parameters at `∀XWW ⊑ ∀Z★★`, which is
  `∀⊑∀ (∀⊑ (⇒⊑⇒ X⊑Z (⇒⊑⇒ W⊑★ W⊑★)))` (X paired with Z, W left-only).
* Compiled argument casts:
  * left `gen (∀ᶜ ((X!) ↦ (id W ↦ id W))) : ∀★YY ∼ ∀XWW` (`p4L-cast`)
  * right the same `inst (gen …)` as row 1.
* Both return `true` (`p4L-runs`, `p4R-runs`).  The notes' exact
  example is p2 (both runs blame, as in p1).

## Rows 3 and 4: the right cast alone

Example (row 3): left `Λ ƛ x`, right `(Λ ƛ y)⟨inst ((？Y) ↦ (Y!))⟩`.
For this to be elaborated, `⊑⟨⟩` would have to wrap a right term in an
`inst`.  It never does: `⊑⟨⟩` is used once in
`proof/LR/Elaboration.agda` (`case-·★`), for source rule `·⊑·★ᴳ`, where
the left operator has a function type and the right operator has `★`:

    left   f 3     elaborates to  f · (3⟨c⟩)
    right  g 3     elaborates to  (g⟨？(id ★ ↦ id ★)⟩) · (3⟨d⟩)

The operator cast `dynamic-function-cast = ？(id ★ ↦ id ★) : ★ ∼ ★→★`
is the only cast the compiler inserts on the less precise side alone;
the argument casts are two-sided (`⟨⟩⊑⟨⟩`).  The source rules `Λ⊑ᴳ`
and `[]⊑ᴳ` insert no cast.

So the right-alone lemma (`castLemmaR`) is needed only at that cast,
from `A→B ⊑ ★` (`⇒⊑★`) to `A→B ⊑ ★→★` (`⇒⊑⇒`).  Its recursion moves
to subcasts only (`id ★ ↦ id ★`, then `id ★`; no type variables, so
`subst∼` changes nothing), and the two-sided lemma never calls
`castLemmaR` (only the `CaseR*` files mention it).  So no `inst` and
no `gen` is ever a right-alone cast: rows 3 and 4 do not arise.

Invariant: every `⊑⟨⟩` in an elaborated derivation has
`c′ = ？(id ★ ↦ id ★)`, at `C′ = ★`, `A′ = ★→★`.  It is also forced
by the types alone: the only eager cast `★ ∼ ★→★` is that one (a cast
`★ ∼ ★` is `id ★`; no other ground has a cast into `★→★`).

## What elaborated casts look like

* Every inserted cast is `eager (symᶜ e)`, where `e : A ∼ B` (A the
  expected type, B the actual one) comes from `consistent?`, that is
  `lower-bounds-consistentᵐ` on `lower?`'s common lower bound D with
  `D ⊑ A` and `D ⊑ B` (`proof/ImprecisionConsistency.agda`).  Each
  node of the cast is fixed by the heads of the two derivations at
  that position:

  | D ⊑ A | D ⊑ B | node of `A ∼ B` |
  |---|---|---|
  | `∀⊑∀` | `∀⊑∀` | `∀ᶜ` |
  | `∀⊑∀` | `∀⊑` | `inst` (or a factor into `★`) |
  | `∀⊑` | `∀⊑∀` | `gen` (or a factor from `★`) |
  | `∀⊑` | `∀⊑` | none: closed at `★` (`c [★]ᶜ`) |
  | `⇒⊑⇒` | `⇒⊑⇒` / `⇒⊑★` | `↦` / `(… ↦ …)!` |
  | `X⊑X` | `X⊑★` | `X!` (X bound by an enclosing `inst`/`gen`) |

  `symᶜ` swaps `inst` and `gen`, and `eager` turns a `gen` directly
  over an `inst` into `inst (gen …)`.  So any nesting of `∀ᶜ`, `inst`
  and `gen` that follows D's quantifier prefix is emitted: in
  particular `inst (gen …)` (row 1's and 2's right cast: D is
  `∀Z.∀Y.Z→Y→Y` up to the order of the binders, Z kept by `∀Z★★`
  only, Y by `∀★YY` only) and `gen (∀ᶜ …)` (row 2's left).
* Invariants of compiled casts: `Eager` (no `gen` directly over
  `inst`); tags and projections `X!`, `？X` only at variables bound by
  an enclosing `inst` or `gen` (modes `X∼★`, `★∼X`), never at a
  source type variable.  Example: `consistent? ★ X` is `nothing` (a
  source type variable is not consistent with `★`).
* No `Λ` needed: for the same reason a source `Λ` cannot build a value
  of `∀X.∀W.X→W→W` from `★`; the probe passes `λy:★. λw:★. w` at that
  type instead, which elaboration wraps in `gen (gen …)`.
* Reduction: the cast lemma's recursion visits subcasts (domains read
  flipped), `inst` bodies closed at `★` (`c [★/0]ᶜ`), and bodies under
  `subst∼` by store variables.  For rows 1 and 2 this does not matter,
  since they already occur statically; for rows 3 and 4 the only
  starting cast has no variables and no `∀`, so nothing new appears.

## Cost of narrowing

* Rows 1 and 2: no narrowing is possible; they are reached by compiled,
  terminating programs, so the fields `∀instOnly` and `genInstPair`
  must be proved (or the relation changed, as the replay obstacle in
  `notes/logrel-dgg.md` says).
* Rows 3 and 4: small.
  * Fix the right-alone cast in the syntax: `Eᴱ-·★` in
    `LR/Elaborate.agda` takes `dynamic-function-cast` instead of any
    eager `c : ★ ∼ ★→★` (`compileᴱ-elab` already passes it), and
    `⊑⟨⟩` in `LR/CastPrecision.agda` takes a right term at `★` and
    produces `M′ ⟨ ？(id ★ ↦ id ★) ⟩` at `★→★`.  The changes in
    `proof/LR/Elaboration.agda` are in `View-app`'s `v-·★` and
    `case-·★` (a few lines each).  Estimate: under 40 changed lines.
  * The fundamental lemma's `⊑⟨⟩` case then needs `castLemmaR` only
    at that cast.  The rows it reaches are `？` at the closed ground
    `★→★` (`projR`), `↦` from `⇒⊑⇒` to `⇒⊑⇒` (`caseFunR`) and `id ★`
    (`caseIdStarR`), all proved.  What is missing is the knot: a
    version of `castLemmaR`'s induction restricted to these three
    casts, so that it does not take `RowsR`.  Then `rowInstR` and
    `rowGenPairR` are no longer needed.  Estimate: one small file
    (tens of lines) plus the syntax change above; the right-alone
    `inst`, `gen` and `∀ᶜ` rows become dead code that could be
    deleted (not checked in detail).
