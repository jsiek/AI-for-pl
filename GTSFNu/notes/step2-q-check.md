# Step 2, finding F3: option Q (paper check)

> Written for an earlier form of the relation, with `seals`, `desc`,
> `rseal` and the guard `G` (`proof/LR` at commit `fa4717d7`).  The
> current form is in [overview.md](overview.md), Section 10.

Status: done on paper (2026-12-18).  Nothing here is machine-checked.
Each claim is marked **[hand]** (checked by hand against the rules and
the definitions in `proof/LR/{Precision,Desc,World,Relation}.agda` on
`gtsfnu-step-2`) or **[sketch]** (the shape of a proof, not a proof).

Sources: F1-F3 and the design's local choices (now in
[overview.md](overview.md), Section 10),
[step2-f3-check.md](step2-f3-check.md) (option P, pairs 1-9),
[step2-f2-options.md](step2-f2-options.md) (fix A+, P1, C1),
[step2-paper-check.md](step2-paper-check.md), Step 2, "Later" and
Decisions in [plan.md](plan.md), "Replay: the right may allocate first"
in [overview.md](overview.md); the Agda of `proof/LR/Precision`,
`Desc`, `World`, `Relation`, `Replay`, `CastLemma` (`CastHyp`, `VarI`),
`CastInduction`, `F3Rows`, `Case6`, `Case6Ob`, `Case6Var`, `Case7`,
`CaseInstInst`, `Positions`, `PrecisionImp`, `PrecisionUnique`.


## Verdict

**No counterexample.**  Q holds on every check below: F3's pairs 1
and 2, the three chain shapes, F2's P1 and C1, the generalized rows,
termination, monotonicity, the replay cases, the fundamental lemma.

The one thing Q does not do is remove replay: the lemma that produces
the new clause (L below) reads the hypothesis's pair clause at a world
in which the right's `β₁` is new while later right names exist, and
that is a reserved name.  What Q does is make the fact between two
binder levels a `𝒱` fact, so that the cast lemma's own induction on
cast size peels the levels one at a time, in any order, with the rows
it already has.  P-general must instead redo that induction inside the
two rows, under an invariant that is not a `𝒱` fact and is not yet
written.

Recommendation: **Q**, introduced in two stages (case 6 first, as a
refactoring that the existing development checks; then the rows).


## The example: pair 1, the fact P cannot state

Pair 1 of the F3 check (`∀instOnly`):

    K   =  ΛX. ΛZ. λx:X. λz:Z. x         : ∀X.∀Z. X→Z→X
    K′  =  ΛY. λx:★. λy:Y. x              : ∀Y. ★→Y→★

    left cast   ∀X. ν̅Z. (id_X → Z♯ → id_X)    source ∀⊑ (∀⊑∀ q′)
    right cast  ν̅Y. νY′. (Y′! → Y♯ → ？Y′)     target ∀⊑∀ r₁

The right's cast runs at once (F3 check, pair 1):

    K′ ⟨ν̅Y. …⟩  —→  νβ:=★. K′ β ⟨…⟩  —→[β₁:=★]  (K′ β₁) ⟨νY′. (Y′! → β₁♯ → ？Y′)⟩
                —→  U = P ⟨νY′. (Y′! → β₁♯ → ？Y′)⟩,    P = λx. λy. x  :  ★ → β₁ → ★

After this run the natural intermediate fact is

    K  ⊑  P    at   ∀X.∀Z. X→Z→X  ⊑  ★→Y→★,   with Y read as β₁

X is left-only (against `★`); Z is bound by a left `∀`, and every
left instantiation of Z is against right values sealed by `β₁`, a name
that already exists.  Step 2 cannot state this: no `Corr` has a right
variable that no right `∀` binds, and the left-only clause's entries
have right type `★` (`OnlyEntry`).  So option P went around it, down to
the innermost bodies, which is what needs the inner induction (F3,
"The rows' other shapes").

Q adds exactly what the fact needs: a right variable Y bound to an
existing name (`rvar`), and a left `∀` whose variable is linked to it
(`link`, rule `∀⊑ᴸ`, clause `allLink`).  The fact is then
`𝒱 (∀⊑ (∀⊑ᴸ q″)) K P`, and the rest is the cast lemma's induction
hypothesis at the whole left cast against the right's `ν̅` body:

    left ∀ᶜ (ν̅Z. …)  against  right νY′. …     (∀⊑ (∀⊑ᴸ q″) to ∀⊑∀ r₁)   case 7
    left ν̅Z. …       against  right Y′! → Y♯ → ？Y′                       link row (new)
    left id_X, Z♯    against  Y′!, β₁♯, ？Y′                               variable rows

Each line is the induction hypothesis of the line above it, at a
smaller pair of casts.  **[hand for the derivations, entries and tags
below; sketch for the lemmas]**


## Definition of Q

### Correspondences

Two constructors and the memberships they need (Agda-like; implicit
arguments omitted):

```agda
data Corr : TyCtx → TyCtx → Set where
  []    : Corr 0 0
  pair  : Corr Δ Δ′ → Corr (suc Δ) (suc Δ′)
  only  : Corr Δ Δ′ → Corr (suc Δ) Δ′
  dead  : Corr Δ Δ′ → Corr (suc Δ) Δ′
  gonly : Corr Δ Δ′ → Corr (suc Δ) (suc Δ′)
  -- Q: a right variable bound to a right name that already exists
  rvar  : Corr Δ Δ′ → Corr Δ (suc Δ′)
  -- Q: a left variable linked to the existing right variable Y
  link  : TyVar Δ′ → Corr Δ Δ′ → Corr (suc Δ) Δ′

-- `_∋_↔_` gains: a linked variable is read as paired with Y
  ↔-link-here : link Y Φ ∋ zero ↔ Y
  ↔-link      : Φ ∋ X ↔ Y → link Y′ Φ ∋ suc X ↔ Y
  ↔-rvar      : Φ ∋ X ↔ Y → rvar Φ ∋ X ↔ suc Y

-- `_∋_only` gains
  only-link : Φ ∋ X only → link Y Φ ∋ suc X only
  only-rvar : Φ ∋ X only → rvar Φ ∋ X only

-- the right variables a left `∀` may link to
data _∋_rv : Corr Δ Δ′ → TyVar Δ′ → Set where
  rv-here  : rvar Φ ∋ zero rv
  rv-rvar  : Φ ∋ Y rv → rvar Φ ∋ suc Y rv
  rv-pair  : Φ ∋ Y rv → pair Φ ∋ suc Y rv
  rv-gonly : Φ ∋ Y rv → gonly Φ ∋ suc Y rv
  rv-only  : Φ ∋ Y rv → only Φ ∋ Y rv
  rv-dead  : Φ ∋ Y rv → dead Φ ∋ Y rv
  rv-link  : Φ ∋ Y rv → link Y′ Φ ∋ Y rv
```

The orphan membership (`_∋_orphan`) gains `orph-rvar`, `orph-link`
(an `rvar` is not an orphan: it may be linked).  Example: pair 1's
converted source lives under `rvar Φ`, its body under
`link zero (only (rvar Φ))`, where `only (rvar Φ) ∋ zero rv` is
`rv-only rv-here`.

Links are not required to be unique: two left binders could be linked
to one Y.  Every link Q produces comes from one `∀⊑∀`, so the
derivations the proof meets have at most one link per Y on a path; no
lemma below needs uniqueness of links (the precision uniqueness lemma
is the one place that could, see "Precision uniqueness").

### The precision rule

```agda
  ∀⊑ᴸ : ∀ {A B Y}
    → Φ ∋ Y rv → NonVar A → zero ∈ᵗ A
    → link Y Φ ⊢ A ⊑ B
      --------------------
    → Φ ⊢ `∀ A ⊑ B
```

It is `∀⊑` with the bound variable linked to Y instead of compared
with `★`.  Since `zero ∈ᵗ A` and a linked variable is only ever
`X⊑Y`, Y occurs in B, so B is neither `★` nor a variable: the rule
never sits under the guard `G` (which is for right type `★`).
**[hand]**

Example (pair 1): the source and the converted source.

    ∀⊑ (∀⊑∀ (X⊑★ ⇒ (X⊑Y ↔-here ⇒ X⊑★)))   : Φ      ⊢ ∀X.∀Z.X→Z→X ⊑ ∀Y.★→Y→★
    ∀⊑ (∀⊑ᴸ (rv-only rv-here)
          (X⊑★ ⇒ (X⊑Y ↔-link-here ⇒ X⊑★))) : rvar Φ ⊢ ∀X.∀Z.X→Z→X ⊑ ★→Y→★

The body of `∀⊑∀` (under `pair Ψ`) and the body of `∀⊑ᴸ` at the
newest `rvar` (under `link zero (rvar Ψ)`) are the same derivation up
to the correspondence isomorphism `pair Ψ ≅ link zero (rvar Ψ)`, which
is the identity on variables: `renᵖ` along it (`PrecisionSubst`,
as `toGonly` is used now).  **[hand]**

### The relation's clause

```agda
-- a new left name linked to the existing right name β; its entry is
-- sealed outermost by β on the right, with representation ★ (every
-- name an rvar is bound to was allocated by a ν̅, at ★)
record NewLink (w : World) (T : Ty (ΔR w)) : Set where
  field
    βᴸ      : TyVar (ΔR w)
    isName  : T ≡ ＇ βᴸ
    entryᴸ  : Entry (suc (ΔL w)) (ΔR w)
    link-ok : PairEntry βᴸ ★ entryᴸ

-- the world with a new left name tagged t (onlyW without NewOnly)
leftW : (w : World) → Tag (suc (ΔL w)) (ΔR w) → World

𝒱 d n (∀⊑ᴸ {Y = Y} y Anv z p) w δ Vl Vr = allLink d n Y p w δ Vl Vr
Gᵇ d (suc k) (∀⊑ᴸ y Anv z p) w δ Vl Vr = ⊥       -- coverage only

allLink d n Y p w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
    (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
  → Σ[ t ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t)
      (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
        (extOnlyI (＇ zero) (entryᴸ nl) ((δ ↑ᴵ e) ↑ᴼ′) ↑ᴵ e′))
      (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)
```

`allLink` is `allOnly` with `NewLink w′ (δr … Y)` in place of
`NewOnly w′`; the two can be one definition over the entry condition
(a local choice).  How the other clauses read it:

* `𝒱` at `X⊑Y` with X linked is `entry` at X's leaf, the link entry,
  as for a paired X: no new clause.  Example (pair 1): Z's leaf is
  `seals γ₁ [] [rseal β₁] (★⊑★)`; an argument `l ⟨γ₁♯⟩` against
  `r ⟨β₁♯⟩` is read by `IsSeal γ₁ ★`, `peelW (rseal β₁)`, then
  `★⊑★` at `l`, `r`.  **[hand]**
* `★`: unchanged.  A linked variable is never `X⊑★`.  **[hand]**
* Tags under A+: `allLink`'s producer chooses the new left name's tag,
  as for every `∀` clause.  **[hand]**
* `δr` already maps right variables to any right types, so reading Y
  as `＇β₁` needs no change to `Interp`; `extOnlyI` and `↑ᴼ` serve the link
  clause.  **[hand]**

### Worlds and monotonicity

`NewLink` asks nothing of the store, so it is renamed along an
extension like an entry (`isName` renames to `＇ (ρR β)`).  `leftW` is
`onlyW` without its `NewOnly` argument, and `leftW⊒ w t` is the proof
`onlyW⊒` has now.  Monotonicity of `allLink` is `⊒-trans` with the
interpretation equivalence `δ ↑ᴵ e ↑ᴵ e′ ≈ δ ↑ᴵ (e′ ∘ e)` (which reads
the same `δr … Y`), and downward closure is `𝒱≤-cast`, as for
`allOnly`.  **[hand]**

### How the cast lemma produces the clause: lemma L

Example first (pair 1): from the hypothesis `𝒱 (∀⊑ (∀⊑∀ q′)) K K′`
at the cast's world w and the right's run `K′ β₁ —→ P` from the store
`[w, β₁:=★]`, L gives `𝒱 (∀⊑ (∀⊑ᴸ q″)) K P` at the run's arrival
world w₁, with Y read as `β₁`.  At a clause of the goal (a future G′
of w₁, a new left name α, then a new left name γ linked to `β₁`):

1. Read the hypothesis at R′, the replay world of G′ over w's store
   (`replay-⊒`): G′'s left store, scope and tags, w's right store,
   `β₁` and every later right name reserved.  Its left-only clause at
   α gives the tag t and `ℰ (K α) K′`; the goal's tag is t (A+).
2. The left runs, `K α —→ ΛZ. …`, at R′; the right does not move.  The
   arrival A is again a replay world (store w's, `β₁` reserved) of the
   corresponding real world.
3. At A, the pair clause of `∀⊑∀ q′`, at the new pair (γ, `β₁`), `β₁`
   taken from the reservation (`take`, Case 6's `takeAny`), entry the
   goal's link entry (it is a `PairEntry β₁ ★`, as `NewPair` asks
   with `Ar = ★`).  It gives t_γ and `ℰ ((ΛZ. …) γ) (K′ β₁)`.
4. The right re-runs `K′ β₁ —→ P` from the same store, so by
   determinism it arrives at the program's P (`replay-arrive`); the
   arrival releases into the real world (`release`, `𝒱-release`).
   The goal's tag of γ is t_γ.

That is case 6's skeleton and core (`Case6.Skeleton`, `Assemble`,
`ℰ-replay≺ᵛ`, `ℰ-replay≻ᵛ`) without its induction hypothesis, iterated
under the left binders above Y's partner.  The statement:

```agda
-- where Y's partner sits: under left-only and linked binders only
-- (a right `∀` at the head is matched by `∀⊑∀`, or by a left binder
-- that does not consume it)
data Path : Φ ⊢ A ⊑ `∀ B → Set where
  here       : Path (∀⊑∀ q)
  under-only : Path q → Path (∀⊑ a z q)
  under-link : Path q → Path (∀⊑ᴸ y a z q)

linkAt : {p : Φ ⊢ A ⊑ `∀ B} → Path p → rvar Φ ⊢ A ⊑ B
--   here ↦ ∀⊑ᴸ rv-here (renᵖ pair≅link q); the prefix renamed by rvar

-- L: R is a replay world of G over the store S, with β₁ the oldest
-- reserved name and the run Vr • —→^K [χs] P from S, β₁ := ★, whose
-- allocations are G's next store names
L : Path p → ReplayOf R G S β₁ χs → (Vr • —→^K [χs] P)
  → 𝒱 d (n + Kᵈ) p R δ Vl Vr
  → 𝒱 d n (linkAt π) G (δ with Y ↦ ＇ β₁) Vl P     -- Kᵈ = K in ≻, 0 in ≺
```

Its proof is an induction on the path.  Every step's invariant is a
`𝒱` fact at a replay world: `here` is steps 3-4; `under-only` and
`under-link` are steps 1-2 (the hypothesis's left-only or link clause
at R′, the left's run, then L at the arrival).  A link in the prefix
names a right name older than `β₁` (an earlier conversion), which is
in S, so the hypothesis's `NewLink` at R′ is the goal's.  **[sketch;
each step by analogy with case 6, which composes the same lemmas]**

The stage: in `≻` the replay counts the right's K steps once more, so
the hypothesis is read at `n + K` (as `RStage`); in `≺` nothing
changes.  **[hand]**

### The one row for a right `ν̅`

With L, every row whose right cast is `inst c′` (embedded `ν̅Y. c′`)
is one row, whatever the left cast cl is:

    rightInst :  Below (castSize cl + castSize (inst c′))
              →  CaseAt cl (inst c′) p r          (p's right type ∀Y.B)

1. The right runs `Vr ⟨ν̅Y. c′⟩ —→ νβ:=★. … —→[β₁:=★] (Vr β₁) ⟨c′⟩
   —↠ P ⟨c′⟩` (case 6's `Skeleton`).  **[hand: existing]**
2. p has a `Path` to Y's partner: p's right type is `∀Y.B`, so its
   head is `∀⊑∀`, `∀⊑`, `∀⊑ᴸ` or `bot-elim`; `bot-elim`'s right type
   is `∀★`, which a `ν̅` cannot have (its body contains Y).  **[hand]**
3. L gives `𝒱 (linkAt π) Vl P` (and `𝒱ᵀ`: P is typed by preservation).
4. The induction hypothesis at cl against c′ (size smaller by one),
   source `linkAt π` under `rvar Φs`, target r weakened to `rvar Φt`
   (Y occurs nowhere in r's types), with `σR Y = β₁` and Y sealed in
   `eR`; read back at r by `𝒱-ren`, as case 6 does with `toGonly`.
   **[sketch]**

This row replaces case 6 (`case6R`), `∀instOnlyO`, `caseGenInstO`,
both F3 rows, and optionally `caseInstInst`; see "What Q makes
redundant".

### The new rows: a source `∀⊑ᴸ`

After step 4 the induction hypothesis meets sources whose head is
`∀⊑ᴸ`.  Each such row is the `∀⊑`-source row with the link clause
read where the left-only clause was, and the link entry
(`rseal β` outermost) where the left-only entry was:

| left | right | target | row under Q | twin it copies |
|---|---|---|---|---|
| `∀ᶜ c` | `↦`, `∀ᶜ` (value casts) | `∀⊑` | `linkToOnly` | case 6's second half (`Case6.Assemble` after the hypothesis), `caseAllFun`, `caseAllOnly` |
| `∀ᶜ c` | `gen` | `∀⊑` | `case7o` with a link source | `case7o` |
| `∀ᶜ c` | `gen`, `∀ᶜ` | `∀⊑∀` | impossible: Z's positions hold Y in the source and Y′ in the target, and no cast maps one variable to another (`nonstar-nonvar-to-var-impossible`) | `crossOP`, `genAllPair` |
| `∀ᶜ c` | `c′ !` | into `★` | `bangO⇒`, `bangO∀` with a link source | the same |
| `inst c` | any | any | `caseInstLink`: the left allocates γ₁ := ★, the link clause at γ₁ with entry `seals γ₁ [] [rseal β₁] (★⊑★)` | `caseInstOnly` (case 4), with `caseInstInst`'s sealed rows |
| `gen c` | any | any | the existing rows (`caseGenVal`, `caseGenGen`) take the source whole | — |

The variable rows need no new field: `VarI` reads a linked variable
through `↔`, so a link-to-only variable is `genTo`/`genFrom` with the
right's cast at Y a seal (`eR` sealed at Y), which is what
`Case6Var.genToNew`, `genFromNew` prove now.  `VarI-ext` gains a link
version (one more left variable linked to Y), by analogy with
`VarI-ext` (left-only) and its pair version.  **[sketch]**


## Checks

### F3 pair 1 (`∀instOnly`)

Programs and runs as in the F3 check: both reach `3` **[hand]**.
Under Q (route in "The example"):

* rightInst, step 1: `β₁ := ★`, U as above.  **[hand]**
* L at the path `under-only here`: `𝒱 (∀⊑ (∀⊑ᴸ q″)) K P`.  At the
  goal's names (α left-only, γ linked to `β₁`), the hypothesis's pair
  clause is read at (γ, `β₁` taken); in this program `K′ β₁`
  allocates nothing, so the replay is one `β-Λ•` step.  **[hand for
  the names and entries, sketch for L]**
* Induction hypothesis at `∀ᶜ (ν̅Z. …)` against `νY′. d`, from
  `∀⊑ (∀⊑ᴸ q″)` to `∀⊑∀ r₁` (weakened): case 7 as it is; its
  hypothesis at `ν̅Z. c₂` against d, source `∀⊑ᴸ q″` under
  `gonly (rvar Φ)`, target `X→★→X ⊑ Y′→★→Y′`.  **[hand]**
* `caseInstLink`: the left's `ν̅Z` allocates `γ₁ := ★`; link clause at
  `γ₁`, entry `seals γ₁ [] [rseal β₁] (★⊑★)` (`PairEntry β₁ ★`: the
  innermost representation is `rightTy (★⊑★) = ★`).  Variable rows:
  Z, `γ₁♯` against `β₁♯` from `★⊑★` into the link entry (the sealed
  rows of `caseInstInst`); X, `id_α` against `β₂!` and `？β₂`
  (`Case7Gen.genFromBase`, `genToBase`).  **[hand for the rows' inputs
  and outputs]**
* At the program's values: arguments `a` against `b` at X's pair entry,
  `l` against `r` at `★⊑★`; the left returns `a`, the right
  `b ⟨β₂!⟩ ⟨？β₂⟩ —→ b`.  **[hand]**

### F3 pair 2 (`genInstPair`)

Left `νX. ∀Z. (X! → id_Z → ？X)` on `K₀ : ∀Z.★→Z→★`, right as in
pair 1; source `∀⊑∀` (Z with Y), target `∀⊑∀ (∀⊑ …)` (X with Y′, Z
left-only).  Both reach `3` (F3 check) **[hand]**.  Under Q:

* rightInst: `β₁`; L at `here`: `𝒱 (∀⊑ᴸ q) K₀ P`, Y read as `β₁`.
* Induction hypothesis at `gen (∀ᶜ …)` against `gen d`, into `∀⊑∀`:
  `caseGenGen` as it is, tag `(just β₂, E)`.  Its hypothesis at
  `∀ᶜ (X! → id_Z → ？X)` against `d = Y′! → Y♯ → ？Y′`, from the link
  source to the target's inner `∀⊑`: `linkToOnly`.  At the target's
  new left name γ (entry `E_γ`), the link clause at γ with entry
  `pairEntryOf E_γ` (as case 6); rows Z: `id_Z` against `β₁♯`
  (`Case6Var`), X: `α!`, `？α` against `β₂!`, `？β₂` (`tagP*`,
  `projP*`).
* Values: `a ⟨α!⟩ ⟨？α⟩ —→ a` against `b ⟨β₂!⟩ ⟨？β₂⟩ —→ b`.

**[hand for the route and entries, sketch for the rows]**

### Chain 1: right `ν̅`s in a row (pair 8)

    K   =  ΛX.ΛZ.ΛV. λx.λz.λv. x     : ∀X.∀Z.∀V. X→Z→V→X
    K′  =  ΛY.ΛW. λx.λy.λu. x        : ∀Y.∀W. ★→Y→W→★
    left   ∀X. ν̅Z. ν̅V. (id_X → Z♯ → V♯ → id_X)
    right  ν̅Y. ν̅W. νY′. (Y′! → Y♯ → W♯ → ？Y′)
    source ∀⊑ (∀⊑∀ (∀⊑∀ …))      target ∀⊑∀ …

The lp allocates `β₁` (Y) and `β₁′` (W) at the cast; the mp `γ₁`,
`γ₁′` per instantiation; both reach the first argument (F3 check, pair
8) **[hand for the runs]**.  Under Q the right's binders are peeled by
rightInst twice, each time with the left cast whole:

    rightInst  (∀ᶜ c₁ vs ν̅Y. ν̅W. …)   L at under-only here
               source ∀⊑ (∀⊑ᴸ_{β₁} (∀⊑∀ …)),  right value P₁ = ΛW. λx.λy.λu. x
    rightInst  (∀ᶜ c₁ vs ν̅W. νY′. …)  L at under-only (under-link here)
               source ∀⊑ (∀⊑ᴸ_{β₁} (∀⊑ᴸ_{β₁′} …)), right value P₂ = λx.λy.λu. x
    case 7     (∀ᶜ c₁ vs νY′. d)
    caseInstLink twice (ν̅Z, then ν̅V), then the variable rows

In the second L the prefix holds a link to `β₁`, which is in the
replay world's store (it was allocated before `β₁′`).  P's N1 (swap
the right's binders) is not needed: a link names any right variable,
so Z links to Y wherever Y sits.  **[hand for the derivations, sketch
for the proof]**

### Chain 2: left-only binders before the first paired one

    K   =  ΛX.ΛU.ΛZ. λx.λu.λz. x     : ∀X.∀U.∀Z. X→U→Z→X
    K′  =  ΛY. λx.λu.λy. x           : ∀Y. ★→★→Y→★
    left   ∀X. ν̅U. ν̅Z. (id_X → U♯ → Z♯ → id_X)       ∀X.∀U.∀Z.X→U→Z→X ⇝ ∀X.X→★→★→X
    right  ν̅Y. νY′. (Y′! → id_★ → Y♯ → ？Y′)         ∀Y.★→★→Y→★ ⇝ ∀Y′.Y′→★→★→Y′
    source ∀⊑ (∀⊑ (∀⊑∀ …))   (X, U left-only; Z with Y)

    mp  (λf:∀X. X→★→★→X.    f [ℕ] 3 true false) K
    lp  (λf:∀Y′. Y′→★→★→Y′. f [ℕ] 3 true false) K′

Runs **[hand]**:

    lp  K′ ⟨ν̅Y. …⟩ —→ … —→[β₁:=★] U = P ⟨νY′. (Y′! → id → β₁♯ → ？Y′)⟩
        f [ℕ] —→[β₂:=ℕ] … —→ P ⟨β₂! → id → β₁♯ → ？β₂⟩ ⟨β₂♯ → id → id → β₂♭⟩
        · 3 · true⟨𝔹!⟩ · false⟨𝔹!⟩  —↠  3 ⟨β₂♯⟩ ⟨β₂!⟩ ⟨？β₂⟩ ⟨β₂♭⟩  —↠  3
    mp  f [ℕ] —→[α:=ℕ] (W α) ⟨…⟩ —→ (K α) ⟨ν̅U. ν̅Z. …⟩ ⟨…⟩ —→ …
        —→[υ₁:=★] … —→[ζ₁:=★] (λx.λu.λz. x) ⟨id_α → υ₁♯ → ζ₁♯ → id_α⟩
                                             ⟨α♯ → id → id → α♭⟩
        · 3 · true⟨𝔹!⟩ · false⟨𝔹!⟩  —↠  3 ⟨α♯⟩ ⟨α♭⟩  —↠  3

Under Q: rightInst with L at `under-only (under-only here)` (source
becomes `∀⊑ (∀⊑ (∀⊑ᴸ_{β₁} …))`); case 7 for X against Y′; then
`caseInstOnly` (case 4, existing) for `ν̅U`, `caseInstLink` for
`ν̅Z`; variable rows.  **[hand for the route, sketch for the proof]**

### Chain 3: a left `gen` inside

    K   =  ΛX.ΛZ. λx.λz.λu. x        : ∀X.∀Z. X→Z→★→X
    K′  =  ΛY. λx.λy.λu. x           : ∀Y. ★→Y→★→★
    left   ∀X. νW. ∀Z. (id_X → id_Z → W! → id_X)     ⇝ ∀X.∀W.∀Z. X→Z→W→X
    right  ν̅Y. νY′. νW′. (Y′! → Y♯ → W′! → ？Y′)     ⇝ ∀Y′.∀W′. Y′→★→W′→Y′
    source ∀⊑ (∀⊑∀ …)        target ∀⊑∀ (∀⊑∀ (∀⊑ …))   (X–Y′, W–W′, Z left-only)

    mp  (λf. f [ℕ] [𝔹] [𝔹] 3 true false) K       lp  (λf. f [ℕ] [𝔹] 3 true false) K′

Both return `3`: the mp's `x` is `3 ⟨α♯⟩`, unsealed by the reveal's
`α♭`; the lp's is `3 ⟨β₂♯⟩ ⟨β₂!⟩`, projected by `？β₂` and unsealed.
**[hand]**  Under Q: rightInst (`β₁`, L at `under-only here`); case 7
(`∀ᶜ` against `νY′`); `caseGenGen` (left `νW` against `νW′`, tag
`(just β₃, E)`); `linkToOnly` (left `∀ᶜ` against the right's `↦`, Z
linked to `β₁` in the source, left-only in the target); variable rows
Z (`Case6Var`), W (`tagP*`), X (`genToBase`, `genFromBase`).  **[hand
for the route, sketch for the proof]**

### F2's P1

    mp   (ΛX. λx:X. (x : ★)) [ℕ] 3
    lp   ((ΛY. λy:Y. (y : ★)) : ★ → ★) 3

Case 6 of P1 under Q is rightInst: the right runs to
`P ⟨β₁♯ → id_★⟩` with `P = λy. y ⟨β₁!⟩`; L at `here` gives
`𝒱 (∀⊑ᴸ (X⊑Y ⇒ ★⊑★)) Vl P`; `linkToOnly` at the target's entry
`E = seals α [] [] (ι⊑★)` reads the link clause at
`E_s = seals α [] [rseal β₁] (ι⊑★)` (`pairEntryOf`), and L reads the
pair clause of `Λ⊑Λ` there, whose producer (`CompatLam`) returns
`t_h = (just β₁, E_s)`.  Then:

    argument   3 ⟨α♯⟩            against  3 ⟨ℕ!⟩                at E      (target)
               3 ⟨α♯⟩            against  3 ⟨ℕ!⟩ ⟨β₁♯⟩          at E_s    (right's β₁♯)
    result     3 ⟨α♯⟩ ⟨α!⟩       against  3 ⟨ℕ!⟩ ⟨β₁♯⟩ ⟨β₁!⟩    at ★⊑★, tag t_h

`IsInjVarᴿ β₁` holds, then `E_s`: `α♯` at `ℕ`, `rseal β₁`, and
`baseInj ℕ` of `3` against `3 ⟨ℕ!⟩`.  The goal's tag is `t_h`.
**[hand]**

### F2's C1

C1 casts P1's pair once more (`∀X.X→★` on both sides; the lp's second
cast is `νY. (Y! → id_★)`), and the `•⊑•` consumer pairs α with
`β₂`.  Case 7's hypothesis is P1's case 6, now rightInst; the tag flow
is A+'s, through one more hand-off: case 7 gives its hypothesis the
entry `seals α [] [rtag β₂, rseal β₂] (ι⊑ι)`; `linkToOnly` passes
`seals α [] [rseal β₁, rtag β₂, rseal β₂] (ι⊑ι)` to the link clause; L
passes it to the pair clause; `CompatLam` returns
`(just β₁, seals α [] [rseal β₁, rtag β₂, rseal β₂] (ι⊑ι))`; every
producer on the way back copies it.  The final check is the options
note's: `IsInjVarᴿ β₁`, then `α♯`, `β₁♯`, `β₂!`, `β₂♯`, `3` against
`3`.  **[hand for the tag flow]**

### The generalized rows

The rows `∀instOnly` and `genInstPair`, as `F3Rows` states them (any
number of levels on each side, interleaved in any order), are
instances of rightInst.  The induction is the cast lemma's own, on the
sum of the casts' sizes: rightInst removes one right `ν̅` (size down by
one) and leaves the left cast whole; case 7, `caseGenGen`, case 4,
`caseInstLink`, `linkToOnly` each remove one binder from one side or
both.  The order in which the levels interleave is the order in which
the casts' heads meet, which the dispatch on heads already follows.
Inside rightInst, L's induction is on the path's length (the left
binders above Y's partner).  Sketch of the whole: the two inductions
never nest except through `Below`, so termination is the cast lemma's
measure plus the path's length.  **[sketch]**

What the generalization covers that P's sketch did not: a chain of
right `ν̅`s (chain 1), left-only binders first (chain 2), a left `gen`
inside (chain 3), a right body that keeps a `∀` (`c₁′ = ∀ᶜ d`, now
`crossOP` with a link inside the source, an existing impossibility,
so `instAllOP` and `genAllOP` are not needed).  **[sketch]**

### Termination of the relation's definition

`allLink` recurses into `𝒱≤` at p, a subterm of `∀⊑ᴸ y a z p`, at
the same stage bound, as `allOnly` does; `NewLink` is a record of
data.  A link entry starts with a left seal, so `entry` still peels
the left term; its first right wrapper is `rseal`, so `modeOf ≻` is
`later` (no guard at the same stage).  Under `G`, `∀⊑ᴸ` falls to the
catch-all clause (`G (suc k) p = 𝒱 ≻ k p`), which drops the stage.
**[hand]**

### Monotonicity and world extension

As in "Worlds and monotonicity": `Monotone` gains one clause per
mapping lemma, the `allOnly` clause with `NewLink`; `WorldProps`
gains `leftW⊒` (the present `onlyW⊒`).  **[hand by analogy]**

### The replay cases

`release` is an extension (`Replay.release`), and `𝒱-release` is
`𝒱-mono`; so the transfer lemmas need no `∀⊑ᴸ` case of their own,
only `Monotone`'s.  L is the new replay user; case 6's
`replay-⊒`, `takeAny`, `ℰ-world`, `ℰ-replay≺ᵛ`, `ℰ-replay≻ᵛ` are what
it composes.  What is new is that L builds the replay world R′ for an
arbitrary future G′ of a world that is itself a release (the prefix
case): `replay-⊒` generalized from an ordinary w to a world with a
reservation, by `coh-grows`.  **[sketch]**  `compat-Λ⊑`'s replay
(`ℰ-stepReplay`) is unchanged.

### The fundamental lemma

No compatibility case builds or consumes a link: `compat-Λ⊑Λ` builds
`pair`, `compat-Λ⊑` builds `only`, the type applications consume the
clauses of `∀⊑∀` and `∀⊑`, and a `∀⊑ᴸ` needs an `rvar`, which no term
precision rule introduces.  The modules are generic in Φ, so their
case analyses on derivations need a `∀⊑ᴸ` clause for coverage
(`injOf≺`, `injOf≻` in `CompatLamOnly`; `RevealSubst`, `ConvLemma`,
`SubstLemma`, `TyAppReveal`), each by analogy with `∀⊑`; or the
modules take a premise that Φ has no `rvar`.  **[hand for "no compat
case meets a link", sketch for the coverage clauses]**

### Precision uniqueness and `forget`

`PrecisionImp.forget` maps two-context precision into the
single-context `Imprecision` by embedding the right context into the
left one (`embedᶜ`); an `rvar` has no left variable to go to, so
`forget` does not extend.  `PrecisionUnique.⊑-unique` refutes
overlapping rules through `forget`, and the cast lemma uses it at any
Φ (`CastLemma`, line 1129; `CastCases3`, `CastCases4`, `CaseBProj` at
ground types).  So uniqueness needs a direct proof of the new
overlaps, by positions:

* `∀⊑` against `∀⊑ᴸ`: the bound variable occurs (`zero ∈ᵗ A`); at its
  position the right has `★` in one and Y in the other.
* `∀⊑ᴸ` against `∀⊑ᴸ` with Y₁, Y₂: at that position the right has Y₁
  and Y₂, so they are equal.
* `∀⊑ᴸ` against `∀⊑∀`: the bound variable's position has the free Y in
  one and the bound W in the other.

`Positions` has the lemmas (`only⊑`, `pair→`).  **[sketch]**  This
is the one place where Q needs a new argument rather than a copy.

### The existing cast-lemma cases that case on `Corr`

| module | cases on | new case | how |
|---|---|---|---|
| `CastInduction` | source rules, by left head | `∀⊑ᴸ` rows; rightInst dispatch | rows in "The new rows"; analogy |
| `CastInductionL`, `CastCases`, `CaseLAllShapes`, `CaseBInj`, `CaseBInst`, `GroundAgree` | derivation shapes, membership | `∀⊑ᴸ`, `↔-link`, `↔-rvar`, `only-link`, `only-rvar` | analogy with `∀⊑`, `↔-only` |
| `CaseLAll`, `CaseLGen` | `∀⊑` source rows | link versions or a shared entry condition | analogy (or shared) |
| `CastLemma` (`VarI-ext`, `VarI-≅`) | memberships | `VarI-extLink`; new membership clauses | analogy with `VarI-ext` |
| `Positions` | derivations, memberships | link versions of `crossOP`, `genAllPair` | analogy |
| `PrecisionSubst` (`renᵖ`, `CRen`) | rules, memberships | `∀⊑ᴸ`; the `rvar`, `link` extensions of a renaming | analogy with `∀⊑` |
| `PrecisionUnique` | rules | the three overlaps above | new (positions) |
| `PrecisionImp` | memberships | `forget` restricted to `rvar`-free Φ | new premise |
| `Monotone`, `InterpProps` | rules | `allLink` | analogy with `allOnly` |
| `SubstLemma`, `RevealSubst`, `ConvLemma`, `ConvBase`, `TyAppReveal`, `CompatBase`, `CompatCast`, `CompatLamOnly` | rules, memberships | coverage clauses | analogy, or an `rvar`-free premise |
| `Case6`, `Case6Ob`, `Case7Gen` | memberships | none: Case 6 is deleted, `Case7Gen`'s `toGonly` is generic | — |

About 26 modules besides the definitions.  **[sketch]**

### Table

| check | result | status |
|---|---|---|
| F3 pair 1 | holds | hand (route, entries, tags), sketch (lemmas) |
| F3 pair 2 | holds | hand (route, entries), sketch (rows) |
| chain 1, right `ν̅`s in a row | holds | hand (runs, derivations), sketch (proof) |
| chain 2, left-only binders first | holds | hand (runs, route), sketch (proof) |
| chain 3, left `gen` inside | holds | hand (runs, route), sketch (proof) |
| F2 P1 | holds | hand |
| F2 C1 | holds | hand (tag flow) |
| generalized rows (rightInst, L) | holds | sketch |
| termination of the definition | holds | hand |
| monotonicity, world extension | holds | hand by analogy |
| replay cases | holds | sketch |
| fundamental lemma | holds, coverage clauses only | hand (no link built), sketch (clauses) |
| precision uniqueness | holds, new proof by positions | sketch |
| other cast-lemma cases | each by analogy | sketch |


## What Q makes redundant

Deleted, with the reason:

* **`F3Rows`** and its threading through `castLemma`, `fundamental`,
  `dgg`, `dynamic-gradual-guarantee`, `GradualGuaranteeExamples`:
  both rows are rightInst.  Also `NotAllᶜ`, `notAllᶜ`, `notAllInst`,
  `notAllGen`, and `Positions.instAllOP`, `genAllOP`: the shape they
  rule out is `crossOP` after rightInst.
* **Case 6 as a separate case** (`Case6`, `Case6Ob`; 927 lines): its
  skeleton and core become L (without the induction hypothesis), its
  second half becomes `linkToOnly`.  `Case6Var` (557 lines) stays as
  the variable rows of `linkToOnly`.
* **`∀instOnlyO`** (`CaseBAllInst`, 193 lines) and **`caseGenInstO`**
  (in `CaseGen`): rightInst followed by `caseAllOnly`/`caseAllFun`/
  `case7o` and by `caseGenVal`.
* **`instAllAll`**: replaced by the link impossibilities (no saving).
* **Option P's planned code**: N1 (the binder swap), N2, N3, the
  two-level replay world, and P-general's inner induction (P's
  estimate for one level: about case 6 plus case 7, 2,300 lines).
* **`gonly`** (speculative): `gonly Φ` is `only (rvar Φ)` up to
  order, with Y bound to the right's new `gen` name, which is what
  `rvar` means.  Merging removes a constructor, `↔-gonly`,
  `only-gonly-here`, `only-gonly`, `orph-gonly`, `toGonly`; WFDesc's
  orphan clause ("read as `★`") must then say "a store name or `★`".
  Not checked.
* **`caseInstInst`** (speculative): left `ν̅` against right `ν̅` is
  rightInst followed by `caseInstLink`; whether that is smaller than
  keeping it is a local choice.

Not made redundant, with the reason:

* **Reserved names and replay** (`Prefix`, `pres`, `consumeᴾ`, `Step1`'s
  `take`, `Steps`, `Grows`, `Replay.agda`): L reads the hypothesis's
  pair clause at a world in which `β₁` is new while the goal's later
  right names (`β₂`, …) are in scope; only a reservation gives that.
  Monotonicity cannot replace it, because the link clause itself
  quantifies over every future, in which later right names exist.
  **[hand]**
* **A+'s tag choice**: L and every row copy the producer's tag, as
  now; P1 and C1 need it exactly as before.  **[hand]**
* **`TagSwap`, case 7's `midW`**: case 7's right binder is a `ν`,
  whose name is new at the target's pair clause, not an existing one;
  Q does not touch it.  **[hand]**
* **Fix A** (plan, "Later"): orthogonal.  Fix A would stop re-runs from
  allocating (so the replayed `Steps` would be empty), but L would
  still need `β₁` reserved; whether fix A lets reservations go
  entirely, as the plan expects, is not settled by this check.
  **[speculative]**


## Cost

Relation definitions (`Steps`, `Desc`, `World`, `Relation`,
`Precision`; now 543 code lines, 149 names), by drafting the
definitions above:

| file | added | names |
|---|---|---|
| `Precision` | `rvar`, `link`, five membership constructors, `_∋_rv` (7), two orphan constructors, `∀⊑ᴸ`: about +35 | +16 |
| `Desc` | none (link entries are `PairEntry β ★`) | 0 |
| `World` | `NewLink` (+8), `leftW` in place of `onlyW`'s `NewOnly` argument (+2) | +2 |
| `Relation` | `𝒱` and `Gᵇ` clauses (+2), `allLink` (+9), or `allOnly` generalized over the entry condition (+3) | +1 |
| total | about +55 (to about 600) | about +19 (to about 168) |

With the `gonly` merge (speculative): about −15 lines and −8 names.

Proofs:

| | added | deleted |
|---|---|---|
| L (path induction, replay world for a release) | about the size of `Case6` + `Case6Ob` without the hypothesis: 500-700 | `Case6`, `Case6Ob`: 927 |
| rightInst | 100-150 | `CaseBAllInst` 193, `caseGenInstO`, `F3Rows` 131 and its threading |
| link-source rows (`linkToOnly`, `caseInstLink`, `case7o` and `bang` with a link source) | 300-500 if they share the left-only rows over an entry condition; up to about 1,500 if copied | — |
| coverage clauses in about 26 modules | about 300-600 (one `∀⊑`-sized clause each) | — |
| `⊑-unique` by positions, link impossibilities | 200-250 | `instAllOP`, `genAllOP`, `NotAllᶜ` |
| total | about 1,400-2,300 shared, up to 3,400 copied | about 1,400 |

Against P: P adds no definitions but, for one level, about 2,300
lines (its own estimate), and P-general adds an inner induction over
both binder spines that re-does the cast lemma's cases (4, 6, 7,
`CaseLInst`, `CaseGenGen`) under a non-`𝒱` invariant; its size is not
known because its invariant is not written.


## Recommendation

1. **Risk that the proof fails.**  Q: every step is either an existing
   lemma, a copy of a `∀⊑` case with the link clause, or L, whose
   invariant is a stated `𝒱` fact at a replay world and whose steps are
   case 6's.  The new arguments are two: L's prefix step (a replay
   world of a release, by `coh-grows`) and uniqueness by positions;
   both are sketches.  P-general: its invariant is the design gap at
   which the F3 work stopped, and its inner induction re-does the cast
   lemma's cases at that invariant.  So Q's risk is lower: its
   unknowns are stated lemmas with checked twins, P-general's is an
   unstated invariant.
2. **Long-term complexity.**  Q adds about 55 lines and 19 names to
   the relation (to about main's 601 lines and 166 names), and many
   small coverage clauses; it removes the case 6 family as a separate
   case, `∀instOnlyO`, `caseGenInstO`, `F3Rows`, and the shapes P would
   add; and the cast lemma ends with one row per right `ν̅` instead of
   six.  P keeps the relation as it is but adds a one-off induction
   that only the F3 rows use.

**Choose Q.**  The deciding reason: Q makes the fact between two
binder levels a `𝒱` fact, so the cast lemma's existing induction
handles every chain shape; P-general would have to reproduce that
induction under an invariant nobody has written.

Suggested order, so that the riskiest part is machine-checked first
against code that already checks:

1. Add `rvar`, `link`, `∀⊑ᴸ`, `allLink` (or `allOnly` over an entry
   condition) and the coverage clauses; `make check` must still pass
   with `F3Rows` as a premise.
2. Prove L at `here` and re-prove case 6 as rightInst plus
   `linkToOnly`; delete `Case6`, `Case6Ob`.
3. Prove L's prefix cases, then rightInst for every left head; delete
   `∀instOnlyO`, `caseGenInstO`, `F3Rows`.
4. Decide the `gonly` merge and `caseInstInst` afterwards, with the
   measured sizes.
