# Obstacle O1 by simulation: a paper-and-pencil experiment

Question: can the dynamic gradual guarantee (DGG) for GTSFImp be proved
by a simulation over cast-calculus term precision, instead of the
logical relation of `proof/LR/`, at least on the Obstacle O1 example
(overview, Section 10, "Replay: the right may allocate first")?

"Left" is the more precise program and "right" the less precise one.
Sections cited as "overview" are those of [overview.md](overview.md).


# 1. The example, and the verdict

The two programs (`left ⊑ right`):

    G      =  (λg:∀X.X⇒X. g) (λy:★. y)
    left   =  (λf:∀X.X⇒X. (λn:ℕ. f [𝔹] true) (f [ℕ] 3)) G
    right  =  (λf:★⇒★.    (λn:★. f true)     (f 3))     G

Both compute `G` to `V = (λy. y) ⟨ gen X. (X! ↦ ？X) ⟩`.  The left
casts it by `∀ᶜX. (id X ↦ id X)` to the value `Vl`, and allocates
`α₁ := ℕ` at `f [ℕ]` and `α₂ := 𝔹` at `f [𝔹]`.  The right casts it by
`inst X. (？X ↦ X!)`, which allocates `β₁ := ★` and then `β₂ := β₁`
before `f` is called, and produces the one value

    W′  =  (((λy. y) ⟨ β₂! ↦ ？β₂ ⟩ ↑ r) ↑ s) ⟨ id ★ ↦ id ★ ⟩
    r   =  seal β₂ β₁ ↦↑ unseal β₂ β₁
    s   =  seal β₁ ★ ↦↑ unseal β₁ ★

A simulation must relate `Vl` to `W′` at `∀X. X⇒X ⊑ ★⇒★` as soon as
the right has run its cast, before the left has instantiated anything:

    J1.   Vl  ⊑  W′  ⦂  ∀X. X⇒X ⊑ ★⇒★
          (left store [], right store [β₁ := ★, β₂ := β₁])

No rule of the current cast-calculus precision derives `J1`.

**Verdict.**  For O1 a simulation invariant exists, but only with new
rules: right-only store names of two kinds, a type rule `∀⊑ν` that
promises a left `∀` to a right name the right has already allocated,
a type rule `⊑β★` that compares any type with a right name bound to
`★`, and one-sided right casts and conversions (Section 5).  The
many-to-one names (`α₁` and `α₂` both partnered with `β₂`) cause no
trouble, and no replay is needed, because a simulation follows the
right's actual run and gives each copy of `W′` its own derivation.  As
stated, the new rules are unsound: two counterexamples (Section 6, C1
and C2) put a tag or projection at a `★`-bound right name; an extra
invariant on right terms excludes them, which holds of reachable terms
by an argument I did not check in Agda.  Whether the repaired rule set
is sound beyond O1 is open, and my judgment is that it would not scale
cheaply (Section 7).


# 2. The traces

**How they were produced.**  A scratch module (`notes/O1Probe.agda`,
deleted after the run) typed the two source programs with
`type-check-expect`, compiled them with `compileᴱ`, and ran them with
`Eval.evalRules` and `Eval.evalTerms` at gas 300, through Agda 2.8.0's
`Cmd_compute_toplevel`.  The source terms, in the Agda syntax:

    Gt     = (ƛ AllXX ⇒ ` 0) ·[ 0 ] (ƛ ★ ⇒ ` 0)
    leftT  = (ƛ AllXX ⇒ ((ƛ ℕᵗ ⇒ ((` 1 `[ 𝔹ᵗ ]) ·[ 0 ] $ (κ𝔹 true)))
               ·[ 0 ] ((` 0 `[ ℕᵗ ]) ·[ 0 ] $ (κℕ 3)))) ·[ 0 ] Gt
    rightT = (ƛ (★ ⇒ ★) ⇒ ((ƛ ★ ⇒ (` 1 ·[ 0 ] $ (κ𝔹 true)))
               ·[ 0 ] (` 0 ·[ 0 ] $ (κℕ 3)))) ·[ 0 ] Gt

with `AllXX = ∀ (＇0 ⇒ ＇0)`.  The rule names and store changes below
are the evaluator's.  The named terms are my transcription of its de
Bruijn terms; I compared them with the evaluator's terms at the
compiled programs, at every allocation step and at the final values,
and filled in the other steps by the rules of overview Section 6.

**Abbreviations.**

    V      =  (λy. y) ⟨ gen X. (X! ↦ ？X) ⟩
    Vl     =  V ⟨ ∀ᶜX. (id X ↦ id X) ⟩
    cᵢ     =  inst X. (？X ↦ X!)
    M[T]   =  M ⦂∀X.(X ⇒ X) [T]
    Pγ     =  (λy. y) ⟨ γ! ↦ ？γ ⟩            for a name γ
    P₁, P₂, P′  =  Pα₁, Pα₂, Pβ₂
    t₁     =  seal α₁ ℕ ↦↑ unseal α₁ ℕ        = (α₁ ⇒ α₁)⟪α₁↑ℕ⟫
    t₂     =  seal α₂ 𝔹 ↦↑ unseal α₂ 𝔹
    r, s   as in Section 1
    W₁     =  (P′ ↑ r) ↑ s                   W′ = W₁ ⟨ id ★ ↦ id ★ ⟩
    v3, vt =  3 ⟨ ℕ! ⟩, true ⟨ 𝔹! ⟩
    a₁     =  3 ↓ seal α₁ ℕ                  a₂ = true ↓ seal α₂ 𝔹
    b₁     =  v3 ↓ seal β₁ ★ ↓ seal β₂ β₁    b₂ = vt ↓ seal β₁ ★ ↓ seal β₂ β₁

Frames for the pending parts:

    E_L[M]  =  (λn. Vl[𝔹] · true⟨id 𝔹⟩) · M
    E_R[M]  =  (λn. W′ · vt) · M
    F_L[M]  =  E_L[(M ↑ unseal α₁ ℕ) ⟨id ℕ⟩ ⟨id ℕ⟩]
    F_R[M]  =  E_R[((M ↑ unseal β₂ β₁) ↑ unseal β₁ ★) ⟨id ★⟩ ⟨id ★⟩]
    G_L[M]  =  (M ↑ unseal α₂ 𝔹) ⟨id 𝔹⟩
    G_R[M]  =  ((M ↑ unseal β₂ β₁) ↑ unseal β₁ ★) ⟨id ★⟩

**The compiled programs** (`compileᴱ` inserts the casts; `BL`, `BR`
are the bodies of `λf`):

    left   =  (λf. BL(f)) · (((λg. g) · V) ⟨ ∀ᶜX. (id X ↦ id X) ⟩)
    BL(f)  =  (λn. f[𝔹] · true⟨id 𝔹⟩) · ((f[ℕ] · 3⟨id ℕ⟩) ⟨id ℕ⟩)

    right  =  (λf. BR(f)) · (((λg. g) · V) ⟨ cᵢ ⟩)
    BR(f)  =  (λn. f · vt) · ((f · v3) ⟨id ★⟩)

**The left run** (26 steps; store changes other than `keep` shown):

    L0                     left
    L1   β                 (λf. BL(f)) · Vl
    L2   β                 E_L[(Vl[ℕ] · 3⟨id ℕ⟩) ⟨id ℕ⟩]
    L3   β-∀               E_L[(V[ℕ] ⟨id ℕ ↦ id ℕ⟩ · 3⟨id ℕ⟩) ⟨id ℕ⟩]
    L4   β-gen  α₁ := ℕ    E_L[((P₁ ↑ t₁) ⟨id ℕ ↦ id ℕ⟩ · 3⟨id ℕ⟩)
                               ⟨id ℕ⟩]
    L5   β-id              E_L[((P₁ ↑ t₁) ⟨id ℕ ↦ id ℕ⟩ · 3) ⟨id ℕ⟩]
    L6   β-⇒               E_L[((P₁ ↑ t₁) · 3⟨id ℕ⟩) ⟨id ℕ⟩ ⟨id ℕ⟩]
    L7   β-id              E_L[((P₁ ↑ t₁) · 3) ⟨id ℕ⟩ ⟨id ℕ⟩]
    L8   β-reveal-⇒        F_L[P₁ · a₁]
    L9   β-⇒               F_L[((λy. y) · (a₁ ⟨α₁!⟩)) ⟨？α₁⟩]
    L10  β                 F_L[a₁ ⟨α₁!⟩ ⟨？α₁⟩]
    L11  tag-untag         F_L[a₁]
    L12  conceal-reveal    E_L[3 ⟨id ℕ⟩ ⟨id ℕ⟩]
    L13  β-id              E_L[3 ⟨id ℕ⟩]
    L14  β-id              E_L[3]
    L15  β                 Vl[𝔹] · true⟨id 𝔹⟩
    L16  β-∀               V[𝔹] ⟨id 𝔹 ↦ id 𝔹⟩ · true⟨id 𝔹⟩
    L17  β-gen  α₂ := 𝔹    (P₂ ↑ t₂) ⟨id 𝔹 ↦ id 𝔹⟩ · true⟨id 𝔹⟩
    L18  β-id              (P₂ ↑ t₂) ⟨id 𝔹 ↦ id 𝔹⟩ · true
    L19  β-⇒               ((P₂ ↑ t₂) · true⟨id 𝔹⟩) ⟨id 𝔹⟩
    L20  β-id              ((P₂ ↑ t₂) · true) ⟨id 𝔹⟩
    L21  β-reveal-⇒        G_L[P₂ · a₂]
    L22  β-⇒               G_L[((λy. y) · (a₂ ⟨α₂!⟩)) ⟨？α₂⟩]
    L23  β                 G_L[a₂ ⟨α₂!⟩ ⟨？α₂⟩]
    L24  tag-untag         G_L[a₂]
    L25  conceal-reveal    true ⟨id 𝔹⟩
    L26  β-id              true

**The right run** (26 steps):

    R0                     right
    R1   β                 (λf. BR(f)) · (V ⟨ cᵢ ⟩)
    R2   β-inst  β₁ := ★   (λf. BR(f)) · ((V[β₁] ↑ s) ⟨id ★ ↦ id ★⟩)
    R3   β-gen   β₂ := β₁  (λf. BR(f)) · W′
    R4   β                 E_R[(W′ · v3) ⟨id ★⟩]
    R5   β-⇒               E_R[(W₁ · (v3 ⟨id ★⟩)) ⟨id ★⟩ ⟨id ★⟩]
    R6   β-id              E_R[(W₁ · v3) ⟨id ★⟩ ⟨id ★⟩]
    R7   β-reveal-⇒        E_R[(((P′ ↑ r) · (v3 ↓ seal β₁ ★))
                               ↑ unseal β₁ ★) ⟨id ★⟩ ⟨id ★⟩]
    R8   β-reveal-⇒        F_R[P′ · b₁]
    R9   β-⇒               F_R[((λy. y) · (b₁ ⟨β₂!⟩)) ⟨？β₂⟩]
    R10  β                 F_R[b₁ ⟨β₂!⟩ ⟨？β₂⟩]
    R11  tag-untag         F_R[b₁]
    R12  conceal-reveal    E_R[((v3 ↓ seal β₁ ★) ↑ unseal β₁ ★)
                               ⟨id ★⟩ ⟨id ★⟩]
    R13  conceal-reveal    E_R[v3 ⟨id ★⟩ ⟨id ★⟩]
    R14  β-id              E_R[v3 ⟨id ★⟩]
    R15  β-id              E_R[v3]
    R16  β                 W′ · vt
    R17  β-⇒               (W₁ · (vt ⟨id ★⟩)) ⟨id ★⟩
    R18  β-id              (W₁ · vt) ⟨id ★⟩
    R19  β-reveal-⇒        (((P′ ↑ r) · (vt ↓ seal β₁ ★)) ↑ unseal β₁ ★)
                               ⟨id ★⟩
    R20  β-reveal-⇒        G_R[P′ · b₂]
    R21  β-⇒               G_R[((λy. y) · (b₂ ⟨β₂!⟩)) ⟨？β₂⟩]
    R22  β                 G_R[b₂ ⟨β₂!⟩ ⟨？β₂⟩]
    R23  tag-untag         G_R[b₂]
    R24  conceal-reveal    ((vt ↓ seal β₁ ★) ↑ unseal β₁ ★) ⟨id ★⟩
    R25  conceal-reveal    vt ⟨id ★⟩
    R26  β-id              vt  =  true ⟨ 𝔹! ⟩

The left returns `true` and the right `true ⟨𝔹!⟩`, as part 1 of the
DGG requires at `𝔹 ⊑ ★`.  The right allocates both of its names before
the left allocates either, and the right's `W′` is used by both calls
of `f`, each time tagging at `β₂`.


# 3. The candidate simulation

**Configurations.**  A left configuration is a left store and a closed
term over it; a right configuration is a right store (names and
bindings) and a closed term over it.

**Name correspondence.**  `Ψ` records, for the store names:

    Ψ  ::=  ∅ | Ψ, α⊑β | Ψ, α⊑★ | Ψ, β★ | Ψ, βᵍ

* `α⊑β`: the left name `α` has partner `β`.  Each `α` has at most one
  partner, but several `α` may have one `β` (many-to-one).
* `α⊑★`: `α` is left-only (a left-only `Λ` or type application).
* `β★`: `β` is right-only and bound to `★` by `β-inst`; call it an
  **inst-name**.
* `βᵍ`: `β` is right-only and was allocated by a right instantiation
  (`β-gen`, `β-Λ`, `β-reveal-∀`, `β-conceal-∀`) that the left has not
  matched; call it a **gen-name**.  A gen-name may later receive left
  partners.

In O1 the right store `[β₁ := ★, β₂ := β₁]` gives `β₁★, β₂ᵍ`, and the
left names arrive as `α₁⊑β₂` and `α₂⊑β₂`.

**The relation.**  `Ψ ⊢ Ml ⊑ Mr ⦂ A ⊑ B` is the cast-calculus term
precision of overview Section 10 (`proof/LR/CastPrecision.agda`:
`x⊑x`, `ƛ⊑ƛ`, `·⊑·`, `Λ⊑Λ`, `Λ⊑`, `•⊑•`, `•⊑`, `κ⊑κ`, `⊕⊑⊕`,
`⟨⟩⊑⟨⟩`, `⊑⟨⟩`), with store names as type variables under `Ψ`, plus
what any shared instantiation needs, two-sided conversions at paired
names:

    Ψ ⊢ M ⊑ M′ ⦂ A ⊑ B    α⊑β ∈ Ψ    Ψ ⊢ T ⊑ R
    Ψ ⊢ A[α:=T] ⊑ B[β:=R]
    ------------------------------------------------------ (↑⊑↑)
    Ψ ⊢ M ↑ A⟪α↑T⟫ ⊑ M′ ↑ B⟪β↑R⟫ ⦂ A[α:=T] ⊑ B[β:=R]

and its mirror `(↓⊑↓)` for `A⟪T↓α⟫`, `B⟪R↓β⟫`.  This is the **naive**
relation.  Two configurations are related if their terms are, for some
`Ψ` that matches the two stores.

**Simulation properties aimed for.**

* Left to right (for DGG parts 1 and 4).  If `Ψ ⊢ Ml ⊑ Mr` and
  `Ml —→[χ] Ml′`, then `Mr —↠[χs] Mr′` for some `χs`, `Mr′` and an
  extension `Ψ′` of `Ψ` with `Ψ′ ⊢ Ml′ ⊑ Mr′`.  If `Ml` is a value
  then `Mr —↠ Vr` for a value `Vr` with `Ψ′ ⊢ Ml ⊑ Vr` (catch-up).
  Related values at `ι ⊑ ι` are equal constants, and at `ι ⊑ ★` the
  right is the constant or its injection.
* Right to left (for parts 2 and 3).  If `Ψ ⊢ Ml ⊑ Mr` and
  `Mr —→[χ] Mr′`, then either `Ml —↠ blame`, or `Ml —↠[χs] Ml′` with
  `Ψ′ ⊢ Ml′ ⊑ Mr′`; if `Mr` is a value then `Ml` reaches a related
  value or blame.  The left's extra steps must be bounded (they are
  administrative: `β-id`, `β-∀`, instantiations, reveals).


# 4. Walking the traces: where the naive relation breaks

The first left step is matched by the first right step: `L1 ⊑ R1`
holds by `·⊑·` and `⟨⟩⊑⟨⟩`, with `V ⊑ V` at `∀X.X⇒X ⊑ ∀X.X⇒X`
(`∀⊑∀`) and the casts at `∀X.X⇒X ⊑ ★⇒★` (`∀⊑`).

The second left step is a `β` that substitutes `Vl` for `f`.  The
right's argument `V ⟨cᵢ⟩` is not a value, so the right must run its
cast first:

    (λf. BL(f)) · Vl       ⊑      (λf. BR(f)) · V⟨cᵢ⟩          L1 / R1
     |                              |
     |                              | β-inst     β₁ := ★
     |                              v
     |                             (λf. BR(f)) · ((V[β₁] ↑ s) ⟨id★ ↦ id★⟩)
     |                              |
     |                              | β-gen      β₂ := β₁
     |                              v
     |                             (λf. BR(f)) · W′
     |                              |
     | β                            | β
     v                              v
    BL(Vl)                 ⊑ ?    BR(W′)                       L2 / R4

`BL(Vl) ⊑ BR(W′)` follows from `BL(f) ⊑ BR(f)` by substitution if and
only if `J1` holds: `Vl ⊑ W′ ⦂ ∀X.X⇒X ⊑ ★⇒★` under `Ψ = β₁★, β₂ᵍ`.
**This step pair, `L1 —β→ L2` against `R1 —↠ R4`, is the first that
the naive relation cannot match.**  In the other direction the break
is one step earlier: the right's `R1 —β-inst→ R2` against zero left
steps needs

    J0.   Vl  ⊑  (V[β₁] ↑ s) ⟨ id ★ ↦ id ★ ⟩  ⦂  ∀X.X⇒X ⊑ ★⇒★

Why no rule gives `J1`:

1. **Right-only names cannot be named.**  In `Precision.agda` a
   correspondence `Corr Δ Δ′` builds the right context only from
   `pair` and `gonly`, each of which also adds a left variable.  So
   `β₁ ⇒ β₁` and `β₂ ⇒ β₂`, the types of the subterms `P′ ↑ r` and
   `P′` of `W′`, have no precision derivation against any left type
   when the left store is empty.
2. **No right-only conversion rule.**  `CastPrecision.agda` has no
   rule whose conclusion has `M′ ↑ c↑` on the right (its charter: "no
   conversions, no blame, no runtime seals").  `⟨⟩⊑⟨⟩` strips the
   outer casts and leaves `V ⊑ W₁ = (P′ ↑ r) ↑ s`, and the naive
   `(↑⊑↑)` needs a reveal on the left too.
3. **The left `∀` is not instantiated, the right one is.**  Even with
   one-sided right reveals, the innermost goal is
   `V ⊑ P′ ⦂ ∀X.X⇒X ⊑ β₂⇒β₂`.  The only rule with a left `∀` and a
   right non-`∀` is `∀⊑`, which binds `X⊑★`, and `X⊑★ ⊢ X ⊑ β₂` has
   no rule.

Two further gaps show up later in the walk:

* At `L4 —β-id→ L5` the left drops `⟨id ℕ⟩` from `3` while the right
  keeps the value `v3 = 3⟨ℕ!⟩`.  `3 ⊑ 3⟨ℕ!⟩ ⦂ ℕ ⊑ ★` needs a one-sided
  right cast, and `⊑⟨⟩` allows only `？(id ★ ↦ id ★)`.
* At `L7 —β-reveal-⇒→ L8` against `R6 —↠ R8` the left has one seal and
  the right two: `a₁ = 3 ↓ seal α₁ ℕ` against
  `b₁ = v3 ↓ seal β₁ ★ ↓ seal β₂ β₁`.  The naive `(↓⊑↓)` pairs
  `seal α₁ ℕ` with `seal β₂ β₁` only if `ℕ ⊑ β₁`, and nothing peels
  the one-sided `seal β₁ ★`.

The many-to-one names are **not** a gap here, once `Ψ` allows them:
at `L17` the left allocates `α₂` and the relation adds `α₂⊑β₂` beside
`α₁⊑β₂` (Section 5).

**A shortcut that fails: closure under right reduction.**  A rule
"if `Ml ⊑ Mr` and `Mr —↠ Mr′` then `Ml ⊑ Mr′`" derives `J1` at once
from `Vl ⊑ V⟨cᵢ⟩`.  But at `L3` and `L4` the proof must know what
`W′` is, and inverting the closure rule only returns `V⟨cᵢ⟩`.  Running
`V⟨cᵢ⟩` again from the current right store `[β₁, β₂]` allocates `β₃`
and `β₄`, not `β₁` and `β₂`, so it does not reach `W′`.  This is the
replay problem of the logical relation (overview, "An attempted
proof"), in syntactic form.


# 5. Repair: rules that let O1 go through

**Type precision.**  Store names become type variables under `Ψ`, with
`α⊑β ∈ Ψ` giving `α ⊑ β`, and two new rules:

    Ψ ⊢ A ⊑ ★     β★ ∈ Ψ
    --------------------- (⊑β★)
    Ψ ⊢ A ⊑ β

    Ψ, X⊑β ⊢ A ⊑ B     βᵍ ∈ Ψ
    -------------------------- (∀⊑ν)   A not a variable,
    Ψ ⊢ ∀X.A ⊑ B                       X occurs in A

`∀⊑ν` promises the left's bound `X` to the right gen-name `β`: every
later instantiation of the left allocates a name whose partner is `β`.
Example: `∅, β₂ᵍ ⊢ ∀X. X⇒X ⊑ β₂⇒β₂`.

**Term precision.**  The naive relation of Section 3, plus:

    Ψ ⊢ M ⊑ M′ ⦂ A ⊑ B    c′ : B ∼ B′    Ψ ⊢ A ⊑ B′
    ------------------------------------------------- (⊑⟨⟩ᴿ)
    Ψ ⊢ M ⊑ M′ ⟨ c′ ⟩ ⦂ A ⊑ B′

    Ψ ⊢ M ⊑ M′ ⦂ A ⊑ B    β★ ∈ Ψ
    ------------------------------------------------- (⊑↑ᴿ)
    Ψ ⊢ M ⊑ M′ ↑ B⟪β↑★⟫ ⦂ A ⊑ B[β:=★]

    Ψ ⊢ M ⊑ M′ ⦂ A ⊑ B[β:=★]    β★ ∈ Ψ
    ------------------------------------------------- (⊑↓ᴿ)
    Ψ ⊢ M ⊑ M′ ↓ B⟪★↓β⟫ ⦂ A ⊑ B

    Ψ ⊢ M ⊑ M′ ⦂ ∀X.A ⊑ B  by ∀⊑ν (X⊑β)
    β := R in the right store, R an inst-name or ★
    ------------------------------------------------- (∀⊑↑ᴿ)
    Ψ ⊢ M ⊑ M′ ↑ B⟪β↑R⟫ ⦂ ∀X.A ⊑ B[β:=R]  by ∀⊑ (X⊑★)

    Ψ ⊢ M ⊑ M′ ⦂ ∀X.A ⊑ ∀Y.B  by ∀⊑∀    β★ ∈ Ψ
    ------------------------------------------------- (⊑•★)
    Ψ ⊢ M ⊑ M′ ⦂∀Y.B [β] ⦂ ∀X.A ⊑ B[Y:=β]  by ∀⊑ (X⊑★)

`⊑⟨⟩ᴿ` generalizes `⊑⟨⟩` and is the usual one-sided right cast rule
of GTLC.  `⊑↑ᴿ` and `⊑↓ᴿ` peel conversions at inst-names; with `B = β`
they are `unseal β ★` and `seal β ★`.  `∀⊑↑ᴿ` turns the promise
`X⊑β` back into `X⊑★` when the right reveals `β` at its `★`-bound
representation.  `⊑•★` is used only right to left (`J0`).  The
existing `⟨⟩⊑⟨⟩`, read at the new types, relates a left `gen` value to
the right's instantiation of it:

    λy. y ⊑ λy. y ⦂ ★⇒★ ⊑ ★⇒★
    ------------------------------------------------- (⟨⟩⊑⟨⟩)
    V ⊑ P′ ⦂ ∀X.X⇒X ⊑ β₂⇒β₂      (by ∀⊑ν, X⊑β₂)

with the casts `gen X. (X! ↦ ？X)` and `β₂! ↦ ？β₂`.

**The derivation of `J1`**, read bottom up from `V ⊑ P′`:

    V ⊑ P′           ⦂ ∀X.X⇒X ⊑ β₂⇒β₂   ⟨⟩⊑⟨⟩ at ∀⊑ν (X⊑β₂)
    V ⊑ P′ ↑ r       ⦂ ∀X.X⇒X ⊑ β₁⇒β₁   ∀⊑↑ᴿ (X⊑★; X ⊑ β₁ by ⊑β★)
    V ⊑ W₁           ⦂ ∀X.X⇒X ⊑ ★⇒★     ⊑↑ᴿ at β₁ (the reveal s)
    Vl ⊑ W′          ⦂ ∀X.X⇒X ⊑ ★⇒★     ⟨⟩⊑⟨⟩ (∀ᶜ against id★ ↦ id★)

**The whole walk, left to right.**  Each left step, the right steps
that match it, and the rule that the new pair needs beyond the naive
relation.  Every right step is used once, in order:

    left step            right steps          new rule needed
    -------------------  -------------------  ---------------------------
    L0→L1   β            R0→R1   β            none
    L1→L2   β            R1→R4   β-inst,      J1: ∀⊑ν, ∀⊑↑ᴿ, ⊑↑ᴿ, ⊑β★
                                 β-gen, β
    L2→L3   β-∀          none                 •⊑ on ∀⊑↑ᴿ (see below)
    L3→L4   β-gen α₁     none                 ↑⊑↑ with α₁⊑β₂, ℕ ⊑ β₁
    L4→L5   β-id         none                 ⊑⟨⟩ᴿ: 3 ⊑ v3
    L5→L6   β-⇒          R4→R5   β-⇒          none
    L6→L7   β-id         R5→R6   β-id         ⊑⟨⟩ᴿ
    L7→L8   β-reveal-⇒   R6→R8   β-reveal-⇒   ↓⊑↓ (α₁/β₂), ⊑↓ᴿ (β₁),
                                 twice        ↑⊑↑, ⊑↑ᴿ
    L8→L9   β-⇒          R8→R9   β-⇒          none
    L9→L10  β            R9→R10  β            none
    L10→L11 tag-untag    R10→R11 tag-untag    none (α₁! against β₂!)
    L11→L12 c-r          R11→R13 c-r twice    ⊑⟨⟩ᴿ
    L12→L13 β-id         R13→R14 β-id         none
    L13→L14 β-id         R14→R15 β-id         none
    L14→L15 β            R15→R16 β            none (•⊑ on J1, 2nd copy)
    L15→L16 β-∀          none                 as L2→L3
    L16→L17 β-gen α₂     none                 ↑⊑↑ with α₂⊑β₂
    L17→L18 β-id         none                 ⊑⟨⟩ᴿ
    L18→L19 β-⇒          R16→R17 β-⇒          none
    L19→L20 β-id         R17→R18 β-id         none
    L20→L21 β-reveal-⇒   R18→R20 twice        as L7→L8
    L21→L22 β-⇒          R20→R21 β-⇒          none
    L22→L23 β            R21→R22 β            none
    L23→L24 tag-untag    R22→R23 tag-untag    none (α₂! against β₂!)
    L24→L25 c-r          R23→R25 c-r twice    as L11→L12
    L25→L26 β-id         R25→R26 β-id         none

(`c-r` is `conceal-reveal`.)  The key rows, written out:

* `L3`: `V[ℕ] ⟨id ℕ ↦ id ℕ⟩ ⊑ W′`.  By `⟨⟩⊑⟨⟩`, `⊑↑ᴿ` (for `s`), and
  then `V[ℕ] ⊑ P′ ↑ r ⦂ ℕ⇒ℕ ⊑ β₁⇒β₁` by the existing `•⊑` (`ℕ ⊑ ★`)
  on `V ⊑ P′ ↑ r` from the derivation of `J1`.
* `L4`: `(P₁ ↑ t₁) ⟨id ℕ ↦ id ℕ⟩ ⊑ W′`.  The relation adds `α₁⊑β₂`.
  Then `P₁ ⊑ P′ ⦂ α₁⇒α₁ ⊑ β₂⇒β₂` by `⟨⟩⊑⟨⟩`, and
  `P₁ ↑ t₁ ⊑ P′ ↑ r ⦂ ℕ⇒ℕ ⊑ β₁⇒β₁` by `↑⊑↑` with `ℕ ⊑ β₁` by `⊑β★`.
  To produce this the simulation case for the left's `β-gen` must look
  through `•⊑` and `∀⊑↑ᴿ` to the `∀⊑ν` derivation of `V ⊑ P′`.
* `L8`: `a₁ ⊑ b₁ ⦂ α₁ ⊑ β₂`, read top down:

      3 ⊑ v3                          ⦂ ℕ ⊑ ★     ⊑⟨⟩ᴿ
      3 ⊑ v3 ↓ seal β₁ ★              ⦂ ℕ ⊑ β₁    ⊑↓ᴿ
      a₁ ⊑ v3 ↓ seal β₁ ★ ↓ seal β₂ β₁ ⦂ α₁ ⊑ β₂   ↓⊑↓ (α₁⊑β₂)

  This is the entry "after a right inst", `lseal α (rseal β₂ (rseal β₁
  D))`, of the logical relation (overview, "Codes", example 3), as a
  derivation.
* `L17`: `(P₂ ↑ t₂) ⟨id 𝔹 ↦ id 𝔹⟩ ⊑ W′` with `α₂⊑β₂` added beside
  `α₁⊑β₂`, as at `L4`.

Both copies of `W′` in `BR(W′)` are related to `Vl` by `J1`.  The first
copy's derivation is rebuilt at `L3` and `L4`, and the second copy's
at `L16` and `L17`; the two derivations are independent, so the second
instantiation does not need anything from the first.

**Right to left.**  The pairing of the table above, read the other
way, with the
right's steps that the left matches by zero steps: `R2` (needs `J0`,
by `⊑•★` and `⊑↑ᴿ`), `R3` (needs `J1`; from `J0` the simulation case
for the right's `β-gen` rebuilds `V ⊑ V[β₁]` at `∀⊑` as `V ⊑ P′ ↑ r`
over `∀⊑ν`), `R7`, `R12`, `R19` and `R24` (one-sided `⊑↓ᴿ` and `⊑↑ᴿ`
for the extra `β₁` conversions).  At `R5` the left catches up by
`L2 —↠ L6` (`β-∀`, `β-gen`, `β-id`, `β-⇒`).  I checked the
intermediate judgments for `R2`, `R3` and `R7`; the others mirror rows
of the table and were not written out.


# 6. Soundness tests of the new rules

A rule is sound if every pair it relates satisfies the simulation
properties, reachable or not.  I looked for related pairs that violate
the DGG.

**C1: `⊑β★` with `⊑↓ᴿ` (counterexample).**  Right store
`β₁ := ★`, `Ψ = β₁★`:

    left   3 ⟨id ℕ⟩ ⟨ℕ!⟩ ⟨？ℕ⟩               —↠  3
    right  ((3⟨ℕ!⟩) ↓ seal β₁ ★) ⟨β₁!⟩ ⟨？ℕ⟩    —→  blame
                                       (tag-untag-bad: β₁ ≠ ℕ)

Derivation: `3⟨id ℕ⟩ ⊑ 3⟨ℕ!⟩ ⦂ ℕ ⊑ ★` by `⟨⟩⊑⟨⟩`; then
`⊑↓ᴿ` gives `ℕ ⊑ β₁` (by `⊑β★`); `⟨⟩⊑⟨⟩` with `ℕ! : ℕ ∼ ★` and
`β₁! : β₁ ∼ ★` gives `★ ⊑ ★`; `⟨⟩⊑⟨⟩` with `？ℕ` on both sides.  The
left returns `3` and the right blames, against DGG part 1.

**C2: `⊑β★` with `⊑⟨⟩ᴿ` (counterexample).**  Right store `β₁ := ★`, as in C1:

    left   3                         a value
    right  3 ⟨ℕ!⟩ ⟨？β₁⟩              —→  blame

Derivation: `3 ⊑ 3⟨ℕ!⟩ ⦂ ℕ ⊑ ★` by `⊑⟨⟩ᴿ`, then `⊑⟨⟩ᴿ` with
`？β₁ : ★ ∼ β₁` and `ℕ ⊑ β₁` by `⊑β★`.  This is the `Catchup`
counterexample of `notes/denotational-dgg.md` (Section 8, risk 4)
back again: there `X ⊑ Y` held for an unpaired `Y`; here `ℕ ⊑ β₁`
holds for an unpaired `β₁`.

Both counterexamples put an inst-name in a tag or a projection of a
right cast.  **GTSFImp's restrictions on `gen` do not block them**:
neither involves a `gen`.  What blocks them is an invariant on right
terms:

    InstUntagged:  no inst-name is the ground of a `!` or `？`
                   in a right cast.

With `InstUntagged` as a premise of `⟨⟩⊑⟨⟩` and `⊑⟨⟩ᴿ` (on the right
cast), C1 and C2 are not derivable.  Why reachable right terms satisfy
it (argument by inspection of the rules, not checked in Agda):
`β-inst` closes its cast body at `★`, so `X!` becomes `id ★` (overview
Section 3) and the body never names `β₁`.  The name `β₁` then occurs
only as the representation in `A⟪β₁↑★⟫` and as the type argument of
`V ⦂∀X.A [β₁]`.  From there it reaches a cast only by `β-∀`, which
substitutes into a `∀ᶜ` body, where `X` has mode `X∼X` and no gate
admits `X!` or `？X`; `β-gen`, `β-Λ` and the conversion rules allocate
a fresh name and use `β₁` only as its representation.

**C3: the cambridge26 shape (blocked by the `gen` restrictions).**  In
cambridge26, `3⟨ℕ!⟩⟨(★→★)?⟩` blames while `3⟨ℕ!⟩⟨να.(★→★)?;(α!→α?)⟩`
is a value, and its rules relate the two
([cambridge26-comparison.md](cambridge26-comparison.md), Section 3.3).
The GTSFImp counterpart of the second term would be
`3⟨ℕ!⟩ ⟨gen X. ？(X! ↦ ？X)⟩`, which is not typable: `gen` needs a
source type other than `★`, and `GenSafe` keeps `？` out of the top of
its body.  The only cast at `★ ∼ ∀X.X⇒X` projects first, so the left
blames too (comparison note, Section 3.2).  For a left
`M ⟨gen X. c⟩ ⊑ M′ ⟨c′⟩` related by `⟨⟩⊑⟨⟩` at `∀⊑ν`, the right cast
`c′` blames at once only if it starts with `？`, so `M′ : ★`; then
`M : A` with `A ≠ ★` and `A ⊑ ★`, so the right value is injected at
the ground of `A`.  In the shapes I tried (`A` a function type, `A` a
`∀` whose body is a function type) the projection of `c′` is at that
ground and succeeds.  No counterexample found; not a proof.

**C4: many-to-one names (no counterexample).**  With `α₁⊑β₂` and
`α₂⊑β₂` the rules relate

    left   a₁ ⟨α₁!⟩ ⟨？α₂⟩     —→  blame   (α₁ ≠ α₂)
    right  b₁ ⟨β₂!⟩ ⟨？β₂⟩     —→  b₁

The left blames and the right returns a value, which the DGG allows
(part 3).  The opposite, the left succeeding where the right blames,
needs one left name with two right partners, which `Ψ` forbids.  I
found no source of a one-to-many pairing: a right `inst` runs once per
run of the left's matching `∀ᶜ` cast, and a right `gen` allocates once
per instantiation, as the left does (inference, not verified).

**C5: `∀⊑ν` and `∀⊑↑ᴿ` (no counterexample).**  If the right gen-name
had a concrete representation, say `β := ℕ`, and the left instantiated
at `𝔹`, the pair would be wrong; `∀⊑↑ᴿ` excludes it by asking for an
inst-name or `★` as the representation, and `↑⊑↑` asks for `𝔹 ⊑ ℕ`,
which fails.

**C6: `⊑↑ᴿ`, `⊑↓ᴿ` (no counterexample).**  A right value of type
`β₁` is `W ↓ seal β₁ ★` (canonical forms), so the right's
`↑ unseal β₁ ★` always fires `conceal-reveal`; with `InstUntagged` a
right value at `β₁` has no other use.

**Summary of the tests.**

    rule      test                               result
    --------  ---------------------------------  -------------------------
    ⊑β★       C1 (with ⊑↓ᴿ), C2 (with ⊑⟨⟩ᴿ)      counterexamples; blocked
                                                 by InstUntagged
    ⊑⟨⟩ᴿ      C2                                 as above
    ⟨⟩⊑⟨⟩     C3, cambridge26 shape              blocked by A ≢ ★ and
      at ∀⊑ν                                     GenSafe (shapes tried)
    α⊑β, m:1  C4                                 only the left blames:
                                                 allowed
    ∀⊑ν,      C5                                 none found
      ∀⊑↑ᴿ
    ⊑↑ᴿ, ⊑↓ᴿ  C6                                 none found


# 7. Verdict, and comparison with the logical relation

**For O1: a simulation invariant exists**, with the naive relation of
Section 3 (cast-calculus precision, a many-to-one name correspondence,
two-sided conversions) plus `⊑β★`, `∀⊑ν`, `⊑⟨⟩ᴿ`, `⊑↑ᴿ`, `⊑↓ᴿ`,
`∀⊑↑ᴿ` and `⊑•★` (Section 5), restricted by `InstUntagged`.  The walk
of Section 5 matches all 26 left steps and all 26 right steps.  It was
done by hand; the rules and derivations are not mechanized.

**Why the simulation needs no replay.**  In the logical relation,
`Vl` and `W′` are related by their uses: the `∀⊑` clause quantifies
over every future instantiation of `Vl`, and the proof discharges it
from the hypothesis about `V` against `V`, a `∀⊑∀` clause that speaks
about a run of `V[β₁]` started from a world the proof picks.  The
second instantiation `f [𝔹]` needs that run to allocate `β₂` again,
which only a replay world (with `β₂` reserved) gives.  The simulation
never re-runs the right: `W′` is in the right's term, `V ⊑ P′` is a
syntactic fact about the value `P′` that the right's one `β-gen`
produced, and each copy of `W′` carries its own derivation.  The
many-to-one pairing is then just a non-injective map: the right's
`？β₂` accepts a value tagged `β₂` whether the matching left value is
tagged `α₁` or `α₂`.

**What the simulation pays instead.**

* A one-sided rule for every right-only reduction that can happen
  while the left waits: `β-inst` (`⊑•★`), `β-gen` (`∀⊑ν` with
  `∀⊑↑ᴿ`), the extra conversions at inst-names (`⊑↑ᴿ`, `⊑↓ᴿ`), and
  dropped or kept casts (`⊑⟨⟩ᴿ`).
* A `∀⊑ν` introduction for each pair of shapes "left `∀` value, right
  value instantiated at a gen-name".  O1 uses a `gen`-cast value
  against its instantiation, through `⟨⟩⊑⟨⟩`.  A variant with
  `ΛX. λy:X. y` as the argument on both sides (run by the evaluator:
  right `β-inst`, `β-Λ`, then no tags at all) needs a separate rule
  relating `ΛX. λy. y` to `λy. y` at `∀X.X⇒X ⊑ β₂⇒β₂`.  The logical
  relation covers all such shapes by one `∀⊑` clause.
* Inversion: the simulation case for a left `β-gen` must find the
  `∀⊑ν` derivation under `•⊑` and `∀⊑↑ᴿ` (row `L4`), and catch-up
  must invert related values.
* Invariants such as `InstUntagged`, which the rules relate around
  and which must be proved preserved by every step.

**Does it scale? (judgment, not a result).**  I expect not cheaply.
The soundness of `⟨⟩⊑⟨⟩` at the extended types is a syntactic
counterpart of the logical relation's cast lemma, over every pair of
eager casts whose types mention gen-names and inst-names; in
`proof/LR/` the cast lemma is already the largest part.  The one-sided
rules make inversion lemmas fragile: GTSFImp's own earlier simulation,
`proof/DGG/` ("version 2", about 92,000 lines per
[denotational-dgg.md](denotational-dgg.md), unfinished), recorded
machine-checked refutations of inversion lemmas around one-sided right
rules (`proof/DGG/PLAN.md`, "Background", `right-inj-inversion²`), and
its ledger stops at the `inst` catch-up (milestone M5, in progress)
with the one-step simulation (M7) not started.  That attempt aligned
left and right names through injective embeddings into a shared
center and moved one alignment at each conversion boundary
(`Rationale.md`, "Version-2 representation-directed wrappers"), rather
than allowing many-to-one pairs; whether it could express O1 was not
checked.


# 8. What was checked

* **By Agda's evaluator** (Agda 2.8.0, `Eval.evalRules` and
  `Eval.evalTerms` on `compileᴱ` of the source programs of Section 2):
  the compiled programs; the rule sequence and store changes of both
  runs (26 steps each); the evaluator's terms at the compiled
  programs, at `R2`, `R3`, `L4`, `L17` and the final values (`true`,
  `true ⟨𝔹!⟩`).  Also the rule sequences of the `ΛX. λy:X. y` variant
  (left 21 steps, right 21 steps; right `β-inst`, `β-Λ`).  The scratch
  module was deleted afterwards.
* **Read:** overview Sections 3, 5, 6, 8, 9, 10;
  `proof/LR/CastPrecision.agda` and `proof/LR/Precision.agda` (the
  rules and correspondences cited in Section 4);
  [cambridge26-comparison.md](cambridge26-comparison.md);
  `Rationale.md` (one-sided wrappers, version 2);
  `proof/DGG/PLAN.md` (top); `notes/denotational-dgg.md` (risk 4, the
  size of `proof/DGG`).  The cambridge26 source and the PolyUpDown and
  PolyConvert simulations were looked at only for their charters.
* **By hand, not mechanized:** the named transcription of the traces
  between the checked points; the break in Section 4; the rules, the
  walk and the derivations in Section 5; the counterexamples C1 and C2
  (each a two- or four-step reduction by the rules of overview
  Section 6) and the tests C3 to C6.
* **Not verified:** that reachable right terms satisfy `InstUntagged`;
  that no one-to-many pairing is needed; the right-to-left walk beyond
  `R2`, `R3` and `R7`; soundness of the repaired rules beyond O1.
