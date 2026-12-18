# The dynamic gradual guarantee for GTSFImp by a logical relation

Status: the syntactic layer is carried over and checked.  The relation
is designed on paper (Section 6), and its mechanization has started.

## 1. Goal and route

* **Goal.**  The dynamic gradual guarantee for GTSFImp's cast calculus.
  If closed programs `M ⊑ M′` (`M` more precise), then:
  * if `M` reduces to a value, `M′` reduces to a less precise value;
  * if `M` diverges, `M′` diverges;
  * if `M′` reduces to a value, `M` reduces to a more precise value or
    to `blame`;
  * if `M′` diverges, `M` diverges or reduces to `blame`.
* **Route: option (B)** of `notes/denotational-dgg.md`, Section 8c.
  * A binary, step-indexed, Kripke logical relation on the reduction
    semantics, in the style of New, Jamner and Ahmed's proof of
    graduality and parametricity for PolyGν
    (`papers/new2020-graduality-and-parametricity.pdf`).
  * The guarantee is the relation's fundamental lemma, read at closed
    programs.
* **Why not the denotational route.**  `notes/denotational-dgg.md`,
  Sections 8c–8f, on branch `gtsfimp-denotational` (PR #215):
  * soundness as subject expansion fails for `β-∀` (exact seal counts,
    then identity casts at `∀` types);
  * the repair, option (A), needs two term–denotation relations, one of
    them step-indexed, on top of the denotational guarantee relation;
  * (B) needs one relation.

## 2. Carried over from the denotational branch

The syntactic layer (step 1 of the old plan) is independent of the
denotation.  It moved from `Denot/` to `LR/` (now `proof/LR/`, with
the compiler at the top level), unchanged except for module names and
charters.

| file | content |
|---|---|
| `proof/LR/Precision.agda` | two-context type precision `Φ ⊢ A ⊑ B` |
| `proof/LR/PrecisionImp.agda` | it is contained in `Imprecision` (`forget`), and every `Imprecision` derivation comes from it (`back`) |
| `EagerCast.agda`, `TypeRenaming.agda`, `proof/LR/EagerCast.agda` | `eager`, the eager normal form of casts (top level: the compiler uses it); the predicate `Eager` and the theorem that `eager` meets it |
| `proof/LR/CastPrecision.agda` | cast-calculus term precision, the relation of the fundamental lemma |
| `Elaborate.agda`, `proof/LR/Elaboration.agda` | the compiler `compileᴱ` (top level: the guarantee is stated for it); the elaboration relation and the theorem that it preserves precision |
| `proof/LR/Meta.agda` | the syntactic layer's statements |

Only the compiler and what it computes with are at the top level: the
logical relation is a proof device, so the whole of it lives under
`proof/LR/` and the public statement (`GradualGuarantee.agda`, whose
conclusion is defined in `ObservationalPrecision.agda`) does not
mention it.

`notes/denotational-dgg.md` is copied unchanged as the record of the
design work.  Its section numbers are cited here and in the charters.

* **Two-context precision.**  The single-context `Imprecision` relates
  `X ⊑ X` for every variable, which admits the `Catchup` counterexample
  (`notes/denotational-dgg.md`, Section 8, risk 4).  The same problem
  would affect any relation that pairs left and right variables.
* **The eager normal form.**  Without it the left program can
  instantiate a paired variable before the right one does
  (`notes/denotational-dgg.md`, Section 8a, case 8).  This is about
  reduction, not about the denotation, so (B) needs it too.

## 3. What transfers from the denotational design

* **Which side creates seals** (Section 3).
  * Shared type applications create a store variable on both sides.
  * A left-only `Λ` or a left `inst` creates a left-only one.
  * A right `inst` while the left stays `∀` creates a right-only one,
    which never reaches the boundary.
* **Variable relations and tag relations** (Section 4).
  * The relation for a variable's contents belongs in a Reynolds
    environment.
  * The relation for values *tagged* with a variable at `★` belongs in
    the world.
  * Section 8b shows that keeping the contents relation in the world
    makes the world-change lemma false.
* **The `∀` clauses** (Section 5): `∀⊑∀`, `∀⊑` and `∀⊑★`, each choosing
  a tag relation existentially.
* **Paper checks of the new cases** (Section 6): left-only `Λ`, `gen`
  under a left-only type application, and a right `inst` while the left
  stays `∀`.
* **Cast monotonicity** (Section 8a): related values cast at related
  types are related.  In (B) this is the compatibility lemma for casts.
* **The world-change lemma** (Section 8b).

The step-indexed setting changes how the relations are *defined*:

* by the step index and the type, not by recursion on denotational
  values;
* with a later modality wherever a value is used after a step.

It does not change which seals are paired or which relation each one
carries.

## 4. Plan

1. **Design on paper.**
   * Worlds: the step index, the two store sizes, and the variable
     correspondences with their tag relations.
   * The value and expression relations.  As in New–Jamner–Ahmed,
     there are two expression relations, one counting steps on each
     side, because the guarantee is asymmetric in blame and divergence.
   * Check them against the cases of Section 3 above.
2. **Mechanize the worlds and the relations**, with monotonicity
   (Kripke and downward closure in the index).
3. **Compatibility lemmas:**
   * application, type application, primitives;
   * conversions (reveals and conceals);
   * casts (cast monotonicity, Section 8a);
   * the world-change lemma (Section 8b).
4. **The fundamental lemma** for `proof.LR.CastPrecision`.
5. **The dynamic gradual guarantee**, via `elaboration-preserves-precision`
   (`proof/LR/Meta.agda`).

## 5. Open points

* **The `inst` variable.**  It is read as `★`: reduction substitutes
  `★` for it in the cast.  It is never tagged, so its world entry is
  irrelevant (the empty relation will do).  In the cast lemma it is a
  substitution-kind entry at `★` (Section 6.4).
* **Blame on the left.**  The left may blame where the right does not.
  This is the asymmetry the two expression relations encode.
* **Mixed indexing.**  Section 8a's monotonicity argument was by
  induction on the cast.  In the step-indexed setting the induction is
  on the cast, nested inside the step index.

## 6. The relation (paper design)

Written in the first design session.  Notation: `d ∈ {≺, ≻}` is the
direction.  `≺` counts the left program's steps, `≻` the right
program's, as in New–Jamner–Ahmed.  `n` is the stage (the step index).

**Superseded in part.**  Section 6.11 replaces semantic relations with
descriptors, because Agda with `--safe` has no impredicative universe
for them.  This affects 6.1, 6.3, the staged worlds of 6.10, and the
type of `R` in 6.5.  The rest stands.

### 6.1 Why semantic relations, and why staged worlds

* **Two kinds of relation are needed** (Section 3 above, and
  `notes/denotational-dgg.md`, Section 8b):
  * a *relation* for each type variable of the precision
    derivation, in `δ`.  This is the relational interpretation of a
    type variable in a Reynolds environment (Ahmed's `R` in
    `ρ(α) = (τ₁, τ₂, R)`, with `𝒱⟦α⟧ρ = ρ(α).R`); in Agda it is
    `rel δ X : VarRel`;
  * a *tag relation* for each left store variable, in the world, read
    by the `★` clause.
* **Both are semantic**, as in PolyGν: families of sets of
  world–term–term triples.
* **The syntactic alternative fails.** Making both closed descriptors
  (the old note's `◁σ`, `▷σ′`, `tag G`) does not give a well-founded
  definition:
  * a `∀⊑` clause in `≻` relates a left-only instantiation while the
    right takes no step, so the stage does not drop;
  * the body's relation for the new variable would then be interpreted at
    the same stage by a descriptor of arbitrary size.
* **With semantic relations (`sem`)**, the value relation is defined by
  recursion on the precision derivation.  The stage drops only at the `★`
  clause's function and `∀★` grounds, which are guarded.
* **Worlds are staged.**  Semantic tag relations make worlds contain
  relations about worlds.  As in PolyGν, a world of stage `n` holds
  tag relations only at stages `k < n`.

### 6.2 Steps

* `M —→ᵏ[ χs ] N`: exactly `k` steps of `_—→[_]_`, every step counted,
  pure or store-changing.  `χs` composes into an order-preserving
  embedding of the old store into the new one.
* Reduction never reads the store's contents (`Reduction.agda`), so a
  store is just its size `Δ`.

### 6.3 Worlds

* `W n`, a world of stage `n`:
  * the two store sizes `ΔL`, `ΔR`;
  * `tag : TyVar ΔL → Tags n`, where `Tags n` is a relation at each
    stage `k < n`, and a relation at stage `k` is
    `Rel k = (w : W k) → Term (ΔL w) → Term (ΔR w) → Set`.
* Right store variables have no entries: no clause consults them.
* **Restriction.**  `⌊ w ⌋ₖ` for `k ≤ n` drops the tag relations at
  stages `≥ k`.
* **Extension.**  For `w′ : W n′` and `w : W n`, `w′ ⊒ w` holds when:
  * `n′ ≤ n`;
  * there are order-preserving embeddings `ρL : ΔL ↪ ΔL′` and
    `ρR : ΔR ↪ ΔR′`;
  * `tag w′ (ρL X) = ⌊ tag w X ⌋ₙ′` for every `X`.

  Strict extension `w′ ⊐ w` adds `n′ < n`.
* **`RelΩ`** is a relation at every stage, `(k : ℕ) → Rel k`.  It is
  *monotone* when it is closed under extension, with the terms renamed
  by `ρL`, `ρR`.  Every relation and tag relation is required to be
  monotone.
* **Later.**  `(▷ R)` at stage `0` is everything, and at stage `k + 1`
  in world `w` it is `R` at stage `k` in `⌊ w ⌋ₖ`.

### 6.4 Interpretations

For `Φ : Corr Δ Δ′` and a world with stores `ΔL`, `ΔR`, an
interpretation `δ` has:
* `δl : TyVar Δ → Ty ΔL` and `δr : TyVar Δ′ → Ty ΔR`;
* `ρ : TyVar Δ → RelΩ`, the relation of each left variable.  It
  is ignored for `dead` variables.

An entry is of one of two kinds; the kind matters only for validity:
* **Store-variable kind**: `δl X = ＇ Xl` (and `δr Y = ＇ Xr` when `X`
  is paired with `Y`).  Values at `X` are sealed: `V ↓ seal Xl _`.
* **Substitution kind**: `δl X = T` for any type.  Values at `X` are
  `T`-values.  This is the bound variable of a type application after
  its reveal.

**Validity of `δ` in `w`** ties store-variable entries to the world's
tag relations, so that projections at those variables read the relation
relation back:
* **paired `X ↔ Y`:** `tag Xl` relates `(Wl , Vr)` exactly when
  `Vr = Wr ⟨ (＇ Xr) ! ⟩` and `ρ X` relates `(Wl , Wr)`;
* **left-only `X`, in `≺`:** `tag Xl = ρ X`;
* **left-only `X`, in `≻`:** `ρ X = ▷ (tag Xl)`.  The relation is guarded
  (Section 6.6).

The fundamental lemma is stated for interpretations of store-variable
kind that are valid.  Its `δl` and `δr` are then order-preserving
embeddings into the store: the term's type variables are the store
variables of the `Λ`s that enclose it, allocated outermost first.  So
the term is closed by `renameᵗᵐ`, and no type substitution of terms is
needed.  Substitution-kind entries occur only in the `∀` clauses and
in the cast lemma under `∀ᶜ` and `inst`.

### 6.5 The value relation `𝒱ᵈₙ⟦ p ⟧ δ w Vl Vr`

By recursion on `p : Φ ⊢ A ⊑ A′`.  `↑` transports along an
extension; `δ[0 ↦ e]` extends the interpretation.

* **`ι⊑ι`:** `Vl = Vr = $ κ`.
* **`X⊑Y`, `X⊑★`:** the relation, `ρ X n w Vl Vr`.
* **`★⊑★`:** both are ground injections, `Vl = Wl ⟨ Gl ! ⟩` and
  `Vr = Wr ⟨ Gr ! ⟩`, and by `Gl`:
  * `‵ ι`: `Gr = ‵ ι` and `Wl = Wr = $ κ`;
  * `★⇒★`: `Gr = ★⇒★` and `▷ 𝒱⟦ ★⇒★ ⊑ ★⇒★ ⟧ (Wl , Wr)`;
  * `∀★`: `Gr = ∀★` and `▷ 𝒱⟦ ∀★ ⊑ ∀★ ⟧ (Wl , Wr)`;
  * `＇ Xl`: `tag Xl`, at stage `n − 1` in `⌊ w ⌋`, relates `(Wl , Vr)`.
* **`⇒⊑⇒ p₁ p₂`:** for every `w′ ⊒ w` and every `Wl`, `Wr` with
  `𝒱⟦ p₁ ⟧ δ↑ w′ Wl Wr`:
  `ℰ⟦ p₂ ⟧ δ↑ w′ (Vl↑ · Wl) (Vr↑ · Wr)`.
* **`⇒⊑★ p₁ p₂`:** `Vr = Wr ⟨ (★⇒★) ! ⟩`, and the `⇒⊑⇒` clause on
  `p₁`, `p₂` relates `(Vl , Wr)`.  In `≻`, under `▷`.
* **`ι⊑★`:** `Vr = $ κ ⟨ ι ! ⟩` and `Vl = $ κ`.  In `≻`, under `▷`.
* **`∀⊑∀ p`:** for every `w′ ⊒ w`, types `T` and `T′`, and monotone,
  identity-closed `R`:
  `ℰ⟦ p ⟧ δ↑[0 ↦ (T , T′ , R)] w′ (Vl↑ ⦂∀ _ [ T ]) (Vr↑ ⦂∀ _ [ T′ ])`.
* **`∀⊑ p`** (`∀A ⊑ B`): for every `w′ ⊒ w`, type `T` and relation `R`:
  `ℰ⟦ p ⟧ δ↑[0 ↦ (T , R)] w′ (Vl↑ ⦂∀ _ [ T ]) Vr↑`.  In `≻`:
  * `R` ranges over guarded relations `▷ R′`;
  * when `B = ★`, the extension is strict.  (Superseded as
    mechanized: the clause is read at the same stage and the new
    variable's relation one stage down; and it says which ground the right
    is injected at.  Section 7, "F1 and F2".)
* **`∀★⊑★` and `∀⊑★ p`:** `Vr = Wr ⟨ ∀★ ! ⟩`, and the `∀⊑∀` clause
  (with a `dead` variable for `∀⊑★`) relates `(Vl , Wr)`.  In `≻`,
  under `▷`.  As mechanized (Section 7, "`？` at ground `∀★`"), both
  instantiate at a descriptor's two types, and the two-context
  precision has one rule for the two: `∀⊑★` has no side condition, so
  `∀X.★ ⊑ ★` is `∀⊑★ ★⊑★`.  Its clause (`allDeadStar`) at `★⊑★` is
  also `★`'s `∀★` payload.
* **`bot-elim`, `bot⊑★`:** empty, because no closed value has type
  `∀X.X`.

Two side conditions:

* **Identity-closed `R`.**  If `R` relates `(V , V′)`, then
  `V ⟨ refl∼ T ⟩` and `V′ ⟨ refl∼ T′ ⟩` are related by the expression
  relation at `R`.
  * The cast lemma under `∀ᶜ` needs this: `β-∀` substitutes `refl∼ T`
    for `id (＇ X)` (`Consistency.agda`, `_[_]ᶜ`).
  * The fundamental lemma instantiates `R = 𝒱⟦ q ⟧`, which is
    identity-closed by the identity-cast lemma.
* **Well-founded.**
  * The recursion is structural in `p`, except at the `★⊑★` grounds
    `★⇒★` and `∀★`, which go to stage `n − 1`.
  * The function and `∀` clauses reach `ℰ`, which reaches `𝒱` on a
    subterm of `p` at a stage `n′ ≤ n`.
  * So the order is lexicographic in `(n , p)`.  Section 6.10 gives the
    Agda encoding.

### 6.6 The guard convention for `≻`

**Rule.**  In `≻`, every relation whose right type is `★` is guarded:
its stage-`n` content depends only on stage `n − 1`.  (Refined by
"The wrapper rule" in Section 7: exactly one stage per run of counted
wrappers, charged where they are peeled.)

**Why.**  In `≻` the left's steps are not counted.  Left-only
operations happen at precisions whose right type is `★`, and they leave
the right side unchanged: a left-only projection `?X`, a reveal, or an
instantiation.  So they must take a related pair at stage `n` to a
related pair at stage `n`.

**Checked on paper:** the `gen` example of the old note's Section 6.
* Left `(f ⟨ gen (X! ↦ ?X) ⟩) [C]` against right `f : ★ → ★`, related
  by `∀⊑` and `•⊑`, with `q : C ⊑ ★`.
* The left creates a left-only `Xl` and chooses `tag Xl = R′`, where
  `R′` is the guarded core of `R = 𝒱≻⟦ q ⟧ = ▷ R′`.  The relation for `X`
  is `R` (validity in `≻`).
* An argument related at the relation, in stage `n`, is tagged by the left
  alone with `X!`.  The `★⊑★` clause at stage `n` reads `tag Xl` at
  `n − 1`, that is `R′` at `n − 1`, which is `R` at `n`: the same.  No
  step was needed.
* `f` runs on both sides (the right's steps lower the stage).  The
  left's `?X` turns the `★⊑★` relation at some `m` back into the relation
  at `m`, again without a step.  The left's reveal leaves the relation
  unchanged.
* If `f` returns some other `★` value, the left's `?X` blames, which
  `ℰ≻` allows.

**`R = 𝒱≻⟦ q ⟧` is guarded for every `q : T ⊑ ★`**, case by case:
* `★⊑★`: every ground reads stage `n − 1`; constants have no content;
* `ι⊑★`, `⇒⊑★`, `∀★⊑★`, `∀⊑★`: guarded by Section 6.5;
* `X⊑★`: the relation is guarded by validity, or quantified guarded;
* `∀⊑` into `★`: the new variable's relation is read one stage down
  (Section 7, "F1 and F2");
* `bot⊑★`: empty.

**In `≺`** nothing extra is needed.  Left-only operations are counted
there, and right-only operations (a right `inst` while the left stays
`∀`) are not counted but need no guard, because `≺` lets the right
take any number of steps.

### 6.7 The expression relations

* `ℰ≺ₙ⟦ p ⟧ δ w Ml Mr` holds when one of these does:
  * `Ml` takes `n` steps (it runs out);
  * `Ml` reaches `blame` in fewer than `n` steps;
  * `Ml` reaches a value `Vl` in `k ≤ n` steps and `Mr` reaches a value
    `Vr` in any number of steps, and there is a world
    `w′ : W (n − k)` with `w′ ⊒ w`, whose stores and embeddings are
    those of the two reductions, such that `𝒱≺ₙ₋ₖ⟦ p ⟧ δ↑ w′ Vl Vr`.
* `ℰ≻ₙ` is the mirror, with two differences:
  * it counts the right's steps;
  * `Ml` reaching `blame` in *any* number of steps is always allowed.
* A right `blame` is allowed in neither relation unless the left also
  blames.
* At stage `0` both relations hold trivially, because the counted side
  has taken zero steps.

### 6.8 The theorems

* **Fundamental lemma.**  Let `Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ A′ ∶ p`.  Then for
  every direction, stage `n`, world `w`, valid store-variable-kind `δ`
  and pair of closing substitutions related at `γ`:

      ℰᵈₙ⟦ p ⟧ δ w (M closed on the left) (M′ closed on the right)

  Here "closed" means renamed by `δl` (or `δr`), then substituted.
* **The dynamic gradual guarantee** for closed programs.  Instantiate
  at `Φ = []`, `γ = []`, the empty world, and every `n`:
  * `ℰ≺ₙ` for `n` larger than the left's step count: if the left
    reduces to a value, the right reduces to a related value;
  * `ℰ≻ₙ` the same way: if the right reduces to a value, the left
    reduces to a related value or to `blame`.

  The two divergence clauses are the contrapositives.  Source programs
  reach this through `elaboration-preserves-precision`
  (`proof/LR/Meta.agda`).  Whether the divergence clauses need determinism
  of reduction is still to be checked.

### 6.9 Lemmas, in dependency order

1. **Worlds:** restriction composes; extension is reflexive and
   transitive.
2. **Monotonicity:** `𝒱` and `ℰ` are Kripke-monotone (including
   downward closure in the stage), given monotone relation and tag
   relations.
3. **Expression lemmas:**
   * values are expressions;
   * backward reduction, with stage bookkeeping;
   * the bind lemma for evaluation contexts.
4. **Uniqueness** of two-context precision derivations, and the
   **substitution lemma**:
   `𝒱⟦ p ⟧ δ[0 ↦ (T , T′ , 𝒱⟦ q ⟧ δ)] = 𝒱⟦ r ⟧ δ` for the
   `r : A [ T ] ⊑ B [ T′ ]` that `•⊑•` carries.
5. **Conversions.**  A reveal turns a store-variable entry into a
   substitution entry; a conceal turns it back.  This is the two-sided
   conversion lemma of the old note's Section 7, with one-sided
   variants.
6. **The identity-cast lemma** (`refl∼ T` is related to the identity).
7. **The cast lemma** (cast monotonicity, old note Section 8a, cases
   1–8), with the world-change lemma (old note Section 8b) as its
   `∀ᶜ`/`inst` and `∀ᶜ`/`gen` cases.
8. **Compatibility lemmas** for each rule of `proof.LR.CastPrecision`.
9. **The fundamental lemma**, then the guarantee.

### 6.10 The Agda encoding

* **Staged worlds**, by mutual recursion on the stage:

      W n          = Σ ΔL ΔR . (TyVar ΔL → Tags n)
      Tags zero    = ⊤
      Tags (suc n) = Tags n × Rel n
      Rel n        = (w : W n) → Term (ΔL w) → Term (ΔR w) → Set

  The calls are `W n → Tags n` and `Tags (suc n) → W n`, `Tags n`.
  Every cycle drops the stage.
* **The relations.**  `𝒱` and `ℰ` are mutual, by lexicographic
  recursion on the stage and the derivation.
  * `ℰ`'s future world lives at a stage `n′` given with a proof of
    `n′ ≤′ n`.
  * A helper defined by recursion on that proof calls `𝒱` at `n` (on
    a smaller derivation) for `≤′-refl`, and steps down the stage for
    `≤′-step`.
  * So every call is structural.
* **Directions** are a parameter `d`.  The clauses that differ are the
  `▷` guards of Section 6.5 and the step-counting side in `ℰ`.

### 6.11 Revision during mechanization: descriptors, not semantic relations

Found when writing the definitions in Agda.  It supersedes Sections 6.1
and 6.3, the staged worlds of 6.10, and the semantic `R` of the `∀`
clauses in 6.5.  The mechanized definitions are in `proof/LR/Desc.agda`,
`proof/LR/World.agda` and `proof/LR/Relation.agda`, and they pass `--safe`,
including the termination check.

**The obstacle.**  The `∀` clauses quantify over relations, and the
fundamental lemma instantiates them with `𝒱⟦ q ⟧`.
* A relation valued in `Set`, quantified inside a definition of type
  `Set`, lands in `Set₁`.  So `𝒱⟦ q ⟧` is not one of the relations
  quantified over.
* PolyGν's proof is on paper, in set theory, where this does not arise.
* Agda with `--safe` has no impredicative universe to put the relations
  in.  Worlds that hold semantic relations about worlds would have the
  same problem.

**The fix: quantify over syntax, interpret below the stage.**
* **Descriptors** (`proof.LR.Desc`).  A descriptor is a two-context precision
  derivation with an environment.
  * The environment gives each left variable an *entry*: a nonempty
    list of left seals, a list of right seals, and a descriptor for the
    contents.
  * Descriptors are first-order syntax in `Set`.
  * They express everything the old note's descriptors did (`◁σ`,
    `▷σ′`, `tag`), for example the case-6 relation `seals σ [] [β′, α′] q₀`.
* **The `∀` clauses quantify over descriptors.**  The new variable's
  relation is *semantic*: the clause builds it from the descriptor, by calls
  at stages below the clause's own, and it is empty at the stages above.
  It is never read there, because the counted side steps before the body
  is compared.  Empty rather than trivial keeps the relation downward
  closed in the stage.
* **Interpretations** give each left variable either:
  * a syntactic entry, read on demand: the program's store variables,
    and the variables inside descriptors;
  * a semantic relation (`sem`): a type application's bound variable after its
    reveal.
* **Worlds are unstaged** (`proof.LR.World`).  A world has the two store sizes
  and a *tag descriptor* per left store variable: the right tag
  variable, if the right tags too, and an entry for the payloads.
  `World : Set`.
* **Relations are store-relative.**  A semantic relation (`sem`) built in one
  world is read in a later one through the embeddings of the stores (`RelΩ`).

**Well-foundedness** (the order Agda's termination checker accepts):
* Every entry has a left seal.  So it is read one stage down, or, in
  `≻` with no right seal (a left-only variable), by `G` at the same
  stage *after peeling the left term*.
* `G` (`≻` at a precision whose right type is `★`) reads stage `n − 1`,
  except through tags and entries, which peel the left term.  So the
  same-stage cycles among `G`, `star`, `entry` and the peeling functions
  shrink the left term.
* Within one stage, `𝒱` recurses on the precision derivation.  The
  generic expression closure `ℰᵍ` takes the value relation as an
  argument, so these calls are visible to the checker.
* The semantic relations (`sem`) and the stage-bounded helpers (`𝒱≤`, `𝒱<`,
  `G≤`, `Gᵇ≤`) recurse on `≤′` proofs.

**What stays the same:**
* the clauses of Section 6.5, except the type of `R`;
* the guard convention of Section 6.6, where `G` is the guarded
  relation;
* the expression relations of 6.7, the theorems of 6.8 and the lemma
  list of 6.9.

**Identity closure** is now a lemma about descriptors (lemma 6), not a
side condition of the `∀` clauses.  Quantifying over every descriptor
only strengthens the clauses.

## 7. Mechanization status and next steps

**Done** (all checked with `--safe` through `All.agda`):

| file | content |
|---|---|
| `proof/LR/Steps.agda` | counted reduction `M —→^ k [ χs ] N`; the store embedding of a reduction |
| `proof/LR/Desc.agda` | descriptors, entries, tags; their types; renaming |
| `proof/LR/World.agda` | worlds, extension, relations at a world `Rel`, store-relative relations `RelΩ`; definitions only |
| `proof/LR/Relation.agda` | interpretations; `𝒱`, `G`, the `★` relation, entries; `ℰᵍ` and `ℰ`, in both directions |
| `proof/LR/WorldProps.agda` | the lemmas about worlds: prefixes and runs (`steps`, `Steps-grows`), store contents (`StoreRen-steps`), the world after two reductions (`stepExt`); renaming laws for descriptors and tags; extension is reflexive and transitive |
| `proof/TermRename.agda` | `renameᵗᵐ π (renameᵗᵐ η M) ≡ renameᵗᵐ (π ∘↪ η) M` and `renameᵗᵐ id↪ᵗ M ≡ M`, without funext |
| `proof/LR/InterpProps.agda` | equivalence of interpretations `≈ᴵ`; transport along `⊒-refl` and `⊒-trans`; `𝒱`, `G` and `ℰ` respect `≈ᴵ` |
| `proof/LR/Monotone.agda` | world monotonicity and downward closure of `𝒱`, `G` and their helpers; the relation's own semantic relations (`sem`) are good |
| `proof/LR/Frame.agda`, `proof/LR/FrameProps.agda` | evaluation frames; reduction under a frame carries the frame along the store embedding |
| `proof/LR/Expression.agda` | values and left blame are related expressions; backward reduction; the bind lemma |
| `proof/LR/PrecisionUnique.agda` | two-context precision derivations are unique |
| `proof/LR/PrecisionSubst.agda` | renaming and substitution of precision derivations |
| `proof/LR/SubstLemma.agda` | the renaming and substitution lemmas for `𝒱`; the instances `𝒱-tyapp` (`•⊑•`) and `𝒱-tyappO` (`•⊑`) |
| `proof/LR/CastLemma.agda` | the cast lemma's statement; case 6 from its induction hypothesis and the obligations `Case6Ob`; the `id` cases |
| `proof/LR/Case6.agda` | the obligations `Case6Ob`, including the right-only reveal of α′ (`revealK`): case 6 from its induction hypothesis alone (`case6R`) |
| `proof/LR/CastCases.agda` | the cases without world change or induction hypothesis: source `∀X.X`, left `bot-intro`, the row of a left `id`; an `inst` never targets a variable, so no substitution sends its target to `★` (`instNotVar`, `instTgt≢★`, `subst∼-inst`) |
| `proof/LR/CastLemmaR.agda` | the right cast alone (rule `⊑⟨⟩`), at its one cast `？(id ★ ↦ id ★)`: `castLemmaR`, the right's untag (`projRF`) |
| `proof/LR/CastInduction.agda` | the induction on the casts' sizes: `CastLemma` from the open cases, the fields of `Rows` (`∀instOnly`, `genInstPair`); `rowInst`; the left `gen` row (`stepGen`, `stepGen!`) |
| `proof/LR/GroundAgree.agda` | ground agreement: casts keep a type's shape, precision relates shapes (`groundAgree`); grounds, the right's predicted ground (`injOf-fun`, `injOf-all`), `B ⊑ ★→★` |
| `proof/LR/CastCases4.agda` | the row `!` against `!` (`case!!`) |
| `proof/LR/CaseBFun.agda` | left `↦` against right `c′ !` and `？ c′` (`case↦!`, `case↦？`); any left cast into a function type against `c′ !` at `★⇒★` (`bang⇒`) |
| `proof/LR/CaseBProj.agda` | left `？` against right `？` (`case？？`) |
| `proof/LR/CaseBInst.agda` | any left cast against `c′ !` at `ι`, `∀★` (`bangι`, `bang∀`); left `inst` against `!` (`instι!`, shapes); the shapes for a left `∀ᶜ` (`allShape`) |
| `proof/LR/CaseBInj.agda` | (I1), (I2) and their converses: a left type below `★` lifted to its ground (`Lift`, `lift⇒`, `lift∀`); the right's injection (`injTop`) and projection (`projTop`); a dead variable read as paired (`dp`, `pairToDead`, `deadToPair`) |
| `proof/LR/CaseBAllInst.agda` | left `∀ᶜ` against right `inst`, X left-only, `∀⊑` to `∀⊑` (`∀instOnlyO`): case 6's replay around case 7's `MainO` core |
| `proof/LR/CaseBRows.agda` | any left cast against `c′ !` at `★⇒★`, `∀★` into a target of that shape (`bangO⇒`, `bangO∀`), and against `？ c′` from a source of that shape (`proj？F`, `proj？A`) |
| `proof/LR/Positions.agda` | positions of variables: a cast keeps an `X∼X` variable's positions (`keep→`, `keep←`); the impossible rows (`genAllPair`, `genAllOnly`, `instAllAll`, `crossPO`, `crossOP`, `instPair`) |
| `proof/LR/CaseAll.agda` | left `∀ᶜ` against right `∀ᶜ`: `∀⊑` to `∀⊑` (`caseAllOnly`), `∀⊑∀` to `∀⊑∀` from `SelfPair` (`caseAllPair`); against right `↦` (`caseAllFun`) |
| `proof/LR/DropId.agda` | dropping a right identity is not free in `≻` (counterexamples); the left cast alone at `↦` (`caseL↦`, `caseL↦★`) |
| `proof/LR/CastInductionL.agda` | the cast lemma with the left cast alone (`castLemmaL`), complete |
| `proof/LR/CaseLGen.agda` | the left `gen` alone into `∀⊑` (case 5, `caseLGen`): `β-gen` with α's entry as its tag, `LamOnly`, the hypothesis at the body; X's base cases (`NewVar`) |
| `proof/LR/CaseGenGen.agda` | case 1, left `gen` against right `gen` into `∀⊑∀` (`caseGenGen`): both `β-gen`, α tagged by α′ with its entry, `LamPair`, the hypothesis at the bodies; X's base cases (`NewVarP`); `VarI` under a variable paired on both sides at any modes (`VarI-extPV`) |
| `proof/LR/CaseGen.agda` | case 5 with the right in a frame (`MainGB`); against a right value cast (`caseGenVal`) and, replayed, a right `inst` (`caseGenInstO`, `replay0`) into `∀⊑`; `gen` against `∀ᶜ` into `∀⊑∀` impossible (`genAllPairR`); shapes (`genShape`, `projShape`) |
| `proof/LR/CaseInstInst.agda` | left `inst` against right `inst` at `∀⊑∀` (`caseInstInst`): both allocate (`allocLR`), the pair clause, the pair reveal, X := `★` (`SubI★★`), the hypothesis at the bodies opened at `★`; case 4 against a moving right cast (`caseInstOnly`) |
| `proof/LR/IdentityCastR.agda` | the right identity-cast lemma; the new paired variable's base case (`selfPairW`) |
| `proof/LR/Semantic.agda` | the semantic judgment `Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p`: closing (`close`), the fundamental lemma's interpretations (`FundI`), related substitutions (`𝒢`) |
| `proof/LR/CompatSubst.agda` | term-variable substitution: fusion laws without funext, the β law (`close-β`), closing and renaming (`close-ren`, `close-Λ`) |
| `proof/LR/CompatBase.agda` | `FundI` in futures and under a binder (`FundI-↑`, `FundI-pair`, `FundI-only`); `𝒢` in futures and down; the closed right term typed (`closeTyped`) |
| `proof/LR/CompatTerm.agda` | compatibility: `x⊑x`, `κ⊑κ`, `ƛ⊑ƛ`, `·⊑·`, `⊕⊑⊕` |
| `proof/LR/CompatCast.agda` | compatibility: `⟨⟩⊑⟨⟩` (the cast lemma's hypotheses at `FundI`, `hypF`, base cases `varFund`), `⊑⟨⟩` |
| `proof/LR/CompatLam.agda` | compatibility: `Λ⊑Λ` (`LamPair` at the bound variable's store entry) |
| `proof/LR/CompatTyApp.agda` | compatibility: `•⊑•` (`𝒱-tyapp`), `•⊑` (`𝒱-tyappO`, `Gᵇ-subst` into `★` in `≻`) |
| `proof/LR/CompatLamOnly.agda` | compatibility: `Λ⊑` (the core, the right's run, its replay at each clause; into `★`: `injSame`, slack 1 and `lowG`) |
| `proof/LR/Fundamental.agda` | the fundamental lemma: `fundamental`, term precision implies the semantic judgment |

**Renaming terms: how it is done.**
* Mode environments are vectors, `Env∼ Δ = Vec Var∼ Δ`, read with
  `μ ‼ X`, so terms are first-order data.  The only functions left in
  a cast are the `B ≢ ★` arguments of `inst` and `gen`, and these are
  definitionally equal because the library's `⊥` is proof irrelevant.
* Embeddings are canonical: `empty : zero ↪ᵗ zero`, and the embedding
  of the empty context into `Δ` is `ε↪ᵗ`, all skips.  It used to be
  `empty : zero ↪ᵗ Δ`, so `empty` and `skip empty` were two embeddings
  `0 ↪ᵗ 1` with the same action, and the laws failed on the nose:
  `skip empty ∘↪ empty = empty`, so `τ ∘↪ id↪ᵗ ≢ τ`, and renamed
  environments disagreed (`[X∼X]` against `[★∼X∼★]`).  With canonical
  embeddings `∘↪` is associative with unit `id↪ᵗ` (`proof/LR/WorldProps`).
* Casts with different endpoint types are compared by packing each with
  its endpoints (`⟪ c ⟫`) and using `_≡_`, at one fixed environment;
  no heterogeneous equality.  The gate evidence (`Ground`, `NonStar`,
  `NonVar`, `_∈ᵗ_`, `_⊢_∼★`, `_⊢★∼_`) is unique, so it does not matter
  which proof each side carries.

**Interpretations: how it is done.**
* `δ ≈ᴵ δ′`: the types agree pointwise; entry relations are equal; semantic
  relations imply each other at every stage, world and pair of embeddings.
* `(δ ↑ᴵ e) ↑ᴵ e′ ≈ᴵ δ ↑ᴵ ⊒-trans e′ e` and `δ ↑ᴵ ⊒-refl w ≈ᴵ δ`.  The
  semantic relations (`sem`) need associativity and right unit of `∘↪`, which
  is why embeddings had to be canonical.
* `𝒱-resp` and its helpers: one mutual induction mirroring `𝒱` and `G`,
  on the precision derivation and the stage.  Function arguments flip
  the equivalence (`≈ᴵ-sym`).  `ℰᵍ-map` shows the expression closure
  is monotone in its value relation.

**Monotonicity: how it is done** (`proof/LR/Monotone.agda`).
* World monotonicity: `𝒱 d n p w δ Vl Vr` gives
  `𝒱 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρR e) Vr)`; the
  same for `G`, `star`, tags, entries and contents.
* Downward closure: `n′ ≤ n` and `𝒱 d n p …` give `𝒱 d n′ p …`.
* The function and `∀` clauses need no induction: they quantify over
  futures and stages already, and composing extensions (`⊒-trans`,
  `↑ᴵ-trans`, `renameᵗᵐ-∘`) or re-proving the stage bound (the `≤′`
  proofs are irrelevant: `𝒱≤-cast`, `relBelow-≈`) does the rest.
* The rest is one mutual induction on the stage and the left term,
  mirroring the termination argument of the definitions (Section 6.11).
* Hypothesis `GoodI δ`: every semantic relation (`sem`) of `δ` is monotone and
  downward closed.  The relations the relation builds (`relBelow`,
  `relG`, `⊤Ω`) are good, by the two lemmas on the descriptors' own
  interpretations, which have only entry relations; so this is not a
  mutual induction after all.  `GoodI` is kept by transport and by
  the `ext*I` extensions.
* Not done: world monotonicity of `ℰᵍ`.  It needs renaming of
  reductions (`M —→^k [χs] N` along a store embedding), which
  `Reduction` does not have yet.  The fundamental lemma should not need
  it: it re-applies the lemma at the later world, using monotonicity of
  the value relation for the substitution.

**Expression lemmas: how it is done.**
* `ℰ-value`: related values are related expressions, by zero steps
  and the reflexive extension.  `ℰᵍ-blame`: left blame is related to
  anything (at stage 0 because the left has taken its 0 steps).
* Backward reduction (`ℰ-anti-≺`, `ℰ-anti-≻`): if the counted side
  takes `j` steps and the other side any number, and the results are
  related at stage `n₁` in the world of those reductions (any choice of
  tags `tags` satisfying the extension condition, `stepExt`), the
  originals are related at stage `j + n₁`.  The world of the composite
  reductions is the composite extension, up to `embedᶜˢ-++`.
* Frames (`proof.LR.Frame`): one-layer evaluation contexts with `plug` and
  `renameFrame`.  A step under a frame carries the frame along the
  step's embedding (`frame-step`).  The reduction rules carry a frame's
  parts with the store-change functions (`applyTerm`,
  `applyConsistency`, ...); these agree, as terms, with renaming along
  the embedding (`applyConsistency-rename` and friends, using
  `rename∼-cong` and `cast-cong` from `proof/TermRename`).
* The bind lemma (`ℰ-bind`): `ℰ` for `Ml, Mr` at `p`, and for every
  future world and lower stage, related values give related plugs at
  `q`; then the plugs are related at `q`.  The two frames are
  independent.  When the left blames in exactly its last counted step,
  the plugged term uses that step plus one more to blame, so it is in
  the "runs out" case instead.

**Uniqueness and substitution: how it is done.**
* Uniqueness (`⊑-unique`): induction on both derivations.  Two pairs
  of rules derive the same types: `∀⊑∀`/`∀⊑` (right type a `∀`) and
  `∀⊑`/`∀⊑★` (right type `★`).  `forget` maps them to different
  `Imprecision` rules, so `Imprecision`'s `⊑-unique` refutes them; no
  new disjointness argument was needed.
* Derivations are renamed (`renᵖ`) and substituted (`substᵖ`)
  structurally.  A renaming keeps pairs and left-only variables.  A
  substitution sends each paired `X ↔ Y` to a derivation of
  `σl X ⊑ σr Y`, and each left-only `X` to a derivation of `σl X ⊑ ★`.
  So every rule is kept except at the variables.  (`∀⊑★` has no
  side condition on its body, so a body `X` that the substitution
  sends to `★` needs no other rule: `∀⊑★ (X⊑★ x)` becomes
  `∀⊑★ ★⊑★`.)  `∀⊑` never has a
  variable on the right (`∀⊑-var⊥`), so the right type of a substituted
  `∀⊑` is `★` exactly when it was.
* The renaming lemma (`𝒱-ren`): `𝒱` at `renᵖ R p` under `δ₂` is `𝒱` at
  `p` under `δ₁`, when `δ₁` agrees with `δ₂` along the renaming.  The
  substitution lemma uses it for the weakenings under binders.
* The substitution lemma (`𝒱-subst`): `𝒱` at `substᵖ S p` under `δ₂` is
  `𝒱` at `p` under `δ₁`, at positive stages below a bound `N`, when
  `δ₁` agrees with `δ₂` (`SubI`):
  * on the types, through the substitution;
  * at every variable, in every future world and below `N` (positive
    stages only, for a left-only variable): the relation for `X` under `δ₁`
    is `𝒱` at the substituted derivation under `δ₂`.

  The bound is needed because the bound variable's semantic relation (`sem`)
  (`relBelow`) is empty from the clause's stage on.  Both lemmas are
  one induction mirroring `𝒱-resp`, giving both directions at once
  (`_⇔_`).
* **Stage 0.**  In `≻` a left-only variable's guarded relation (`relG`) is
  `G 0 = ⊤`, while `𝒱 ≻ 0` at its substitute may be empty (a left-only
  store variable needs a seal).  So the lemma is stated at positive
  stages.  This costs nothing: the expression relation at stage 0 holds
  outright (`ℰᵍ-zero`: every term runs 0 steps), and a value reached
  at stage 0 took all the counted steps, which is the first disjunct
  (`ℰᵍ-map⁺`: value relations need to agree at positive stages only).
  The function clause uses `ℰᵍ-pos` to get a positive stage for its
  argument.  The `G` and `∀` helpers hold at every stage.
* The instances, for `δ ≈ᴵ envI env envR` (the fundamental lemma's
  interpretations) and the descriptor `desc q env envR`; in every
  future world, at positive stages, the body at `p` with the clause's
  extension is related exactly when it is related at the rule's premise
  `r`, and uniqueness turns the substituted derivation into `r`:
  * `•⊑•` (`𝒱-tyapp`, `singleˢ`): below the `∀⊑∀` clause's stage `n′`.
  * `•⊑` (`𝒱-tyappO`, `singleOˢ`): below `n′` in `≺` (`relBelow`),
    up to `n′` in `≻` (`relG`); `onlyBound` gives the bound.  The
    right substitution is the identity, so the derivation is moved
    along `substᵗ-id`.

  In `≺` the bound `n′` is strict, so the compatibility lemma has to
  use that the left takes the type application's step before its value
  is read; the plan is to get that from backward reduction
  (`ℰ-anti-≺`).

**Conversions: design (in progress).**
* Two fixes to the definitions, found while designing the lemma:
  * `IsSeal X R s` checks the seal's representation type as well as its
    variable. `conceal-reveal` needs `(V ↓ seal X R) ↑ unseal X R`, so
    an entry that ignored `R` would relate sealed values on which the
    reveal gets stuck. An entry's representations are the next seal's
    variable, or the contents' type for the innermost seal (`repL`,
    `repR` in `proof.LR.Desc`).
  * `funRel` takes `Value` premises for the arguments. A converted
    function only steps (`β-reveal-⇒`) on a value argument, and the
    fundamental lemma only applies functions to values.
* The lemma (`proof/LR/ConvLemma.agda`):
  * The reveal turns values related under `δs` into values related
    under `δt`. Under `δs` the converted variable X is a store variable
    `α`; under `δt` it is its representation `R`. The conceal goes the
    other way.
  * X is paired (the right converts at its own store variable `α′`),
    left-only, or dead. A fourth mode, none, converts a store variable
    that no variable of `Φ` stands for.
  * Two mutual lemmas:
    * at derivations into `★`, where the right is not converted;
    * at the others. At a right type `★`, the right takes an identity
      step and the first lemma takes over.
  * Hypotheses (`ConvI`): `SealI` ties X's two relations. A sealed value
    is read below the bound; a value is sealed below the bound, or up
    to it in `≻` for a left-only X. The conceal needs the strict bound
    exactly when the counted side converts (`ConB`).
  * The function cases are shared (`FunConv`): two binds around the
    application (`app-core`). The induction hypotheses are passed as
    closures over every world and hypothesis record.
* **Fresh conversions.** A generated conversion walks the whole type,
  so it builds identity proxies where the variable does not occur:
  `〖 β , ℕ ↑ (ι→ι)→(ι→ι) 〗 = (id↑ ι ↦↓ id↓ ι) ↦↑ …`. This happens at
  run time: in `(Λα. Λβ. λx:α. x) [ι→ι] [ℕ]` the second instantiation
  reveals β over the first one's representation. In the lemma's `∀`
  cases, the bound variable's reveal passes over X's representation
  `R`, so a variable other than the converted one can have any type.
  * So every relation other than X's carries a closure hypothesis: it is
    closed under conversions at store variables fresh for its type.
    X's target relation carries one too, for the conversions of variables
    bound inside.
  * A store-variable relation is closed by one identity step. A descriptor
    relation (`relBelow`, `relG`) is closed by the lemma itself, in mode
    none, on the descriptor's derivation under its own interpretation,
    at a lower stage.
  * Well-foundedness: the lemma at stage `n` takes as an argument the
    closure of descriptor relations at every stage below `n` (an
    oracle), and the closure at all stages comes from strong
    induction on the stage (`<-rec`).
    * `relBelow` is read strictly below its clause's stage.
    * `relG` (`≻`, left-only) is read up to the clause's stage. `G`
      at stage `k + 1` reads its clauses at stage `k`, except at `★`,
      at a base type and at variables, where the conversion is an
      identity step. So closing `G` at stage `n` needs the oracle
      below `n` only.
  * The user chose this over changing `〖_,_↑_〗` to generate
    identities where the variable does not occur (a language change).
  * Why the closure is not a standalone identity lemma: an identity
    `∀` proxy is not an identity at run time. By `β-reveal-∀`,
    `(V ↑ ∀↑ c) ⦂∀ B [ A ]` steps to
    `((⇑V ⦂∀ C [ ＇0 ]) ↑ c) ↑ 〖 0 , ⇑A ↑ B 〗`: V is instantiated at
    the new store variable, and that variable is then revealed as A.
    Relating this to the unproxied `V ⦂∀ C [ A ]` is the `∀⊑∀` reveal
    in which only the left converts (a sealed descriptor on the left).
    So the closure needs the conversion lemma itself, at the same
    stage, and the two are proved together by stage induction.
* **Sealed descriptors in `∀⊑∀`.** Suppose the left converts and the
  right does not: X left-only or dead, or a fresh conversion with no
  right conversion. The body has a paired binder Y.
  * The left proxy instantiates V at a new store variable β and
    reveals it; the right instantiates `Vr` at the target's `Tr`
    directly.
  * So V's clause must be used with left type `＇ β` and right type
    `Tr`. The only descriptor of that shape has the entry
    `seals β [] [] c₀`. In `≻` an entry with no right seal reads its
    contents by `G`, which for a non-`★` derivation is one stage down.
  * The target relation (`relBelow c₀`) reads at the same stage, and the
    left's steps are not counted. The stage is lost, and the lemma
    fails for function contents.
  * The paper design quantified over semantic relations and could pick
    "sealed by β, contents at the same stage". Descriptors cannot
    express that: a syntactic entry read at the same stage breaks the
    definition's termination.
  * Fix: `allPair` quantifies over *sealed descriptors* `sdesc Xs Ys c`,
    lists of left and right seals around a descriptor. Their semantic
    relation peels the seals and then reads `relBelow c` at the same
    stage, which is well-founded because `relBelow` is stage-bounded.
    Empty lists give the old clause, so the substitution lemma's
    instances are unchanged.
  * The fundamental lemma's `Λ⊑Λ` case already handles prefixes: the
    bound variable's entry is `seals α Xs (α′ ∷ Ys) c`, since entries
    carry seal lists.
* **Status** (`proof/LR/ConvBase.agda`, `proof/LR/ConvLemma.agda`,
  `proof/LR/ConvMain.agda`, `proof/LR/ConvRight.agda`,
  `proof/LR/ConvClose.agda`; all in `All.agda`). Done:
  * the hypotheses (`ConvI`), their transport (`ConvI-↑`) and their
    extension under binders. The hypotheses carry fresh-conversion
    closure for both interpretations (`genP`/`genO` for the target,
    `genPS`/`genOS` for the source), because a conceal's instantiation
    reveals its new variable under the source interpretation;
  * the variable cases (`rev★-var`, `con★-var`, `rev-var`, `con-var`);
  * the function cases (`FunConv`);
  * the bound variable's hypotheses (`ConvI-newP`, `-newL`, `-newO`,
    `-newD`, from a `FreshI` interpretation) and seal hypotheses
    (`SealNewP`, and `SealNewO` for a left-only binder);
  * every `∀` case, reveal and conceal, per descriptor
    (`PairRev`, `PairRevL`, `PairCon`, `PairConL`, `OnlyRev`, `OnlyCon`,
    `DeadConv`), and at the value level (`PairV`, `OnlyV`, `DeadV`).
    `∀X.★ ⊑ ★` is the dead case at `★⊑★`;
  * the two lemmas, by induction on the precision derivation: at `★`
    (`rev★`, `con★`, the right not converted) and the main one
    (`revC`, `conC`; into `★` it is the lemma at `★` followed by the
    right's identity step). Both pass the termination checker;
  * the right-only lemma (below);
  * the closure oracle at every bound (`oracle-all`, `oracleR-all`,
    below).

  * the instances for the fundamental lemma's `Λ` cases (below).
* **Gap in the oracle: right-only closure.** The oracle must close every
  descriptor relation `relBelowS d le (sdesc Xs Ys c)` under fresh
  conversions on both sides (`FreshP d both`).
  * With both seal lists empty, this is the main lemma in mode none.
    With both nonempty, both sides take an identity step.
  * With right seals only, the right takes an identity step and the left
    converts the core: the main lemma in mode none, with no right
    conversion.
  * With left seals only (from `PairRevL`'s instantiation, `sealSL`),
    the left takes an identity step at its store variable and the
    right converts the core's right type. This needs the core relation
    closed under a conversion of the right alone, which neither lemma
    above gives: both always convert the left.
  * It is needed: in `ConvI-newP`, every other paired relation meets the new
    pair conversion (`fresh→convP` from `genP`), and a left-sealed relation
    there has a structural right type.
* **The right-only lemma** (`proof/LR/ConvRight.agda`, with
  `proof/LR/StarAgree.agda`). The right converts and the left does not
  move.
  * Why a separate lemma and not an optional left conversion in the main
    one: a proof where the left does not convert only ever creates
    right-only conversions, and the main lemma never creates any. So
    the two never mix, and the main lemma keeps its left side as a
    reveal, `Vl ↑ 〖 α , … 〗`, at every mode.
  * Modes: `r-pair` (X paired with Y, the right converts Y's store
    variable) and `r-none` (a fresh store variable, the closure case).
    The hypotheses `RConvI` mirror `ConvI` with the sides swapped; the
    other relations are closed under later right conversions (`FreshR`),
    and the clauses' relations through `OracleR`.
  * Into `★` the right takes an identity step, and the relation at a
    derivation into `★` reads only the left types and the left-only
    relations (`𝒱★-agree`), on which the two interpretations agree.
  * At `∀⊑∀` the right instantiates its proxy (one right store step,
    `antiR₁`) and the left's instantiation is read from the clause at
    the right-sealed descriptor `sdesc Xs (zero ∷ Ys) c`: the mirror of
    `PairRevL`. The closing conversion at the new variable is paired
    and right-only (`r-pair`, `RConvI-newR`, `SealNewR`).
  * At `∀⊑` the left instantiates and the clause relates the
    instantiation to the right value itself, so the right's conversion
    is one more frame (`OnlyVR`).
  * The oracle then has a third part: `FreshR` for clause relations, from
    `revR` on the core when the right is not sealed, and from the right's
    identity step when it is.
* **Two fixes to the definitions, found while proving the oracle.**
  * Well-formed descriptors. As first stated, the oracle was false. Take
    `c = desc (X⊑Y ↔-here) [ seals γ [] [] (desc ι⊑ι [] []) ] [ ι ⇒ ι ]`.
    Its relation relates `$3 ↓ seal γ ι` to `$3`, but a fresh right
    conversion at the right type `ι ⇒ ι` turns `$3` into the proxy
    `$3 ↑ (id ↦ id)`, which the contents `ι⊑ι` do not relate. So
    `allPair` now quantifies over well-formed descriptors only
    (`WFDesc` in `proof.LR.Desc`): each paired variable's entry is sealed on
    the right, outermost by the store variable its right type names.
    Entries never have an unsealed paired right side, so this is no
    loss: the fundamental lemma's `Λ⊑Λ` entries are
    `seals α Xs (α′ ∷ Ys) c` at right type `＇ α′`. `allOnly` needs no
    such condition, because its relations are only converted on the left.
  * The conceal's bound by mode (`ConM`, `ConRm`). The conceal lemmas
    asked for a strict bound, `k < N`, whenever the counted side
    converts. Only the converted variable's seal hypothesis needs that;
    in mode none no variable is converted, and the bound is now `k ≤ N`.
    With the strict bound, closing a clause relation at stage `k` needed
    the lemma at bound `k + 1`, whose oracle covers that same relation.
* **The closure oracle** (`proof/LR/ConvClose.agda`).
  * A descriptor's own relations are entries at store variables, so both
    lemmas apply to its derivation in mode none, and every hypothesis is
    an identity step (`Core`). The lemmas need a converted variable, so
    the derivation is first weakened by a dead one (`wk-deadᴿ`,
    `𝒱-ren`); a closed descriptor has no variable to convert.
  * A sealed side takes an identity step (`idL-rev`, `idR-rev`); seals
    on the other side are peeled one at a time around the descriptor's
    relation, by binding a seal frame (`wrapL`, `wrapR`).
  * In every future: a transported clause relation is the clause relation of
    the renamed descriptor (`relS-tr`), whose seals and entries are fresh
    for the new store variables (`FreshFor`).
  * The left-only relation in `≻` is `G` up to the clause's own stage
    (`GClose`). At stage `k + 1`, `G` at a derivation into `★` reads the
    clauses at stage `k`, which the lemmas' clauses convert at bound `k`
    (`StarG`); elsewhere `G` is the value relation at stage `k`, read by
    the main lemma at bound `k` (`shiftG`, using that the right, a
    value, takes no step), and stage 1 is a direct argument.
  * Induction on the bound (`oracle-all`): the relation at stage `k` uses
    the lemmas at bound `k`, whose oracle covers the stages below `k`.
* **The `Λ` instances** (`proof/LR/ConvLambda.agda`).
  * `(Λ V) ⦂∀ B [ T ]` allocates β and steps to `V ↑ 〖 β , T ↑ B 〗`.
    The fundamental lemma relates the bodies with the bound variable
    the store variable β, whose relation is its store entry: for `Λ⊑Λ` the
    entry `seals β Xs (β′ ∷ Ys) c`, for a left-only `Λ` the entry
    `seals β Xs [] c`, where `sdesc Xs Ys c` is the clause's descriptor.
  * `lamPair` and `lamOnly` turn that relation into the clause's: the
    main lemma's reveal at β (mode pair or left), with the hypotheses
    `ConvI-newP` and `ConvI-newO`. The world's new tags are parameters,
    for the fundamental lemma to choose.
  * The entry is the clause's relation with the new seals in front, read
    one stage up when its contents are read later (`entryP⇔`,
    `entryO⇔`). So its seal hypotheses (`SealEntryP`, `SealEntryO`) need
    no downward step, unlike the clause relations of `SealNewP`.
  * The fundamental lemma's interpretations, whose types are store
    variables, are closed under conversions (`FreshI-store`).
* **Plan for a `∀` case** (`∀⊑∀`, reveal; the others are alike).
  * Work at the function's world with an instantiating sealed descriptor
    `c₀`, then move to the clause's futures with `ConvI-↑`,
    `allPair-mono` and `allPair-down`.
  * The left steps `β-reveal-∀` to `((⇑V ⦂∀ C [＇0]) ↑ c) ↑ 〖0 , ⇑Tl ↑ Bt〗`.
    The annotation `Bt` must equal `c`'s target, which follows from
    `tyL` and `replaceTy-subst`.
  * The right steps the same way when it converts. Otherwise it is
    `Vr ⦂∀ … [Tr]` and does not move.
  * Use V's clause at the world `w₁` after the step (new store variable
    `β = 0`). The descriptor is `c₀` with `β` prepended to its left
    seals, and `β′` to its right seals when the right converts.
    * Inner bind: the α-conversion, from `ConvI-↑ (ConvI-extPair …)`.
    * Outer bind: the β-conversion, mode `m-pair ↔-here β′` or `m-left`.
      Its other variables' closure comes from `genP`/`genO`, using that β
      is new; its target relation's closure comes from the oracle.
  * When the right does not convert, first weaken the record to
    `rk = left`, because the new relation's right type `Tr` is arbitrary.
  * Finish by backward reduction (`ℰ-anti-≺`/`ℰ-anti-≻`) with the new
    tags.
* **Seal hypotheses, uniformly.**
  * Reveal: X's converted relation at stage k gives sealed values whose
    contents are related by its target relation at k − 1 when the counted
    side unseals (`≺`, or `≻` with the right converting), and at k
    otherwise.
  * Conceal: the target relation at k gives the converted relation at k, at
    the stages `ConB` allows.  Exception: in the right-only lemma in
    `≻`, at k − 1 (`SealR`; "The wrapper rule" below).
  * Modes: pair (the right converts), left (only the left converts; X
    paired or left-only), dead, and none.

**The cast lemma's world-change cases (paper sketch).** The cases of
the old note's Section 8a in which a side creates store variables, in
the terms of the descriptors.

* **Run-time facts.**
  * `∀ᶜ c` creates nothing: `(V ⟨∀ᶜ c⟩) ⦂∀ B [ T ]` steps to
    `(V ⦂∀ A [ T ]) ⟨ c [ T ]ᶜ ⟩`. `V ⟨∀ᶜ c⟩` is a value.
  * `inst c` acts at the cast: `V ⟨inst c⟩` allocates `α := ★`,
    instantiates `V` at `＇ α`, reveals α as `★`, and continues with
    `c [★/0]ᶜ`.
  * `gen c` acts at the type application: `(V ⟨gen c⟩) ⦂∀ B [ T ]`
    allocates `α := T`, applies the body cast `c`, in which α has mode
    `★∼X` (`α!` and `?α` at its positions), and reveals α as `T`.
    `V ⟨gen c⟩` is a value.
* **Case 4: left `inst`, X left-only, any right cast.** No world
  change.
  * At the cast, use the hypothesis's `∀⊑` clause at
    `sdesc [ α ] [] (desc ★⊑★ [] [])`.
  * The main lemma, mode left, reveals α as `★`. The substitution lemma
    turns `X ⊑ ★` at X's relation into `★ ⊑ ★`.
  * Then the induction hypothesis for `c [★/0]ᶜ` against the right cast.
  * In `≻` the left's termination comes from the clause, since the right
    is a value and takes no steps.
* **Case 5: left `gen` against a right non-`∀`, through `∀⊑`.** No new
  lemma.
  * The left allocates α with the tag `(nothing , seals α Xs [] c)`.
  * The body cast's `?α` reads that tag: a tag without a right variable
    is its entry, which is X's relation.
  * Then `lamOnly` reveals α.
  * `gen` against `gen` (case 1) is the same with the tag
    `(just α′ , seals α Xs (α′ ∷ Ys) c)` and `lamPair`.
* **Case 7: left `∀ᶜ`, right `gen`.** Both sides act at the type
  application, so there is no timing problem, but one definition is
  missing.
  * The hypothesis is the `∀⊑` clause, with X left-only. The right
    values at X's positions are `(Wr ↓ seal α′) ⟨ ＇ α′ ! ⟩`, so its
    relation must be "tagged α′, sealed α′, then the goal's descriptor".
  * **Gap D2: no descriptor peels a right tag.** Entries peel right
    seals. A right tag is read only through a world tag, and only when
    the left value is tagged too. Here the left value is not tagged.
  * Fix: the right list of a sealed descriptor holds *wrappers*, a seal
    or a tag at a store variable. The hypothesis's descriptor is then
    `sdesc Xs (tag α′ ∷ seal α′ ∷ Ys) c`, at right type `★`.
  * The cast lemma takes two interpretations, for its source and its
    target. They differ at the variables that `gen` binds on the right.
  * Its relation case at such a variable: `?α′` takes the tagged relation to
    `sdesc Xs (α′ ∷ Ys) c`. The right-only lemma, in mode `r-pair`, then
    reveals α′ as `Tr` and gives the goal's relation.
* **Case 6: left `∀ᶜ`, right `inst`.** The right instantiates at the
  cast, and the left only at each later type application.
  * **Obstacle O1: the right creates its variables before the left.**
    * It arises from related source programs
      (`proof/LR/TimingProbe.agda`, deleted; in git history, which checks the source precision
      derivation and runs the elaborated programs):

          G     = (λg:∀X.X→X. g) (λy:★. y)
          left  = (λf:∀X.X→X. (λn:ℕ. f [𝔹] true) (f [ℕ] 3)) G
          right = (λf:★→★.    (λn:★. f true)     (f 3))     G

    * `G` is `(λy:★. y) ⟨gen c⟩`. Each instantiation of it creates a
      variable, and its body cast `c` tags the argument with that
      variable (`X!`) and projects the result at it (`?X`).
    * Right: the argument cast is `inst`. Before `f` is used, it
      allocates α′ and instantiates `G` at α′, which allocates β′. The
      run allocates two variables, both while evaluating the argument.
      Both uses of `f` then run the one value W′.
    * Left: the argument is a value, and nothing is allocated. `f [ℕ]`
      allocates σ₁ and `f [𝔹]` allocates σ₂.
    * Inside `λy:★. y`, the left's `3 ⦂ σ₁` tagged `σ₁!` meets the
      right's argument tagged `β′!`, and later `true ⦂ σ₂` tagged `σ₂!`
      meets the right's argument tagged `β′!` again. The `★⊑★` clause
      reads the left's tag, so the world must give both σ₁ and σ₂ the
      tag `(just β′ , …)`.
    * The hypothesis's `∀⊑∀` clause (for `G` against `G`) compares each
      left instantiation with a new right instantiation `G ⦂∀ [＇ α′]`,
      run in the same later world. That run allocates a new variable β″,
      not β′, so it describes a different right value from W′.
    * Renaming β″ to β′ does not help: β′ is already σ₁'s partner, so
      this would merge two variables.
    * A `Λ` does not show the problem: its variable is never tagged,
      because `★` is not consistent with a `Λ`-bound variable. Only
      variables created by `gen` are tagged.
  * **Chains make it worse.** A right cast `inst (inst c″)` instantiates
    two binders at the cast. The left instantiates the inner one only
    after the outer one.
  * **Gap D1** (needed once O1 is solved; resolved, see "The cast
    lemma: statement and case 6" below).
    * The hypothesis's descriptor is `sdesc Xs [ α′ ] c`, at right type
      `＇ α′`. The pair clause needs it well formed.
    * α′'s representation is `★`, so `rightTy c ≡ ★`.
    * But `allOnly` quantifies over every sealed descriptor. Fix:
      `allOnly` quantifies over well-formed descriptors whose core has
      right type `★`. Every descriptor that the proofs pass to it already
      has that form (`•⊑`, the conversions, `lamOnly`).
  * **The rest of case 6.**
    * The right-only lemma, mode `r-pair`, reveals α′ as `★`, which
      leaves `sdesc Xs [] c`.
    * An instance of the substitution lemma reads "X paired with right
      type `★`" as "X left-only", at the same relation.
    * In `≺` that relation is the goal's `onlyRelS`. In `≻`, `relBelow`
      and `relG` agree below the bound at derivations into `★`, where
      `𝒱≻ = G`. So the hypothesis is used at bound `n + 1`, which the
      right's counted steps at the cast allow.
    * Then the induction hypothesis for `c [ T ]ᶜ` against `c′ [★/0]ᶜ`.
  * **Options for O1.**
    * **(W) Replay.** Worlds whose tags may name right variables not yet
      in the right store, and a `∀⊑∀` clause usable at a world with the
      left store of now and the right store of the cast.
      * The right's instantiation is then replayed from the same right
        store, so it allocates β′ itself.
      * This is the old note's "W′'s left list and right counter
        β′ = n′ + 1". It needs determinism of reduction, and it reworks
        `proof.LR.World`, the extensions and monotonicity.
    * **(R) Relocation.** A lemma: `ℰ` is unchanged when the right's own
      allocations happen earlier.
      * In the example it must merge β″ into β′, which σ₁ already uses.
      * A merge is not invertible, so the induction fails at function
        arguments, which the merged world can supply but the original
        world cannot.
    * **(F) Right first.** The `∀⊑∀` clause lets the right instantiate
      in an earlier world than the left.
      * This handles the example: σ₁ and σ₂ both meet the one W′.
      * It does not handle chains: the inner clause is reached only
        after the left's outer instantiation, later than the right's
        inner one.
    * Recommendation: (W). It is the mechanism the paper design used,
      and the only one of the three that handles chains without a merge.

**Design (W): replaying the right's early instantiations.**

* **Worlds reserve right variables.** A world has:
  * the left store `ΔL`;
  * the right *scope* `ΔR`;
  * the right *store* `ΘR`, embedded in the scope as its oldest
    variables (`ι : ΘR ↪ ΔR`);
  * tags over `ΔL` and the scope.

  The scope's variables outside the store are *reserved*: the right
  program has not allocated them yet, but tags may already name them.
  Ordinary worlds reserve nothing (`ΘR = ΔR`).
* **Right terms are store terms; everything else is in the scope.**
  * `𝒱` and `ℰ` relate a left term with a right term over the right
    store `ΘR`. Tags, descriptors, relations and interpretations are over
    the scope, as before.
  * A right seal or tag is read through `ι` (`IsSealᴿ`, `IsInjVarᴿ`):
    the store conversion's variable, embedded, is the scope variable
    the descriptor names.
  * So no lemma inverts a renaming of terms: a right term never has to
    be recognized as the image of a store term.
* **ℰ runs the right program in its store.**
  * An allocation takes the oldest reserved variable when there is one,
    and extends the scope otherwise (`Step1`, `Steps`). Both are
    order-preserving embeddings of the new store into the scope.
  * `Steps` is a relation, functional in the run; `Arrive` names the
    run's steps. So the right's allocations are fixed by the world; ℰ
    has no choice to make that could merge variables. Runs compose by
    composing their steps, with no rewriting of world scopes.
* **The `∀` clauses read store preimages (`PreTy`).**
  * The pair clause quantifies over the store preimages of its type
    argument `rightTyS c` and of the right annotation
    `substᵗ (extsᵗ δr) B`, and runs the right instantiation on them.
  * It is vacuous where either names a reserved variable. Such an
    instantiation cannot be the right program's yet.
  * The dead and `∀★` clauses take their right type argument in the
    store directly.
  * Monotonicity is unaffected: the preimages are read at the future the
    clause quantifies over, the same world for the hypothesis and the
    goal.
  * Contents of descriptors are *not* read through preimages. Example: a
    replay world reserves β′ while σ₁'s tag names β′. If the contents of
    that tag were vacuous at the replay world, releasing β′ would make
    them real, with nothing to support them, and monotonicity of `𝒱`
    would fail.
* **Extension** embeds the left store, the scope and the right store,
  compatibly with `ι` (`Coh`), and keeps the old tags.
  * A future may *release* reserved variables into the store. This is
    what happens when the program allocated them in the meantime.
  * The left store is never reserved: the left's allocations are always
    new.
* **Case 6 with replay.**
  * The right's cast-time run went from the world w₁ (right store `Θ₁`)
    to its value W′, allocating β′ (for a chain, more).
  * At a later world w′ the goal asks about a left instantiation
    against W′. Form the *replay world*: w′'s left store, scope and
    tags, with right store `Θ₁`. Everything allocated on the right
    since w₁, β′ first, is reserved there.
  * The replay world is a future of the hypothesis's world, so its
    `∀⊑∀` clause applies there.
  * The clause's right run `G ⦂∀ [＇ α′]` takes β′ itself. By
    determinism of reduction, it ends at the image of W′.
  * Releasing the remaining reserved variables gives back w′'s right
    store, and monotonicity of `𝒱` moves the result there.
  * For a chain, the inner clause is used the same way, inside the
    outer one's replay.
* **Where the proofs change.**
  * `proof.LR.World`, `_⊒_`, `Arrive`, `ℰᵍ` and the right term argument of
    every relation (done).
  * `proof.LR.Monotone`: right seals and tags through `Coh`.
  * `proof.LR.Expression`: backward reduction and the bind lemma, with
    `Steps`.
  * The conversion lemmas: the store invariant below.
  * New: determinism of reduction, and the replay world with its
    release.
* **Risk R1: newness of the right's allocated variable.** The conversion
  lemmas assume that a converted right variable is new for the relations
  it passes over (`NewRC`, and `nb′` in `ConvI-newP`).
  * Newness relative to the *relation's own world* still holds after a
    replay. The relations of the interpretation come from the hypothesis's
    world, older than every reserved variable. `ConvI-newP` uses only
    those, and the clause relation's closure under *later* conversions.
  * It can fail for a relation created in a replay world, which may name a
    reserved variable. That happens in a chain: the goal's descriptor
    for the outer binder, chosen at w′, may name the variable that the
    inner replay then allocates.
  * Expected way out: such a relation is passed over at the variable's
    right type, which is a store variable (`＇ α′`), where a conversion
    is an identity step. Checked below.
* **R1 on paper: the chain `inst (inst c″)`.**
  * At the cast the right allocates α₁′, β₁′ (outer binder), then α₂′,
    γ, β₂′ (inner binder: `inst`, the reveal proxy's instantiation,
    `gen`). Later the left instantiates the outer binder at w′, with the
    goal's descriptor c₁, and the inner one at a later w″.
  * Outer replay (store of the cast, everything since reserved): the
    hypothesis's clause runs both instantiations; the right takes β₁′.
    The right's whole cast-time continuation (reveal α₁′, the inner
    `inst`) then runs in the same replay world and takes α₂′, γ, β₂′ in
    order. The right's store stays in the past for all of its pending
    work, so the chain needs nothing more.
  * The left's inner instantiation, at w″, uses the inner hypothesis at
    a second replay world: w″'s left store, scope and tags, with the
    right store after the outer replay. It is a future of the world
    where the inner hypothesis holds.
  * The conversions at reserved variables (α₂′, γ, β₂′) pass over X's
    relation, built from c₁, which may name them. X's right type there is
    `＇ α₁′` (a store variable), and `★` after the reveal of α₁′. A right
    conversion at another variable is an identity step at both, so the
    relation needs no freshness. The left's part of the closure is the
    oracle at `rc = nothing`; the left never converts at a reserved
    variable.
  * So R1 holds, with two rules that keep reserved variables out of the
    types the right program runs at.
* **Rule 1: the clauses' right types are in the right store.** The
  `∀⊑∀` clause's `rightTyS c` and the dead clause's `T′` must name no
  reserved variable. In the definitions: `PreTy` and `T′ : Ty ΘR`.
  * Why: a right conversion at a reserved γ over a relation whose right type
    contains γ is not an identity. It would reveal γ inside the relation's
    values, and the clause could be false.
  * Then every relation's right type is in the store of the world where it
    was created, so it is older than every reserved variable of a later
    world.
  * The uses comply: case 6 uses `＇ α′`, `•⊑•` uses the program's types,
    and the conversion lemmas use the store variables they allocate.
* **Rule 2: a type application at a type that names a reserved variable
  is vacuous.** In the definitions: `PreTy` in the pair clause.
  * Such a term cannot be the right program's yet. It arises only inside
    a relation built from a descriptor that names a reserved variable.
* **Store invariant for the conversion lemmas.** When the right
  allocates, the new store variable is the oldest reserved scope
  variable γ. The conversion lemmas assume it is new for the
  interpretation's right types (`nb′`, and the right types unchanged by
  the conversion, in `ConvI-newP`).
  * Example: a scope of one variable γ, an empty store. The right
    allocates γ. If an interpretation's right type is `＇ γ`, then "γ is
    not an old scope variable" is false, and a conversion at γ changes
    that type.
  * Fix: the hypothesis that the interpretation's right types are in
    the store (each has a store preimage). It holds where the lemmas
    are used: the right types come from `rightTyS c` (Rule 1) and the
    program's types, both in the store of an older world.

* **Done: determinism and replay** (`proof/Reduction/Determinism.agda`,
  `proof/LR/Replay.agda`).
  * Determinism: a step's store change and result are unique (`det`);
    so are a counted run's (`det-steps`); a run stops at the first
    value (`value-run-stops`); two runs to values agree, in length too
    (`det-value-run`, and against an uncounted run `det-value-↠`).
  * Prefixes are unique; `Steps` is functional (`Steps-func`); with
    room for its allocations a run takes reserved variables only and
    keeps the scope (`replaySteps`, `replay-arrive`).
  * `replayW w p`: w's left store, scope and tags over an earlier
    store. `replay-⊒ e : replayW w′ (replayPre e) ⊒ w` for any
    `e : w′ ⊒ w`, with the store unchanged. `release`, `release-coh`:
    the later world is a future of the replay's arrival, along the
    extension's own store embedding. `𝒱-release`: the value relation
    moves across.
  * The expression relation across a replay (`ℰ-replay≻ᵛ`,
    `ℰ-replay≺ᵛ`): if the right ran `Mr` to `W` from the store Θ₁ in
    k₀ steps, then `ℰ` at the replay world over Θ₁ against `Mr` (at
    stage `k₀ + n` in `≻`, n in `≺`) gives `ℰ` at the later world
    against `renameᵗᵐ σ W` at stage n, where σ is the release's store
    embedding. By determinism the replay takes the run's steps, takes
    exactly the reserved variables the run allocated, and its arrival
    releases into the later world's arrival.
* **Gap G1 (resolved): extensions inserted scope variables below the
  newest.** `_⊒_` now has a field `grows : Grows ρR`: e's scope
  embedding is a prefix's (`proof.LR.World`), so the scope only grows at its
  new end. Every extension the proofs build grows (`Steps-grows` in
  `stepExt`, which `Arrive` uses, `Grows-id` in `⊒-refl`, `Grows-∘` in
  `⊒-trans`), so no proof changed beyond those three places.
  * Why (`NoGrowth` in `proof/LR/Replay.agda`): w₂ has scope and store
    `[α′ β′]`, the cast-time run from the store `[α′]` having allocated
    β′. Without the field, w′ with scope and store `[α′ γ β′]` and
    `ρR = ρS = keep (skip (keep empty))` (β′ ↦ 0, α′ ↦ 2) was a future
    of w₂; its `Coh` holds. Over the store `[α′]`, the reserved
    variables are γ and β′, and the replay of `bind ★` takes the oldest,
    γ. The replayed value names γ where `renameᵗᵐ (ρS e) W′` names β′,
    and the release along `ρS e` is not coherent (`no-release`).
* **Case 6, what remains.** The world bookkeeping is done
  (`ℰ-replay≻ᵛ`, `ℰ-replay≺ᵛ`, with `replay-⊒ (⊒-trans e e₂)` for the
  hypothesis, `replayPre e` for `room`, `ρS e` for σ and
  `release-coh e` for the coherence). Still to do, all inside the
  replay world:
  * the cast lemma's statement itself (nothing states it yet), so that
    case 6 has an induction hypothesis for `c [ T ]ᶜ` against
    `c′ [★/0]ᶜ`;
  * moving the `∀⊑∀` hypothesis from the cast's world to w₁, the world
    after the right's `bind ★` (monotonicity), and reading its clause
    at the replay world with the descriptor `sdesc Xs [ α′ ] c`
    (Gap D1: `allOnly` over well-formed descriptors with core right
    type `★`);
  * the right-only lemma, mode `r-pair`, revealing α′ as `★` at the
    replay world (an origin variant of `RConvI-newR` for this single
    level), then the substitution instance reading "X paired at right
    type `★`" as "X left-only";
  * the right's term at the replay world is the cast-time continuation
    `(⇑Vr ⦂∀ A [＇0]) ↑ 〖0 , ★ ↑ A〗 ⟨ c′ [★/0]ᶜ ⟩` itself (`ρS` of
    `replay-⊒` is the identity, `renameᵗᵐ-id`), so its run is the
    cast-time run and `ℰ-replay≻ᵛ` applies directly.
* **Case 6: a counterexample in ≺** (`proof/LR/Case6Probe.agda`, deleted; in git history). The
  cast lemma cannot be stated over `𝒱` alone: case 6 is false.
  * Types: `∀X.X→★ ⊑ ∀X.X→★` (`∀⊑∀`, X paired) to
    `∀X.X→★ ⊑ ★→★` (`∀⊑`). Casts, eager, at those types: left
    `∀ᶜ (id ↦ id)`, right `inst (？X ↦ id)`. Empty world, `closedI`.
  * Values: left `Λ ƛ x`, right `$ 0`. They are related by `𝒱 ≺ 1`:
    the `∀⊑∀` clause at stages `n′ ≤ 1` holds because the left's
    instantiation runs its one counted step (`Runs`), whatever the
    right does (`related`).
  * The casts are not related by `ℰ ≺ 1` (`unrelated`): the left cast
    gives a value in 0 steps, so the right must reach a value; it
    allocates α′ and then instantiates `$ 0`, which is stuck.
  * Cause: in case 6 only the right runs the value's instantiation, and
    in `≺` nothing bounds the right's run. The hypothesis's clause is
    also satisfied when the left runs out or blames, and then says
    nothing about the right.
  * `≻` has the same gap, with a left value whose every instantiation
    blames (not checked in Agda): the clause then holds against a stuck
    right, and the goal fails once the right is stuck within the stage.
  * What is missing is that the right value's instantiation reaches a
    value. Two ways to get it:
    * a hypothesis of the cast lemma at a right `inst`, discharged in
      the fundamental lemma by typing (preservation for the right
      program, and a lemma that instantiating a well-typed value of a
      `∀` type reaches a value; neither is in the repository);
    * or a conjunct of the `∀⊑∀` clause, a syntactic predicate on the
      right value whose instantiations reach values. Syntactic, so that
      renaming keeps it (world monotonicity of runs is not available).

**Typing the right** (done; `proof.LR.World`, `proof.LR.Relation`,
`proof/LR/Expression.agda`, `proof/TypeSafety/InstValue.agda`).

* **Why.** The counterexample above: `Λ ƛ x` against `$ 0` is in
  `𝒱 ≺ 1` at `∀X.X→★ ⊑ ∀X.X→★`, but under `∀ᶜ (id ↦ id)` against
  `inst (？X ↦ id)` the right is stuck. `$ 0` is not typed at
  `∀X.X→★`; a typed right value's instantiation reaches a value
  (`inst-value`, `inst-cast-value`). So the cast lemma assumes the
  right value typed.
* **Worlds record the right store's contents.** The typing judgement
  needs a `TyStore`: a conversion `V ↑ unseal α R` is typed only where
  the store binds α to R. A world now has `ΣR : TyStore storeR`.
  * Extension keeps every entry, renamed along `ρS` (`ΣR⊒`,
    `StoreRen`).
  * A run's arrival store is the run applied to the store
    (`applyStores χsR (ΣR w)` in `Arrive`, `StoreRen-steps`), so
    preservation types the run's results in exactly that store.
  * A replay world carries the earlier store's contents; its release
    needs the later world's store to contain the replay's arrival
    store, which holds when the later world is a future of the
    original run's arrival (the new hypothesis of `ℰ-replay≻ᵛ`,
    `ℰ-replay≺ᵛ`).
* **The conjunct.** `Typedᴿ w T M`: a store type T₀ with
  `T ≡ ι T₀` and `⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ T₀`. An existential,
  not `PreTy`: `PreTy` is not monotone, because a future may release a
  reserved variable that T names, and then demand typing that the
  earlier world never supplied. The existential moves along every
  extension (`Typedᴿ-mono`, by `Coh` and `typing-renameᵗ`).
* **Where it goes.**
  * In the function clause, on the argument: `funRel` quantifies over
    typed right arguments. This is the only place values enter a clause
    from outside; the fundamental lemma's `ƛ` case needs it to type
    the substituted body.
  * As a wrapper for the hypothesis of the cast lemma and the
    fundamental lemma's environments: `𝒱ᵀ = Typedᴿ × 𝒱`.
  * Not in every clause of `𝒱`, and not in `ℰ`. Results of runs are
    typed by preservation (`ℰᵍ-typed`, `ℰ-bind₂ᵀ`), payloads of
    injections by inversion of typing, and the instantiation clauses
    run typed terms when the value is typed. Putting it in every clause
    would make every producer of `𝒱` (all conversion cases,
    monotonicity, the substitution lemma, the oracle) prove typing,
    for nothing that the cast lemma or the fundamental lemma reads.
  * The left is not typed. Nothing found needs it: in case 6 the left
    is a value at the cast, and its instantiations are the clause's.
* **Cost in the conversion lemmas.** A converted function must convert
  its typed argument back: the argument of `Vr ↑ (c ↦↑ d)` is
  `Ur ↓ c`, typed only if the store binds the right's converted
  variable α′ to its representation R. So `ConvI` and `RConvI` carry
  `rcΣ : ΣR w ∋ α′ ⦂ R`, and `FreshP`, `FreshR` and the oracles take it
  as a hypothesis of their later conversions. Every real conversion
  has it: the right allocated α′ by `bind R` (`bind-Σ`).
* **The termination lemma** (`proof/TypeSafety/InstValue.agda`):
  for a typed value V : `∀ A` with A not a variable and `0 ∈ A`,
  `V ⦂∀ A [ ＇ X ]` and `V ⟨ inst c ⟩` reach values in k counted steps,
  without blame. Instantiation is only ever at variables, so the cast
  mass never grows; blame is ruled out because every cast applied in
  the run has `↦`, `∀ᶜ`, `inst` or safe `gen` at its top (`Top`).
  * This is what case 6 needs on the right in both directions: in `≺`
    the right must reach a value (the left is a value at the cast), in
    `≻` it must not be stuck or blame within the stage.
* **Was open for case 6:** the cast lemma's statement; done below.

**The cast lemma: statement and case 6** (`proof/LR/CastLemma.agda`).

* **Statement** (`CastLemma`, and `CastCase c c′` at two given casts):
  for eager casts `c : ν ⊢ C ∼ A` and `c′ : ν′ ⊢ C′ ∼ A′`, derivations
  `p : Φ ⊢ C ⊑ C′` and `r : Φ ⊢ A ⊑ A′`, a world w, an interpretation δ
  with hypotheses `h : CastHyp Φ d w δ ν ν′`, `PreB` for C′ and A′, and
  values with `𝒱ᵀ d n p w δ Vl Vr`:

      ℰ d n r w δ (Vl ⟨ subst∼ (sL h) c ⟩) (Vr ⟨ subst∼ (sR h) c′ ⟩)

  * `sL h : SubstEnv∼ ν νL (δl δ)`; `sR h : SubstEnv∼ ν′ νR (σR h)`
    with σR a store substitution, tied to δr only at C′ and A′.
  * `CastHyp` also carries what the cases need of δ, found by checking
    each case: GoodI (monotonicity, replay); closure of the relations under
    later conversions, left and both (`FreshP`, `FreshO`; the `∀` cases
    through the conversion lemmas) and right alone (`FreshR`; case 6's
    right-only reveal); and `VarI`, the lemma at the variables, in every
    future w″ of w (`CastHyp.var : ∀ e″ → VarI` at `δ ↑ᴵ e″`, with the
    environments renamed into w″ by `renAfter`, `renSE`).
  * Why in every future.  `VarI` at w alone quantifies over values
    related at w, and a relation may relate values that exist only later:
    a pair clause's relation whose descriptor seals with a left store
    variable β allocated after w relates `V ↑ 〖 β , … 〗` at w″ and
    nothing of that form at w.  Case 6 needs `VarI` at the old variables
    in the futures of its replay world, which is past such allocations.
    This changes the cast lemma's hypothesis, not the relation.
  * Why `VarI` is a hypothesis: at `id X` the world casts are
    `self sL X` and `self sR Y`, which only the caller knows.  The
    fundamental lemma's δ has store variables (identity casts, one
    `β-id` step); a `∀` case's induction hypothesis extends δ with an
    instantiated binder, whose `self` is `refl∼ T`: that is the
    identity-cast lemma (6.9, item 6) for the clause relation.
  * Induction measure for the assembly (not done): case 6's hypothesis
    is at `c₁` against `c₁′ [★/0]ᶜ`, so the measure is the sum of the
    two casts' sizes (`castSize-close-inst-≤`).
* **Gap D1, resolved.** `allOnly` quantifies over `OnlyS c`: `WFS c`
  and the core's derivation into `★` (`CoreStar`).
  * Example of the need.  Case 6 at the probe's types (left
    `∀ᶜ (id ↦ id)`, right `inst (？X ↦ id)`, `∀X.X→★ ⊑ ∀X.X→★` to
    `∀X.X→★ ⊑ ★→★`).  The goal's left-only clause is read at the goal's
    descriptor `sdesc Xs Ys c`, and the proof uses the hypothesis's pair
    clause at `sdesc Xs [ α′ ] c`, where α′ is the right's `bind ★`.
    The pair clause needs `WFS`, and α′'s seal has representation
    `rightTy c`, while the store binds α′ to `★`.  With
    `c = desc ι⊑ι [] []` (contents `$ 1` against `$ 1`), the clause
    would ask the right's values at α′ to be sealed at representation
    ι, but the right's reveal `〖 α′ , ★ ↑ _ 〗` unseals them only at
    `★`: no hypothesis gives that clause.
  * Every proof that passes a descriptor to the clause already passes
    one of that form (the conversions rename the core, `OnlyS-rename`);
    the change touched only the clause's producers and consumers.
* **Case 6** (module `Case6`): proved from the induction hypothesis and
  `Case6Ob`.  Proved here:
  * the right's world cast is `inst` (its target is not `★`:
    `only≢★`); its first step allocates α′ := `★` (`antiR₁`), and
    `inst-cast-value` with determinism gives the rest of its run to W′;
  * the arrival's `∀⊑` value is read clause by clause (`ℰ-runR`,
    `only→𝒱`, `allOnly-from`); in each, the left steps `β-∀` and the
    right's run is replayed from the store after α′ (`ℰ-stepReplay`);
  * inside the replay, the two casts are bound (`coreFrom`) and related
    by the induction hypothesis.
* **Two stage facts found while assembling it.**
  * `≻`: the replay is read at stage `s = k₀ + n′` (the right's k₀
    steps counted), above the clause's n′.  The new variable's relation must
    then be bounded by `s + 1`, not n′: at stages in `(n′, s]` the
    relation with bound n′ is empty, and a function in the body returning
    X-values would not be related.  The bound is lowered back to n′
    after the replay, at the stages up to n′ (`lowOnly`, the
    substitution lemma at an identity substitution).  The hypothesis is
    used at `s + 1 ≤ n`, which the right's allocation step allows.
  * `≺`: the left's `β-∀` step is counted, so the replay is at
    `s = n′ − 1` while the relation's bound is n′.  The right-only lemma's
    seal hypotheses need the source clause's bound at least the
    target's (`UpBR ≺`), so the hypothesis's clause is used at n′ and
    its expression relation brought down to `n′ − 1` (`ℰ-down`, done;
    its use is in the obligation `inner`, below).
* **Obligations** (`AtReplay.Ob`, at the replay world):
  * `inner`: the instantiations inside the casts, at
    `p₂ = pairStarᵖ p₁` (X paired at right type `★` read as X
    left-only): the hypothesis moved to the world after α′, its clause
    at `sdesc Xs [ α′ ] c`, then a bind around the right's reveal of α′,
    whose frame is the right-only lemma (`revR`, mode `r-pair`, its
    hypotheses from `RConvI-newR` at the replay world over the cast's
    store, with `SealNewR`), followed by the substitution lemma at
    `pairStarˢ` (relations: `relBelowS (sdesc Xs [] c)` against the goal's
    `onlyRelS`, equal in `≺`, `𝒱≻★-G` in `≻`);
  * `typed`: the right's instantiation is typed at `C₁′ [ ★ ]` (the
    store binds α′ to `★`);
  * `hyp₂`, `preC₂`, `preA₂`, `castL₂`, `castR₂`: the reduced casts are
    the casts `c₁` and `c₁′ [★/0]ᶜ` read through the extended
    interpretation.  This needs cast substitution to compose (the left
    is `(subst∼ (ext sL) c₁) [ T ]ᶜ` renamed, the right
    `↑ᶜ ((subst∼ (inst sR) c₁′) [★/0]ᶜ)`), and `VarI` for the new
    variable, whose `self` is `refl∼ T` (the identity-cast lemma).
* **Discharged in `proof/LR/Case6.agda`** (`Replay.Assemble.ob`,
  `case6R`; case 6 now holds from its induction hypothesis alone):
  * `hyp₂`: `sL = CastL.envL`, `sR = CastR.envR`, `σR = CastR.σC`;
    `good`; `FreshP`/`FreshO`/`FreshR` at the old variables moved along
    the composite extension `E e″ : w″ ⊒ w` (through the replay,
    `replay-⊒`) and transported to δ₃'s relations (`FreshP-resp` etc.,
    the relations equivalent by `↑ᴵ-trans`); `FreshO` at the new variable
    from `oracle-all`; `VarI` in every future of every future of the
    replay world (`Var.var₂`, by `VarI-ext`): at the old variables from
    `CastHyp.var` along the composite extension, the casts equal through
    `CastL.envL-old`/`CastR.envR-old` (`subst-⇑`: substitution after
    the shift at an environment that renames is the renaming, from
    `subst-id`) and `agree-ren`, the relations equivalent along `D`; at the
    new variable from `selfO-only` (with `refl-rename`; its `to`/`from`
    fields are vacuous, the new variable has mode `X∼X`);
  * `preC₂`, `preA₂` (`PreB-↑` along `E e″`, opened at `★`:
    `PreB-open`); `castL₂`, `castR₂`;
  * `typed`: as in preservation's `β-inst` case (`reveal-zero-typing`),
    at the store preimage `⇑ (A₀ [ ★ ])`.
* **`inner`, split** (`proof/LR/Case6.agda`, `innerFrom`): a bind around
  the right's reveal frame `□ ↑ 〖 0 , ★ ↑ A₀ 〗`, then the substitution
  instance.
  * The replay's stage s has `s + 1 ≤ n` (`rstage-<`): in `≺` the left's
    `β-∀` step is counted, in `≻` the right's allocation (`antiR₁⁺`,
    `AllocB ≻ s n = s < n`; `antiR₁` keeps no count in `≻`).
  * `clauseP` (done): the hypothesis's clause at the replay world
    (`E₀ : wR ⊒ w`), descriptor `cP = sdesc Xs [ α′ ] (core c)` (WFS
    from `OnlyS`), right type `＇ α′` (store variable 0), annotation the
    preimage `substᵗ (extsᵗ (σR ↑ˢ E₀)) C₁′`, read at stage s + 1 and
    brought down to s (`ℰ-down`).  Interpretation `δP`: X paired at α′,
    relation `relBelowS d (s+1 ≤′ n) cP`.
  * `starOnly` (done): after the reveal the interpretation is `δQ`: X
    paired at `★` with the goal's own relation `onlyRelS d (suc s) c`.  The
    substitution lemma at `pairStarˢ` then holds with identical relations
    (`subI`), at every stage below s + 1.  Choosing the goal's relation here
    (rather than `relBelowS (sdesc Xs [] (core c))`) matters at stage 0
    in `≻`: with core `bot⊑★` the latter is `⊥` while `onlyRelS`'s is
    `G 0 = ⊤`, and `SubI.spair` asks for the equivalence at stage 0.
    The two agree at positive stages (`𝒱≻★-G`), which is all the seal
    hypotheses of the reveal ask for.
* **`RevealK`, proved** (`Replay.revealK`): the right-only reveal of
  α′ as `★`, from `δP` to `δQ`, in every future of wR, at stages up to
  s.
  * A world W₀ over the cast-time store: `replayW w′ (replayPre E″)
    (ΣR w)` with `E″ = ⊒-trans (⊒-trans e (arrE w₁ st)) e₁` (this
    association makes `δ ↑ replay-⊒ E″` the same term as `δ ↑ E₀`, so
    `D₀` serves at W₀), and `E₁ : wR ⊒ W₀` with `ρL = ρR = id` and
    `ρS = ρS e₁` (the right's `bind ★`): `Coh` between the two replay
    prefixes by `grows-unique` and `coh e₁`, `StoreRen` is `ΣR⊒ e₁`.
  * `RConvI-newR E₁ (new-bind ★)` at Tl = T, Tr = `★`, bound s + 1:
    `FreshIR` at W₀ from `CastHyp.freshR` moved along `replay-⊒ E″`
    and `oracleR-all`.
  * The target relation `onlyRelS d (s+1) c` at right store type `★`:
    every good relation is closed under right conversions there, since the
    conversion at `★` is an identity step (`relFreshR★`,
    `proof/LR/ConvClose.agda`).  The oracle would give this only for
    `relBelowS (sdesc Xs [] (core c))`, which differs from the goal's
    relation at stage 0 in `≻`.
  * `SealR` from `SealNewR.sealNewR` (source bound s + 1, target
    `relBelowS ≤′-refl (sdesc Xs [] (core c))` at s + 1; `UpBR` is
    `≤-refl`/`tt`, `hTr` from `CoreStar`), moved to the goal's relation
    (`SealR-tgt`).  The reveal reads the target at stage `rStage d k`,
    the conceal at `0 < k`, `rBelow d k (s+1)`: in `≺` the relations are
    the same term; in `≻` they agree at positive stages up to s
    (`relBelow-⇔`, `𝒱≻★-G`, `relG-⇔`), and at the reveal's stage 0
    the goal's relation is `G 0 = ⊤` (`relRev`, `relCon`).
  * The source relation as `SealNewR` writes it (seals renamed along
    `id↪ᵗ`) equals `cP`'s (`map-renameVar-id`, `renameDesc-id`).
  * `revR` at p₁ (mode `r-pair ↔-here 0`), interpretations moved to
    `δP ↑ e₂`, `δQ ↑ e₂` (`transportI-id`, `𝒱-resp`, `ℰ-resp`), the
    term by `rcRenR`, the annotation `A₀` by `open0`.
* **Other cases proved:** `id` against `id` at `★` and at base types,
  and at variables from `VarI` at `⊒-refl` (`↑ᴵ-refl`, `cast-id`).
  The rest of the table is below.

**The cast lemma: the case table** (`proof/LR/CastCases.agda`,
`proof/LR/CastInduction.agda`).

* **The statement is indexed by type precision only, and that is
  right.** There is no precision relation between casts: the rule
  `⟨⟩⊑⟨⟩` of `proof.LR.CastPrecision` takes any two eager casts at related
  types, and elaboration produces exactly that (it compares casts only
  through their types).  A relation `c ⊑ c′` would make the lemma
  weaker than the rule it must make sound.  So `CastLemma` quantifies
  over every pair of eager casts with `p : C ⊑ C′` and `r : A ⊑ A′`,
  unchanged.
* **The induction is assembled** (`castLemma : Rows → CastLemma`):
  well-founded recursion on `castSize c + castSize c′` (`below`), a
  dispatch on the left head (`step`), and on the right head and the
  shapes for a left `∀ᶜ` (`step∀`; for a left `↦`, `step↦`).  The
  open cases are the fields of `Rows`; each gets the hypothesis below
  its casts' sizes (`Below`).  Against a left `↦`, `∀ᶜ`, `!` or `？`
  every right head is done (`step↦`, `step∀`, `step!`, `step？`) except
  `∀instOnly` (left `∀ᶜ`, right `inst`, X left-only).
  Case 6 is used there, its hypothesis at `c₁` against
  `c₁′ [★/0]ᶜ` (`eager-close`, `castSize-case6`).
* **Facts that prune the table.**
  * `★` on the left is below `★` only; a left `∀` is below a right
    non-`∀` only by `∀⊑` (X left-only), or below `★`.
  * A source `∀X.X` on either side makes the hypothesis empty
    (`caseBotL`, `caseBotR`): at `bot-elim` and `bot⊑★` by `𝒱`, at
    `∀X.X ⊑ ∀Y.Y` because the right value is typed and no value has
    type `∀X.X` (`no-bot-value`).  Example: left `∀ᶜ (id X)`, right
    `bot-elim`, at `∀X.X ⊑ ∀Y.Y` to `∀X.X ⊑ ∀★`.
  * A left-only variable does not occur below a right variable
    (`onlyNotIn`).

Rows are the left cast's head; columns the right's.  "done" is proved;
"open" is a field of `Rows`.

**Status update:** this table records the state when the induction was
first assembled.  Every row marked "open" below was closed later:
the `gen` rows in "Two-sided `gen`" (`stepGen`, `caseGenGen`), and the
rest in the sections after it.  `castLemma`
(`proof/LR/CastInduction.agda`) now has no open hypotheses ("Nothing
open", at the end of this note).

| left | right | precision shape | status, what it needs |
|---|---|---|---|
| `id ★` | `id ★` | `★⊑★` | done |
| `id ι` | `id ι`, `id ★`, `ι!`, `？ι` | `ι⊑ι`/`ι⊑★` | done (`rowId`) |
| `id X` | `id Y`, `id ★` | `X⊑Y`, `X⊑★` | done, from `VarI` |
| `↦` | `↦` | `⇒⊑⇒` to `⇒⊑⇒` | done (`case↦↦`, `proof/LR/CastCases2.agda`): both wrappers are values; applied, both take `β-⇒`, then the hypothesis at the domains (at `flipHyp`), `app-core`, and the hypothesis at the codomains, in the application's future (`CastHyp-↑`) |
| any | `id ★` | into `★` | done (`dropIdR`) from the left cast alone (`castLemmaL`, below, "The left cast alone") |
| `↦`, `!`, `？` | `id ι`, `id Y` | — | impossible: no precision |
| `↦` | `(c₁′ ↦ c₂′) !` | `⇒⊑⇒` to `⇒⊑★` | done (`case↦!`, `bang⇒`, `proof/LR/CaseBFun.agda`): the right's `ground` step, the hypothesis at `⇒⊑⇒`, the right's injection; if the right is `(id ★ ↦ id ★)!`, the left cast alone, then the injection |
| `↦` | `？ (c₁′ ↦ c₂′)` | `⇒⊑★` to `⇒⊑⇒` | done (`case↦？`): the right's `expand`, its `tag-untag` (`projR⇒`), the hypothesis; if the right is `？(id ★ ↦ id ★)`, the left cast alone |
| `↦` | `∀ᶜ`, `inst`, `gen`, `bot-intro` | — | impossible: no precision (a left function is below a function or `★`) |
| `∀ᶜ` | `inst` | `∀⊑∀` to `∀⊑` | done (case 6, `case6R`) |
| `∀ᶜ` | `inst` | `∀⊑∀` to `∀⊑∀` | impossible (`instAllAll`, `proof/LR/Positions.agda`; below, "Positions") |
| `∀ᶜ` | `inst` | `∀⊑∀` to `bot-elim` | done (`caseAllVar`): a cast into a variable is `id`, or a projection from `★` at mode `★∼X` (`castVar`); at `X∼X` it is `id X`, so the source is `∀X.X` (empty) |
| `∀ᶜ` | `inst` | `∀⊑` (X left-only) to `∀⊑` | done (`∀instOnlyO`, `proof/LR/CaseBAllInst.agda`; below, "Left `∀ᶜ` against right `inst`, X left-only") |
| `∀ᶜ` | `inst` | `∀⊑` (X left-only) to `∀⊑∀` | done (`∀instOnly`): the right's instantiation closed at `★` first, notes/outer-replay.md |
| `∀ᶜ` | `inst` | `∀⊑` to `bot-elim`, into `★` | done: `caseAllVar`; into `★` impossible (`B′ ≢ ★`) |
| `∀ᶜ` | `∀ᶜ` | `∀⊑∀` to `∀⊑∀` | done from the field `selfPair` (`caseAllPair`, `proof/LR/CaseAll.agda`): the new variable's base case needs a right identity-cast lemma (below, "Left `∀ᶜ` against right `∀ᶜ`") |
| `∀ᶜ` | `∀ᶜ` | `∀⊑` to `∀⊑` | done (`caseAllOnly`): case 7's `MainO` with the whole right `∀ᶜ` |
| `∀ᶜ` | `∀ᶜ` | `∀⊑∀` to `∀⊑` (or back) | impossible (`crossPO`, `crossOP`) |
| `∀ᶜ` | `↦` | `∀⊑` to `∀⊑` (the only shapes) | done (`caseAllFun`, `proof/LR/CaseAll.agda`): case 7's `MainO`, the right a function proxy (a value) |
| `∀ᶜ` | `c′ !` | into `bot⊑★` | done (`stepAll!`, through `bang∀`): the right's `ground` step, the hypothesis at the whole left against c′, the injection; or the left cast alone.  Ground `ι` or `★⇒★` there: impossible by shapes (`allShape`); a ground variable: `onlyNotIn` |
| `∀ᶜ` | `c′ !` | into `∀⊑` (left-only, grounds `★⇒★`, `∀★`) or `∀⊑★` (dead, ground `∀★`; `∀X.★ ⊑ ★` is `∀⊑★ ★⊑★`) | done (`bangO⇒`, `bangO∀`, `proof/LR/CaseBRows.agda`): the hypothesis at the whole left against c′ at the target lifted to the ground, then the injection (I1)/(I2) (below, "Two-sided rows") |
| `∀ᶜ` | `？ c′` | from `∀⊑` into `★`, `∀⊑★`, `bot⊑★` | done (`proj？F`, `proj？A`): the ground has the source's shape (`allProjShape`); the right untags (the converses of (I1)/(I2)), then the hypothesis at the whole left against c′ at the source lifted to the ground, or the left cast alone if c′ is the identity |
| `∀ᶜ` | `gen` | `∀⊑` to `∀⊑∀` | done (case 7, `case7`, `proof/LR/Case7.agda`) |
| `∀ᶜ` | `gen` | `∀⊑` to `∀⊑` | done (`case7o`): the left-only clause, the hypothesis at c against the whole `gen` (a value) |
| `∀ᶜ` | `gen` | `∀⊑∀` to any | impossible (`genAllPair`, `genAllOnly`), or the right's source is `∀X.X` (`caseBotR`) |
| `∀ᶜ` | `bot-elim` | — | done: right source `∀Y.Y` (`caseBotR`) |
| `∀ᶜ` | `bot-intro` | target `∀X.X ⊑ ∀Y.Y` | done (`caseAllBotIntro`): `caseAllVar`, or X left-only, where no variable occurs below `∀Y.Y` (`belowBot`) |
| `∀ᶜ` | `id ι`, `id Y` | `∀⊑` | impossible: X would occur below `ι` or `Y` (`onlyNotInι`, `onlyNotIn`; used in `step∀`) |
| `!` | `!` | `C ⊑ C′` to `★⊑★` | done (`case!!`, `proof/LR/CastCases4.agda`); left not the identity at `★⇒★` or `∀★`, right `(idᵍ G)!`: from the left cast alone (`row⇒`, `row∀`) |
| `？` | `？` | `★⊑★` to `B ⊑ B′` | done (`case？？`, `proof/LR/CaseBProj.agda`): the grounds agree (`projAgree`); variables `VarI.fromP`; closed grounds: both project (`projBι`, `projB⇒`, `projB∀`), then the hypothesis, or the left cast alone if only the right is the identity |
| `!`, `？` | any but `!`, `？`, `id ★` | — | impossible: `★` is below `★` only |
| `inst` | `inst` | `∀⊑∀` | done (`caseInstInst`, `proof/LR/CaseInstInst.agda`): its hypothesis at `c [★/0]ᶜ` against `c′ [★/0]ᶜ` (`castSize-instInst`); below, "`inst` against `inst`" |
| `inst` | not `inst` | `∀⊑∀` | impossible; mechanized for a right `∀ᶜ` or `gen` (`instPair`, through `OpenInst`); a right `c′ !` needs no case (`bangO∀` holds for every c′) |
| `inst` | `c′ !` | into `ι⊑★`, `⇒⊑★`, `bot⊑★` | done (`instι!`, `bang⇒`, `bang∀`, `proof/LR/CaseBInst.agda`): the target's shape is the ground's; the right's `ground` step, the hypothesis at `inst c` against `c′`, the injection; or the left cast alone if `c′` is the identity at its ground.  A ground variable is impossible (`onlyNotIn`) |
| `inst` | `c′ !` | into `∀⊑` (left-only, grounds `★⇒★`, `∀★`) or `∀⊑★` (dead, ground `∀★`) | done (`bangO⇒`, `bangO∀`; below, "Two-sided rows"), for every right cast c′ (the induction hypothesis covers it) |
| `inst` | any but `!`, `id ★` | `∀⊑` or into `★` | done (`rowInst`, `caseInstOnly`, `proof/LR/CaseInstInst.agda`): case 4 with the right in the frame `□ ⟨ c′ ⟩`, the hypothesis at `c₀ [★/0]ᶜ` against the right cast; the other sources impossible or empty (below, "Case 4 against a moving right cast") |
| `gen` | `gen` | to `∀⊑∀` | open (`rowGen`), case 1 at the shared type application; true on its example (below, "Two-sided `gen`: open") |
| `gen` | `c′ !` at `∀★` | to `∀⊑★` | open (`rowGen`), case 5, the `∀⊑★` clause |
| `gen` | other but `id ★` | to `∀⊑` | open (`rowGen`), case 5 with the right moving (below, "Two-sided `gen`: open") |
| `bot-elim` | any | — | done: source `∀X.X` |
| `bot-intro` | any | — | done: the left blames |
| any | `bot-elim`, `∀ᶜ (id Y)` | — | empty (`caseBotR`); used for a right `bot-elim` in the `∀ᶜ` row, available to the open rows |

* **Statement change for the `↦` rows** (made: `CastHyp.varF`,
  `flipHyp`; `Case6`'s `hyp₂` gives it by `varF₂`).  The
  hypothesis at a function's domain casts is at the flipped
  environments: `subst∼ s (c ↦ d) = subst∼ (flip-SubstEnv∼ s) c ↦ …`.
  Its `CastHyp` needs `VarI` there, and `VarI` at the original
  environments does not give it.  Example: ν = ν′ = `[★∼X]`,
  `c = (X !) ↦ id ★ : ★ ⇒ ★ ∼ X ⇒ ★` (the domain `X !` is at
  `flipᵐ ν`, where X has mode `X∼★`), the same on the right, at
  `★⇒★ ⊑ ★⇒★` to `X⇒★ ⊑ Y⇒★`.  The domain's world cast is
  `to-★ (flip-SubstEnv∼ sL) X = sym∼ (from-★ sL X)`, so the hypothesis
  needs `VarI.toP` for `sym∼ (from-★ sL X)` against
  `sym∼ (from-★ sR Y)`.  `VarI` gives only `fromP`, for
  `from-★ sL X`, the opposite direction.  Fix: `CastHyp` also carries
  `VarI` at `flip-SubstEnv∼ sL`, `flip-SubstEnv∼ sR` (the fundamental
  lemma's store-variable δ discharges it the same way: its world casts
  are `X!`, `?X` and `id`), and the flipped `CastHyp` swaps the two,
  through `sym∼` being involutive up to `≅ᶜ` (`sym-sym`, `agree-FF`).
  Case 6's `hyp₂` gives the flipped `VarI` by `VarI-ext` at the
  flipped agreements (`agree-flip`); the new variable's flipped world
  cast is `sym∼ (refl∼ T) ≅ᶜ refl∼ T` (`sym-refl`).
* **A right `id ★` against a left `↦`: the right's step must be
  dropped.**  The domain's hypothesis at `c` against `id ★` relates
  `Wl ⟨ c ⟩` to `Wr ⟨ id ★ ⟩`, while the right's application uses `Wr`
  itself.  Removing the right's `β-id` is free in `≺` but costs a
  stage in `≻` (`ℰ ≻ (suc k)` at `Wr ⟨ id ★ ⟩` gives `ℰ ≻ k` at `Wr`),
  and in `≻` the left's `β-⇒` is not counted, so the stage must come
  from the `≻` guard of `⇒⊑★` (`G (suc k)` reads `funStar` at k).
  Needed: that drop lemma, and the guard's shift at the domain's
  precision `A′ ⊑ ★`.
* **A cast that is the identity at its ground only after δl
  (`!★collapse`, `？★collapse`) needs more than `VarI`.**  Example:
  ν = `[X∼★]`, X left-only, `δl X = ★` (a left-only clause instantiated
  at a descriptor whose left type is `★`, e.g. core `★⊑★`).  Left
  `((？X) ↦ id ★) !` from `X ⇒ ★` to `★`, right `id ★`, at
  `X⇒★ ⊑ ★` (`⇒⊑★ (X⊑★) ★⊑★`) to `★⊑★`.  Read through `sL`, the domain
  cast is `from-★ (flip sL) X : ★ ∼ ★`, i.e. `id ★`, so the left is
  `Vl ⟨ (id ★ ↦ id ★) ! ⟩`, an injection: no step.  The goal is then
  `★`'s `★⇒★` payload, `Vl`'s domain at `★⊑★`, while the hypothesis
  gives it at X's relation.  `VarI.fromO` relates `V ⟨ id ★ ⟩` to
  `V ⟨ id ★ ⟩` from `★⊑★` to X's relation: an expression with one step on
  each side, which loses a stage that the real run does not take.  The
  relation the clause builds there is `★⊑★` at the same stage, but
  `CastHyp` does not say so.  Candidate fix (a `VarI` field, in
  `CastLemma.agda`): at a variable with `δl δ Z ≡ ★`, the relation and
  `★⊑★` relate the same values at every stage.
* **The ★ field of VarI: not dischargeable as stated**
  (`proof/LR/VarStarProbe.agda`, deleted; in git history).
  * Where the example arises: case 4 (left `inst c`) with the induction
    hypothesis at `c` itself, X of mode `X∼★` mapped to `★` after the
    reveal; `subst∼` then turns `？X` and `X!` into `id ★`, and the
    subcast `((？X) ↦ id ★) !` is the collapse.
  * Counterexample to the field at every variable: case 6's induction
    hypothesis δ₃ maps its new variable X, of mode `X∼X`, to the goal
    clause's descriptor.  Take `sdesc [] [] (desc ★⊑★ [] [])` (it is
    `OnlyS`) and s = 0, so `δl X = ★` and the relation has bound 1.  At
    stage 1, `★⊑★` relates `$1 ⟨ℕ!⟩` to itself (`star1`) and the relation
    relates nothing (`rel1`).  `VarI` quantifies over every stage, so
    case 6 cannot give the field.  With Gap D2's wrappers it fails below
    the bound too: at `sdesc [] [tag α′ , seal α′] (desc ★⊑★ [] [])`
    the relation relates `$1 ⟨ℕ!⟩` to `($1 ⟨ℕ!⟩ ↓ seal α′ ★) ⟨α′!⟩`, which
    `★⊑★` does not.
  * A form that is dischargeable: the field only at variables whose
    mode is not `X∼X`, the only ones at which `？Z` or `Z!` occur, so the
    only ones the collapse reads.  If X has mode `X∼X` then the field
    is not asked.  Every such variable is a left store variable (the
    fundamental lemma, a left `gen`), where `δl Z ≡ ★` is false, or the
    variable of case 4 kept unsubstituted, whose relation can be chosen as
    `★⊑★` itself (the substitution lemma at `X ↦ ★`), where the field
    holds at every stage.
  * **Chosen (mechanized): `CastHyp.starFree`.**  Case 4 is planned
    with its hypothesis at `c [★/0]ᶜ`, so the kept variable does not
    occur, and every variable whose mode is not `X∼X` is a store
    variable.  The field is then the smaller statement
    `ν ‼ Z ≢ X∼X → δl δ Z ≢ ★`, and the collapse rows are impossible
    rather than proved from leaves: a cast `c : A ∼ G` with `A ≢ G`
    but `A` and `G` equal after δl injects or projects at a variable
    read as `★` (`collapse!ι`, `collapse!⇒`, `collapse!∀` and the `？`
    mirrors, `proof/LR/CastCases3.agda`).  Example: in
    `((？X) ↦ id ★) !` from `X ⇒ ★`, `？X` is a projection at X, so X's
    mode is `X∼★` (or `★∼X∼★`) and `starFree` refutes `δl X = ★`.
  * Discharged: in the fundamental lemma δl is a store-variable
    embedding (never `★`); a left `gen` maps its variable to `＇α`; a
    `∀ᶜ` binder (cases 6, 7, `∀ᶜ` against `∀ᶜ`) has mode `X∼X`, so the
    field is not asked; it moves along extensions (`ren≡★`) and to the
    flipped environments (`flipVar∼ X∼X = X∼X`).  Case 6's `hyp₂`
    gives it (`proof/LR/Case6.agda`).
* **`？` at ground `∀★` against `id ★` needs a relation change.**
  Example: left `？ (∀ᶜ (id ★))` from `★` to `∀★`, right `id ★`, at
  `★⊑★` to `∀★ ⊑ ★`.  Left `W ⟨ (∀ᶜ id ★) ! ⟩`, right
  `Wr ⟨ (∀ᶜ id ★) ! ⟩`, related at `★`: the payload is the pair clause
  `∀⊑∀ ★⊑★` (instantiations at a descriptor's two types).
  After `tag-untag` the left is `W`, and the goal `∀★⊑★` was `allStar`:
  instantiations at every pair `T`, `T′`, e.g. `T = ℕ`, `T′ = 𝔹`,
  while the pair clause offers only a descriptor's two types, which its
  core relates by precision.  The injection
  direction holds (`star∀`: `allStar` gives `allPair`); the
  projection needs the two to agree.  Candidate fixes (in
  `proof/LR/Relation.agda`): read `∀★⊑★` by the pair clause at `★⊑★`, as
  Section 6.5 states, or read `★`'s `∀★` payload by `allStar`.
  * **Done:** `∀X.★ ⊑ ★` is read by the pair clause at `★⊑★`, as
    `★`'s `∀★` payload is.  `allStar` is deleted.  The `？` case at
    `∀★` is proved (`proj∀`, `case？★`), and `inj∀` is the identity.
    The dead-variable clause (`allDead`) also instantiates at a
    well-formed descriptor's two types, for the same reason: otherwise
    `∀X.★` with X dead (`∀⊑★` at `★⊑★`) and the rule `∀★⊑★` differ,
    and the substitution lemma and the conversion lemmas at `∀★⊑★`
    fail.
  * **Simplified since (one rule):** once the dead clause and the
    `∀★⊑★` clause agreed, the two-context precision needed only one
    of the two rules.  `∀★⊑★` is deleted and `∀⊑★` has no side
    condition, so `∀X.★ ⊑ ★` is `∀⊑★ ★⊑★`, read by `allDeadStar` (at
    `★⊑★` the dead clause is the pair clause: a dead variable's relation
    is never read).  `★`'s `∀★` payload is `allDeadStar` at `★⊑★` one
    stage down (`starGround`), as its `★⇒★` payload is `funStar` at
    `★⊑★`; both pass the termination checker because the stage drops.
    Deleted with the rule: `starAll`, `starAt` (the bodies of the old
    clause, read through a `≤′` proof), `starFun`, and the lemmas
    that related the two readings (`∀★ᵖ`, `allDeadStar-★`,
    `deadStarRel`, `starAt→𝒱`).  `Imprecision` keeps both rules;
    `forget` and `back` (`proof/LR/PrecisionImp.agda`) translate, and
    uniqueness of derivations still holds (`∀⊑` asks that X occur in
    the body, `∀⊑★` that it be dead).  The conversion lemma's dead case
    instantiates the hypothesis at the descriptor with the new left
    store variable prepended (`deadRev`, `deadCon`), as `pairRevL`
    does.
  * Checked on paper: the pair clause.  With the payload read by
    `allStar`, the fundamental lemma cannot give it.  Example: on both
    sides `Λ ($1 ⟨ℕ!⟩) ⟨ (∀ᶜ (id ★)) ! ⟩`.  `Λ⊑Λ` gives only the pair
    clause at `∀⊑∀ ★⊑★`, instantiations at a descriptor's two types,
    while `allStar` asks for instantiations at ℕ on the left and 𝔹 on
    the right.  No descriptor has those types: a descriptor's left type
    is a seal variable or the left type of a precision derivation, and
    no derivation relates ℕ to 𝔹.  The `∀★⊑★` clause of that time had the
    same problem at the one-sided rule: left `Λ ($1 ⟨ℕ!⟩)`, right
    `Λ ($1 ⟨ℕ!⟩) ⟨ (∀ᶜ (id ★)) ! ⟩`, from `∀⊑∀ ★⊑★` to `∀★⊑★`.
* **The `!` against `!` case needs ground agreement** (now
  `proof/LR/GroundAgree.agda`; see "F1 and F2" below).  The
  hypothesis at `c : A ∼ G` against `c′ : C′ ∼ G′` needs `G ⊑ G′`,
  and the case is given only `A ⊑ C′`.  Example: left
  `(inst ((？ X) ↦ (X !))) !` from `∀X.X⇒X`, at ground `★⇒★`; for the
  right ground to differ, the right would be `(∀ᶜ c₀′) !` at `∀★`
  from `∀Y.Y⇒Y`, and `c₀′ : Y⇒Y ∼ ★` does not exist at mode `X∼X`
  (Y occurs, since X is paired).  So the grounds agree in the
  examples checked; the general lemma is of the timing lemma's kind
  (eager casts at related types reach related grounds) and is not
  mechanized.
* **The one-sided rule `⊑⟨⟩`**: one cast only, `？(id ★ ↦ id ★)`
  (`proof/LR/CastLemmaR.agda`; see "The right cast alone").

**The left cast alone** (`proof/LR/CastInductionL.agda`, done but
for the `gen` head; `proof/LR/DropId.agda`, `proof/LR/CaseLAll.agda`,
`proof/LR/CaseLInst.agda`).

* **Three parts.**  The cast lemma comes in three forms over the same
  `CastHyp`: two-sided (`CastCase c c′`, the rule `⟨⟩⊑⟨⟩`), right
  alone (`castLemmaR`, the rule `⊑⟨⟩`, at one cast, below; it needs no
  `CastHyp`), and left alone
  (`CastCaseL c`: the right value does not move; the rule `⟨⟩⊑`, and
  the source of every two-sided row against a right `id ★`).

      CastCaseL c = ∀ d n (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ C′) w
        (h : CastHyp Φs Φt d w δ ν ν′) → PreB … C′
        → 𝒱ᵀ d n p w (srcI h) Vl Vr
        → ℰ d n r w δ (Vl ⟨ subst∼ (sL h) c ⟩) Vr

* **Why it is needed (`DropId`, checked in Agda).**  In `≻` the right's
  steps are counted, so a right side with fewer steps must be related
  at a higher stage: if the right takes a counted step then
  `ℰ≻ n (Ml, Mr)` holds iff `ℰ≻ (n−1) (Ml, Mr′)` does.
  * `1!` against `0!⟨id ★⟩` is related by `ℰ ≻ 1` (`idDrop-holds`),
    `1!` against `0!` is not (`idDrop-fails`).
  * `ƛ 1!` against the proxy `(ƛ x)⟨id ★ ↦ id ★⟩` is related by
    `𝒱 ≻ 4` at `★→★ ⊑ ★→★` (`proxy-holds`), `ƛ 1!` against `ƛ x` is
    not related by `𝒱 ≻ 2` (`proxy-fails`): each application of the
    proxy costs three counted right steps.
  So `↦` against `id ★`, and `c!` against `(idᵍ ★⇒★)!`, do not follow
  from the two-sided hypothesis at c against `id ★` (or `idᵍ G`): that
  relates the left to the right behind identity steps the real run does
  not take.  Adding a right step is the cheap direction: `dropIdR :
  CastCaseL c → CastCase c (id ★)` (`proof/LR/CastLemma.agda`).
* **The induction** (`castLemmaL : ∀ c → Eager c → CastCaseL c`, on
  `castSize c`; complete, no open field), by the left head:
  | left | status |
  |---|---|
  | `id ★`, `id ι` | done (`caseIdL`): the left's `β-id` |
  | `id X` | done (`caseVarL`): base cases `VarI.selfPL` (X ⊑ Y), `VarI.selfO` (X ⊑ ★) |
  | `↦` into `⇒⊑⇒` | done (`caseL↦`, through `funL`): no stage lost, the left's `β-⇒` is counted in `≺` only |
  | `↦` into `⇒⊑★` | done (`caseL↦★`): the right's function behind its injection `★⇒★!`, read one stage down in `≻` on both sides (R1); its typing by `typed⇒` |
  | `!` | done (`case!L`, `proof/LR/CastCases3.agda`): at a ground variable `VarI.toO`; otherwise the left's `ground` step, the hypothesis at c, the injection |
  | `？` | done (`case？L`): at a ground variable `VarI.fromO`; otherwise `expand`, the projection, the hypothesis at c |
  | `bot-elim` | done (`caseBotLL`): source `∀X.X`, empty |
  | `bot-intro` | done: the left blames |
  | `∀ᶜ` | done (`caseL∀`, `proof/LR/CaseLAll.agda`), below |
  | `inst` | done (`caseLInst`, `proof/LR/CaseLInst.agda`): case 4, source `∀⊑`; below |
  | `gen` | done (`caseLGen`, `proof/LR/CaseLGen.agda`): case 5, target `∀⊑`; below |
* **Left `∀ᶜ` alone: done** (`caseL∀`, by the two derivations' shapes).
  * `∀⊑∀` to `∀⊑∀` (`caseLAllPair`, `MainPL`): `MainP` with the
    right's cast absent.  Reachable by `⟨⟩⊑`: left
    `(Λ ƛ x) ⟨∀ᶜ (id X ↦ id X)⟩` against `Λ ƛ y` at `∀X.X→X ⊑ ∀Y.Y→Y`.
    In the target's pair clause both sides instantiate; only the left
    also takes `β-∀` (`oneStepL`); the hypothesis's pair clause at the
    same descriptor and the right's `B₀` (`pre∀`), then the induction
    hypothesis at the bodies (`VarI-extP`, `selfPairW`, `selfP-pair`).
  * `∀⊑` to `∀⊑` (`caseLAllOnly`, `MainOL`): `MainO` with the right
    unmoved, stated for the clause with slack g (`OnlyCl`).  Not into
    `★`: g = 0 (`𝒱→only`, `only→𝒱`).  Into `★`: in `≺` g = 0; in
    `≻` at stage k + 1, g = 1 (`allOnlyG→Cl`, `Cl→allOnlyG`), at stage
    0 `⊤`.  F1: the conjunct `injOf` carries over from the source body
    to the target body (`injOf-cast`): the body cast keeps the shape
    (`shape-cast`), and `injOf` is read off the shape (`injOf→sf`,
    `injOf→sa`, the converses of `injOf-sf`, `injOf-sa`).  Example:
    left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`, right `(ƛ y) ⟨★⇒★!⟩`, at
    `∀X.X→★ ⊑ ★` on both sides: both bodies predict `★→★`.
  * Over a dead variable into `★` (`caseLAllDead`, `MainDL`):
    `∀⊑★` on both sides, read as `allDeadStar` at the two bodies.
    The right is `Wr ⟨∀★!⟩`;
    at the clause's descriptor both instantiate, the left also takes
    `β-∀`, the right's `Wr ⦂∀ ★ [T₀]` is typed by `typed∀`, `inst★`;
    the induction hypothesis at the bodies, the new variable dead
    (`VarI-extD`: a dead variable has no base case).  Example: left
    `∀ᶜ (id ★)`, right `(Λ ($1 ⟨ℕ!⟩)) ⟨∀★!⟩`, at `∀★ ⊑ ★`.
  * Impossible, as in `Positions` with the right's cast the identity:
    `∀⊑∀` against `∀⊑` either way (`crossPOL`, `crossOPL`); a
    left-only binder against a dead one, either way
    (`onlyToDead`, `onlyFromDead`); a target
    `∀X.X` forces a source `∀X.X` (`caseL∀Var`, by `castVar`).
  * No new hypothesis: `CastHyp`, `VarI` and the relation are
    unchanged, so the fundamental lemma owes nothing new.
    `VarI-extD`, `typed∀`, `injOf-cast` are lemmas.
* **Left `inst` alone: done** (`caseLInst`, `proof/LR/CaseLInst.agda`;
  case 4, source `∀⊑`).  The other source shapes are impossible
  (`instPairL`: the left sends X to `★`, `fresh←`, where the right keeps
  X's partner; `∀⊑★` contradicts `zero ∈ᵗ A`, `deadZ`; `∀X.X`
  is empty).
  * Example: left `(Λ ƛ x) ⟨inst (？X ↦ X!)⟩`, right `ƛ y`, from
    `∀X.X→X ⊑ ★→★` to `★→★ ⊑ ★→★`; into `★` in `≻` (probe B with the
    right unmoved): right `(ƛ y) ⟨★⇒★!⟩`, target `★→★ ⊑ ★`.
  * The left's cast is `inst` after `subst∼`: the target B is not read
    as `★` (`instB★`: B ≢ `★`, and B is not a variable, since no body
    of an `inst` casts into one, `instTgt` by `castVar`).
  * The left's `β-inst` allocates α := `★` (`allocL`: counted in `≺`,
    so the rest is read at s < n; free in `≻`, s = n).  The world is
    `worldL`, whose new tag `newTag` is exactly the clause relation's entry
    `seals α [] [] (desc ★⊑★ [] [])`.
  * The hypothesis's clause (slack g: 0, or 1 for the guarded clause
    into `★` in `≻`, `allOnlyG→Cl`) at `sdesc [α] [] (desc ★⊑★ [] [])`
    relates `⇑Vl ⦂∀ … [α]` to the right; the main conversion lemma in
    mode left reveals α as `★` (`ConvI-newO` with `SealNewO`, as in
    `onlyRev`; `revC`, or `rev★G` with slack 1); the substitution
    X := `★` (`SubI★`: the revealed relation is `★⊑★`, bounded by n ∸ g;
    `𝒱-subst`, or `Gᵇ-subst` at slack 1, `subG₀`, `subG₁`) gives the
    body at `A [★]`.
  * The induction hypothesis at `c [ ★/0 ]ᶜ` (`eager-close`,
    `castSize-close-≤`) relates the casts, in every future e″ of the
    allocation world: the hypothesis `HypL.hyp₂` is `CastHyp-↑` twice with
    the left's environment case 6's `CastR.envR` at the left (`castL₂`
    is `CastR.castR`); its `VarI` is `CastHyp.var` moved by `VarI-≅`
    (`agree-ren` from `CastR.envR-old`).  The new store variable α has
    the mode `X∼X` there (`renameEnv∼` at a skipped variable), as the
    closed body cast never mentions it.
  * Wrapper rule: the clause's descriptor has no right wrapper, so in
    `≻` its relation is read by `G` at the same stage, and the revealed
    relation `★⊑★` is `G` at the same stage (`relG-⇔`).
  * No new hypothesis: `CastHyp`, `VarI` and the relation are
    unchanged; `allocL`, `SubI★`, `subG₀`, `subG₁` are lemmas.
* **`LamOnly` generalized** (`proof/LR/ConvLambda.agda`; used by no
  proof yet, it is for the fundamental lemma's left-only `Λ` and the
  left `gen`).
  * The clause's relation at any bound n (by `le₀ : n ≤′ M`), the
    conversion's bound N ≤ n, the body read at stages up to g + N
    (`RevL d g rk p`, a parameter: `revL₀ = revC`, `revL₁ = rev★G` for
    a body into `★` in `≻`).  Slack 1, paper check of "F1 and F2": in
    `≻` the left's step is free; the guarded clause at stage k + 1
    bounds the relation by k, and `rev★G` at stage k + 1 needs the
    conversion bound k only.  `SealEntryO` takes the relation bound `le₀`.
  * The new store variable's tag is a parameter (`worldLE w t`,
    `extLE`): the fundamental lemma and the left `gen` take β's entry
    `(nothing , seals β Xs [] c)`, so that `★` reads an argument
    concealed by β and injected by `β!` at X's relation (`VarI.toO` at β,
    "The `VarI` change" below).  With `worldL`'s `newTag` (a `★⊑★`
    entry) `toO` fails at a relation whose core is not `★⊑★`.
  * Dischargeability: these are parameters, not hypotheses of the
    relation; the fundamental lemma's `Λ` case instantiates them with
    g = 0 (or g = 1 into `★` in `≻`), `le₀ = ≤′-refl`, and the entry
    tag.
* **The left environment in `CastHyp.var`** (done; mirror of case 7's
  right environment, "Case 7: done").
  * Forcing example: Δ = Δ′ = 1 with an outer paired variable Z ↔ Z′;
    left `(ƛ x) ⟨gen (X! ↦ id Z)⟩ : ★→Z ∼ ∀X.X→Z`, right `ƛ y`, from
    `★→Z ⊑ ★→Z′` to `∀X.X→Z ⊑ ★→Z′`.  At a clause of the target the
    left's `β-gen` allocates α, and its body cast `X! ↦ id Z` lives in
    `genᵐ νL`, which gives α the mode `★∼X`.  The induction hypothesis
    at the body needs, for the codomain `id Z` (`caseVarL`),
    `VarI.selfPL` at Z with the world cast read in that environment.
    The old `CastHyp.var` gave `VarI` only at `renSE (ρL e″) sL`, whose
    environment gives α the mode `X∼X` (`renameEnv∼` at a skipped
    variable).  Casts carry their environment (`≅ᶜ` needs equal
    environments), so `V ⟨ id {μ = …α:★∼X…} (＇γ) ⟩` and
    `V ⟨ id {μ = …α:X∼X…} (＇γ) ⟩` are different terms.  (A closed
    example, Δ = 0, has no old variable and does not force it.)
  * Change (`proof/LR/CastLemma.agda`): `var`/`varF` quantify over every
    left environment νL′ that keeps the store's modes (`eνL`), as over
    every right one:

        var : ∀ {w″} (e″ : w″ ⊒ w) {νL′} (eνL : ∀ X → νL′ ‼ ρL e″ X ≡ νL ‼ X)
                {νR′} (eν : ∀ Y → νR′ ‼ ρS e″ Y ≡ νR ‼ Y)
          → VarI Φs Φt d w″ (srcI ↑ᴵ e″) (δ ↑ᴵ e″)
              (renAfter {ν′ = νL′} (ρL e″) eνL sL)
              (renAfter {ν′ = νR′} (ρS e″) eν sR)

    `varR` (both environments the store's) is the old form.  Ported:
    `flipHyp` (`agree-FLg`/`agree-FFg` on both sides; `agree-FL`,
    `agree-FF` deleted), `CastHyp-↑` (`agree-ren` on both sides;
    `agree-renSE` deleted), and the `Var` modules of `Case6`, `Case7`
    (two), `CaseAll`, `CaseLAll` (three), `CaseLInst` (`agree-ren` with
    `ν₂ = ν₃ = νL′`).  `VarI-ext` now takes the new variable's mode v
    and its `toO`/`fromO` base cases (`X∼X` callers refute them).
  * Dischargeability (paper check).  At the fundamental lemma δ maps
    every variable to a store variable α and the world casts are
    `id α`, `α!`, `？α`.  Their `VarI` is `β-id` (`selfP`, `selfPL`,
    `selfO`), a value read at `★` through α's tag (`toO`, `toP`), and
    `tag-untag` or blame (`fromO`, `fromP`); the relations read the
    values, never the cast's environment index.  So the proof at the
    store's environment is a proof at every νL′ (and νR′).  No
    counterexample; the stop rule did not fire.
* **Left `gen` alone: done** (`caseLGen`, `proof/LR/CaseLGen.agda`;
  case 5).  The target `∀⊑∀` is impossible (`genPairL`);
  `∀⊑★` contradicts `zero ∈ᵗ B`; `∀X.X` contradicts `NonVar B`.
  * Example: left `(ƛ x) ⟨gen (X! ↦ ？X)⟩`, right `ƛ y`, from
    `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.  At the clause at T the left
    allocates α := T; applied to an argument a, the left reveals and
    seals a at α, tags it `α!`, `ƛ x` returns it, `？α` untags it
    (`tag-untag`), the reveal unseals it: a.  The right returns its
    argument.  Related at X's relation in both directions.
  * The source is not read as `★` (`genSrc★`): a `gen`'s source is not
    a variable (`var-to-nonstar-nonvar-impossible` at the body), so the
    world cast is a `gen` (`cwG`), a value (`genValueL`).
  * At a clause (`MainGL.Clause`, descriptor `sdesc Xs Ys c₀`, type T):
    the left's `β-gen` (`allocL`, counted in `≺` only) in
    `worldLE w′ tg` with α's tag `tg = (nothing , seals α Xs Ys c₀)`
    (renamed past α); `LamOnly` reveals α (slack g = 1 into `★` in
    `≻`); inside, the induction hypothesis at the body cast c.  Its
    interpretation reads X as α with α's entry as the relation, both
    sides (`δ′`, equivalent to `LamOnly`'s `δβ`; `δl δ′` is literally
    `extsᵗ`, so the left environment is
    `gen-SubstEnv∼ (renSE ρ sL)` and the cast equation `castL₂` is
    `rns`/`rq-gen`, as case 7's right).  The source p is weakened past
    X (`wk-onlyᵖ`, `𝒱-ren` at `wk-onlyᴿ`).
  * X's base cases (`NewVar`, at the world's tag `tags≡`): `selfO`
    (`id α`) by `β-id`; `fromO` (`？α`, mode `★∼X`) by `tag-untag`
    (`★` reads α's tag at the same stage: X's entry) or blame at
    another ground; `toO` (`α!`, flipped, mode `X∼★`) is a value, read
    at `★` through α's tag at the same stage.  `toO` unflipped and
    `fromO` flipped are refuted by the mode.
  * Into `★` the right's injection carries over from the source
    (`injSame`: a `gen` keeps the shape, `shapeG`; the source's ground
    by `lift⇒`/`lift∀` and `injTopOf`, read at `tickR`).
  * No new hypothesis: the `CastHyp.var` change above, and lemmas.
* **The `VarI` change.**  `selfO`, `toO`, `fromO` now have the right
  value unmoved (they had a right `id ★`, which `dropIdR` adds back:
  `caseVarO = dropIdR (id Z) caseVarL`); new field `selfPL`, the left
  `self sL Z` alone at a paired variable.  `genTo`/`genFrom`/`selfP`/
  `toP`/`fromP` are unchanged.
  * Producers: `VarI-ext`, `VarI-≅` (`flipHyp`, `CastHyp-↑`),
    `VarI-extG`, `VarI-extGF` (case 7), `VarI-extP` (`caseAllPair`):
    the old variables as before; at a new left-only variable
    `selfO-only` (`proof/LR/IdentityCast.agda`) now with the right
    unmoved; at a new paired variable `selfP-pair` (the left
    identity-cast lemma, `relBelowS-closed`).  Their equation
    `νR₁ ≡ νR₂` is gone: it only moved the right `id ★`.
  * Dischargeability by the fundamental lemma (paper check).  There
    Φs = Φt, δ maps every variable to a store variable α, and the
    world casts are `id α`, `α!`, `？α`.
    * `selfPL`, `selfO`: `Vl ⟨id α⟩` takes `β-id` (a left step:
      counted in `≺`, where `𝒱` is downward closed; free in `≻`), then
      the relation relates `Vl` to `Vr` unchanged.
    * `toO`: `Vl ⟨α!⟩` is a value; at `★⊑★` it reads
      `starGround (＇ α) = tagRel (tag w α)`, which for a left-only α
      is `(nothing , e)`, so `entry e` at the same stage: the relation for α
      itself.  No stage is lost (the old form, with the right's `β-id`,
      was weaker).
    * `fromO`: `Vl` related at `★` is `W ⟨G!⟩`; if G = α, the left's
      `tag-untag` (counted in `≺`: `entry` at k gives the relation at
      k − 1 by downward closure; free in `≻`); otherwise the left
      blames.  Stage 0 is `ℰ-zero`.
    None reads the right's environment.  No counterexample; the stop
    rule did not fire.

**Case 7 probe** (`proof/LR/Case7Probe.agda`, deleted; in git history, a
relation gate of `All.agda`).  Left `∀ᶜ`, right `gen`, from `∀⊑` to `∀⊑∀`.

* **The example** (checked: eager casts, precisions, runs by `Eval`).
  * Casts: left `cl = ∀ᶜ (id X ↦ id X) : ∀X.X→X ∼ ∀X.X→X`; right
    `cr = gen ((Y!) ↦ (？Y)) : ★→★ ∼ ∀Y.Y→Y`, Y of mode `★∼X`.
  * Source `p : ∀X.X→X ⊑ ★→★` (`∀⊑`, X left-only); target
    `r : ∀X.X→X ⊑ ∀Y.Y→Y` (`∀⊑∀`, X paired with Y).
  * Values `Vl = Λ ƛ x`, `Vr = ƛ y` (typed at `★→★`).
  * Run at `[ℕ] · 3`.  Both return 3.  The right's `β-gen` allocates
    α′ := ℕ; after three steps it is
    `((ƛ y) · (($3 ↓ seal α′ ℕ) ⟨α′!⟩)) ⟨？α′⟩ ↑ unseal α′ ℕ`
    (`right3`).  So `ƛ y` receives `($3 ↓ seal α′ ℕ) ⟨α′!⟩`
    (`rightArg`), and the left's function receives `$3 ↓ seal β ℕ` from
    its own `Λ` (`leftArg`).
  * The hypothesis must therefore relate the left's argument `$3` to
    the right's `($3 ↓ seal α′ ℕ) ⟨α′!⟩` at X (left-only).  The goal
    relates `$3` to `$3` at X (paired), descriptor `ι⊑ι`, no seals.
* **Verdict.** No counterexample: the statement looks true here.  The
  left only ever sees its arguments under its own seal β, so it cannot
  tell the case-7 pair from a pair the hypothesis covers.  But case 7
  is not provable from the current statement, for two independent
  reasons, both checked.
  * **Obstruction 1: the body's induction hypothesis is vacuous**
    (`no-body-source`).  The body casts are `id X ↦ id X` and
    `(Y!) ↦ (？Y)`.  `CastCase` at them needs one `Ψ : Corr 1 1` with
    `Ψ ⊢ X→X ⊑ ★→★` and `Ψ ⊢ X→X ⊑ Y→Y`.  The first needs X left-only,
    the second X paired.  No Ψ derives the first.
  * **Obstruction 2: Gap D2** (`noRel`, `noExample`).  In `≺`, at every
    positive stage, no left-only clause relation (`onlyRelS` of an `OnlyS`
    descriptor) relates a constant to a right value injected at a store
    variable.  A constant is unsealed and untagged; every core into `★`
    needs a left seal, a left tag, or a right injection at a base type,
    a function or `∀★` (`noCore`), except `∀⊑`, whose instantiation of a
    constant is stuck (`stuck≺`).  So the hypothesis's clause says
    nothing about `($3 , ($3 ↓ seal α′ ℕ) ⟨α′!⟩)`.
* **Proposed change.**
  * **Statement: two correspondences.** `Φs ≼ Φt`: `≼gen` makes a
    variable left-only in the source and paired in the target
    (`only Φs ≼ pair Φt`); the other constructors keep it.  `ρ≼`
    embeds the source's right context into the target's.  The lemma
    takes `p : Φs ⊢ C ⊑ C′s`, `r : Φt ⊢ A ⊑ A′`, the right cast at
    source `renameᵗ ρ≼ C′s`, and interpretations δs, δt that agree
    except at the `≼gen` variables.  The current statement is
    `≼-refl`.  On the example: `≼gen ≼[] : only [] ≼ pair []`, with
    `bodyP : X→X ⊑ ★→★` and `bodyR : X→X ⊑ Y→Y` (`bodySrc`).
  * **Both polarities.** A function's domain flips the cast's
    direction, so the domain's hypothesis has source Φt and target Φs.
    In the example the domain cast `α′! : α′ ∼ ★` takes the target's
    pair `($3 , $3 ↓ seal α′ ℕ)` to the source's
    `($3 , ($3 ↓ seal α′ ℕ) ⟨α′!⟩)`.  So the lemma is stated for both
    orientations of `≼` (all gen-bound variables flip together), and
    `flipHyp` swaps them.
  * **Relations.** At a `≼gen` variable X with δt's right type `＇ α′`,
    δs's relation is δt's relation under a right tag:
    `tagΩ α′ (rel δt X)`, which relates `(V , W ⟨α′!⟩)` when δt's relation
    relates `(V , W)`.  On the example it relates
    `($3 , ($3 ↓ seal α′ ℕ) ⟨α′!⟩)` at every stage below the clause's
    (`relS-ex`).  In `≻` it should read δt's relation one stage down
    (guarded, as entries with right seals are, `modeOf`): a left `gen`
    (case 5) projects `?β` without a counted step.
  * **Base cases** (new `VarI` fields at `≼gen` variables): left
    `self` (`refl∼ T`, the identity-cast lemma); right `？α′` from
    `tagΩ` to δt's relation (one counted right step, `tag-untag`, which
    pays for the `≻` guard), and `α′!` from δt's relation to `tagΩ` (a
    value at once; downward closure in `≻`).
  * **Relation: Gap D2's wrappers.** The right list of a sealed
    descriptor holds wrappers, `seal Y` or `tag Y` (`repR` after a
    tag is `★`, `peelSR` peels a tag by `IsInjVarᴿ`).  `OnlyS` becomes
    "well formed with right type `★`", which is `CoreStar` when there
    are no wrappers (Gap D1 is that case).  `onlyRelS` peels the right
    wrappers too.  The hypothesis's clause is then read at
    `sdesc Xs (tag α′ ∷ seal α′ ∷ Ys) c`, whose relation is δs's.
* **Proof plan for case 7 with the change** (no replay: both sides act
  at the type application).
  1. Left `β-∀` to `(Vl ⦂∀ [Tl]) ⟨c₁ [Tl]ᶜ⟩`; right `β-gen`
     (`bind Tr`, counted in `≻`) to `(⇑Vr ⟨c₁′⟩) ↑ 〖α′ , Tr ↑ B′〗`.
     The world gains α′ on the right and no left tag.
  2. Bind around the right's reveal frame: `revR`, mode `r-pair` at
     α′, from `relBelowS (sdesc Xs (α′ ∷ Ys) c)` to the goal's
     `relBelowS c`, as in case 6's `innerFrom` (`RConvI-newR`,
     `SealNewR`).
  3. Inside, the hypothesis's `allOnly` clause at the wrapper
     descriptor, in the world after α′.
  4. Bind with the induction hypothesis at `c₁` against `c₁′`, at
     `≼gen` (forward polarity).  The right needs no cast substitution:
     `gen-SubstEnv∼` already puts `？(id α′)` at Y.  The left is case 6's
     `castL₂`.
  5. `VarI` at the old variables by `VarI-ext`'s pattern; at X the new
     base cases above.
  6. Backward reduction (`ℰ-anti-≺`, `ℰ-anti-≻`).
* **Not covered:** a right `gen` over a `∀` source (`gen (∀ᶜ …)`),
  where the source precision may be `∀⊑∀` with X paired with the
  source's own binder; and a target by `∀⊑`.  Both are examined in
  "Case 7: done" below.
* **Status: the relation part is applied** (D2 wrappers, D-1; see "The
  D2 wrappers" and "Case 7: status" below); the two correspondences
  are not.  Refinements found while planning it:
  * Entries need the wrappers too, not only sealed descriptors.  The
    fundamental lemma's left-only `Λ` (`lamOnly`) gives its variable
    the entry `seals β Xs Ys c` built from the clause's descriptor
    `sdesc Xs Ys c`; once `allOnly` quantifies over descriptors with a
    right tag, that entry must hold the tag.
  * With right wrappers, `onlyRelS` should read the core by
    `relBelow` (as the pair clause does), not by `relG`.  Then the
    source relation at the example's descriptor
    `sdesc Xs (tag α′ ∷ seal α′ ∷ Ys) c` is exactly `tagΩ α′` of the
    target relation `relBelowS (sdesc Xs (seal α′ ∷ Ys) c)`, at the same
    stage, in both directions.  The base case `α′!` (no right step)
    then needs no downward step, and `？α′` costs the right one counted
    step (`tag-untag`).
  * Size of the port: the statement change touches every proved case
    (`CastCases`, `CastCases2`, `CastCases3`, `Case6`, `CastInduction`,
    `CastLemma`), since case 7's body casts reach the `↦` case under
    `≼gen`; the wrappers touch `proof.LR.Desc`, `proof.LR.Relation`, `Monotone`,
    `InterpProps`, `WorldProps`, `SubstLemma`, and the conversion
    lemmas and oracle (`ConvLemma`, `ConvMain`, `ConvRight`,
    `ConvClose`, `ConvLambda`).
* **Dischargeability of the change (checked on paper).**  No
  counterexample; the stop rule did not fire.
  * The fundamental lemma's `⟨⟩⊑⟨⟩` case uses `≼-refl`: `Φs = Φt = Φ`,
    `δs = δt = δ`, no `≼gen` variable.
    * The new `VarI` fields (`？α′`, `α′!`) quantify over `≼gen`
      variables, so they are vacuous there.
    * "δs and δt agree except at the `≼gen` variables" is reflexivity.
    * `flipHyp` sends `≼-refl` to `≼-refl`, `CastHyp-↑` keeps it.
  * The wrappers widen `allOnly` (it quantifies over more
    descriptors), so the fundamental lemma must establish the clause at
    `sdesc Xs (tag α′ ∷ seal α′ ∷ Ys) c` too.  Its producer is `lamOnly`
    (left-only `Λ V` against `Vr`): the right does not move, and β's
    store entry `seals β Xs (tag α′ ∷ seal α′ ∷ Ys) c` peels the same
    right wrappers as the clause relation, then reads the core one stage
    down (a nonempty right list is `later` in `modeOf`), as `relBelow`
    does.  So the reveal of β (mode left) relates entry and clause relation
    as now, with one more peeling step on the right (`IsInjVarᴿ` for
    `tag`).  The other producer, `•⊑`, instantiates at `desc q env envR`
    (no wrappers), unchanged.
  * Forcing example of the wrappers (repeated from above): case 7 at
    `[ℕ]·3`, the right's argument `($3 ↓ seal α′ ℕ) ⟨α′!⟩` against the
    left's `$3`; no wrapper-free `OnlyS` relation relates them (`noRel`).
  * Forcing example of the two correspondences: the body casts
    `id X ↦ id X` and `(Y!) ↦ (？Y)` need X left-only at the source and
    paired at the target (`no-body-source`).
  * One adjustment found while checking: if `onlyRelS` reads its core by
    `relBelow` (strictly below its bound), then the guarded clause
    `allOnlyG` must bound its relation by n′, not n′ − 1.  With `relG`, the
    bound n′ − 1 gives the relation at every stage ≤ n′ − 1; with
    `relBelow`, the bound n′ − 1 loses stage n′ − 1, which a body at
    stage n′ reads (`funStar` at n′ − 1).  With the bound n′ the two
    agree at positive stages up to n′ − 1 (`𝒱≻ = G` into `★`); they
    differ only at stage 0 (`G 0 = ⊤`), where the substitution lemma
    is not used.
* **Status of the port: done up to the two correspondences** (see "The
  D2 wrappers" below).  Order planned: `proof.LR.Desc` (wrappers in
  `SDesc` and `Entry` right lists, `repR` after a tag is `★`), then
  `proof.LR.Relation` (`peelSR`/`peelR` peel tags, `onlyRelS` by
  `relBelow`, `allOnlyG`'s bound), then `WorldProps`, `Monotone`,
  `InterpProps`, `SubstLemma`, the conversion lemmas and the oracle,
  `IdentityCast`, then the cast lemma's statement with `Φs ≼ Φt`
  (`CastLemma`, `CastCases`–`CastCases4`, `Case6`, `CastInduction`), then
  case 7 itself.  No intermediate point between the first two steps
  type-checks: changing `SDesc` breaks every file that peels a right
  seal.

**Part B: stopped before the port.**  The definitions are unchanged.
The refinement "`onlyRelS` reads its core by `relBelow`" (above)
breaks the proved lemma `lamOnly` in `≻`, so the stop rule fired.

* **The crux, checked in Agda** (a temporary probe, not kept).  Take
  the function core `q = ℕ→ℕ ⊑ ℕ→ℕ` with `f = λx.x` and `g = λy.7`.
  * `𝒱 ≻ 1 q` relates f and g, because every right application runs
    its one counted step.
  * `𝒱 ≻ 2 q` does not: the argument 3 gives 3 against 7 at stage 1.
* **Counterexample: `lamOnly` (`proof/LR/ConvLambda.agda`) with
  wrappers.**
  * Setting: `≻`, stage 2.  Left store `[β := ℕ→ℕ]`, right store
    `[α′ := ℕ→ℕ]`.  Descriptor `c = sdesc [] [tag α′ , seal α′]
    (desc q [] [])`.  It is `OnlyS`, since its right type is `★`.
    Body precision `X⊑★`, with X left-only.
  * Body terms: left `Ml = f ↓ seal β (ℕ→ℕ)`, right
    `Mr = (g ↓ seal α′ (ℕ→ℕ)) ⟨α′!⟩`.
  * Hypothesis: β's store entry is `seals β [] [tag α′ , seal α′]
    (desc q [] [])`.  Its right list is not empty, so it is read
    `later`: at stage 2 its contents are `𝒱 ≻ 1 q`, which holds.
  * Conclusion: the left's reveal of β, which `≻` does not count,
    gives f, and the right is a value.  The clause relation at stage 2
    reads `𝒱 ≻ 2 q` by `relBelow`, which fails.
  * No entry can do better.  An entry reads its core one stage down
    (Section 6.11), and in `≻` a left-only reveal does not pay for
    that stage.
  * Case 5 (a left `gen`, open) fails the same way, with no way out.
    Its world tag `(nothing , seals α Xs Ys c)` must be syntactic,
    and its `？α` is not counted in `≻`.
  * The paper check above says that an entry "reads the core one stage
    down ..., as `relBelow` does".  That is wrong, because `relBelow`
    reads the core at the same stage.  The check holds only where the
    reveal is counted: in `≺`, and for `Λ⊑Λ`.
* **Also found.**  In `≻`, the unguarded `allOnly` would need its
  `relBelow` bound at n′ + 1, not n′.  At the bound the relation is
  empty, and `•⊑` reads it there: a function argument at the clause's
  own stage.
* **Proposed fix (not applied): guard the wrapped relations in `≻`.**
  This is what Section 6.6 asks of every relation into `★`.
  `onlyRelS` peels the left seals and the right wrappers, then reads
  the core as follows:
  * in `≺`, by `relBelow`, as now;
  * in `≻` with no right wrapper, by `relG`, as now;
  * in `≻` with a right wrapper, one stage down: `⊤` at stage 0, and
    `relBelow` at k at stage k + 1.  This is exactly how an entry with
    the same wrappers reads it (`modeOf`).

  `allOnlyG` keeps its bound n′ − 1.
  * Paper check for the fundamental lemma.  In `lamOnly` with the entry
    `seals β Xs Ys c`, the entry and the relation both read the core at
    stage k − 1 when used at stage k in `≻`.  Case 5's tag entry is the
    same.  Nothing changes in `≺`.
  * Cost 1, case 6 (proved).  Take a goal descriptor with a right tag.
    In the reveal's conceal direction, the goal's relation (core at k − 1)
    must give the hypothesis's pair relation (core at k).  This is `SealR`
    in `proof/LR/ConvRight.agda`, from target at k to source at k.  On
    the crux pair at k = 2 it fails.  In `≻`, however, the conceal only
    has to give the source at k − 1: the right's argument reaches the
    unconverted function only after the proxy's counted `β` step.  So
    `SealR`'s conceal in `≻` should be weakened to stage k − 1, and
    `revR` re-proved with that slack.
  * Cost 2, case 7.  In `≻` the source relation is the tag wrapper around
    δt's relation one stage down.  `？α′` takes it to δt's relation with the
    right's counted `tag-untag` step; `α′!` uses downward closure.  In
    `≺` the wrapper is at the same stage, as planned.
* **Decision: adopted.**  The rule behind it and the audit are in "The
  wrapper rule" below.  The weakening of `SealR` is done; the relation
  itself waits for the D2 wrappers.

**F1 and F2: the `∀⊑`-into-`★` clause** (done;
`proof/LR/Relation.agda`, `proof/LR/HardRowsProbe.agda`, deleted; in git history).

* **F2: in `≻` the guard was paid twice** (probe B).
  * Casts: left `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★`, right `？(★→★)`.
    Source `∀X.X→X ⊑ ★` (X left-only), target `★→★ ⊑ ★→★`.  Values:
    left `Λ ƛ x`, right `(ƛ (0!)) ⟨(★→★)!⟩`.
  * Old relation, stage 3: `G 3` read the clause at stage 2, and its
    body `X→X ⊑ ★` is `G` again, read at stage 1 (`funStar 1`): the
    right's applications only had to run 1 step, which they do, so the
    hypothesis held.  The goal fails at 3 (`goalB`): the right projects
    in 1 counted step, leaving stage 2 for `★→★ ⊑ ★→★`, and the
    arguments `5!`, `5!` give `5!` against `0!` at stage 1.
  * The same data refuted the fundamental lemma's `•⊑` at `B = ★` in
    `≻`: the clause at 2 gives `funStar 1`, `funStar 2` is needed.
  * New clause (`allOnlyG`, `Gᵇ`):

        G (suc k) {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
          injOf p Vr × allOnlyG ≻ (suc k) p w δ Vl Vr
        allOnlyG d (suc k) p w δ Vl Vr =
          ∀ e {n′} (le : n′ ≤′ suc k) c → OnlyS c
          → ℰᵍ d n′ w′
              (λ le′ w″ e′ → Gᵇ≤ d (≤′-trans le′ le) p w″
                (extOnlyI (leftTyS c) (sem (onlyRelS d (∸1-≤′ le) c))
                  (δ ↑ᴵ e) ↑ᴵ e′))
              (Vl ⦂∀ … [ leftTyS c ]) Vr

    The body is read at every stage n′ ≤ k + 1; the new variable's relation
    is bounded by n′ − 1 ≤ k.  The bound loses nothing: a body is not a
    variable, so at stage n′ it reads its relations below n′ only.
  * Why `Gᵇ`, not `𝒱` or `G`, reads the body: with either, the
    termination checker rejects the cycle "`𝒱 n` at a `∀⊑` not into
    `★`, its relation at n, `G n` at the relation descriptor's derivation (any
    derivation), this clause at n, the body at n", in which no argument
    decreases.  `Gᵇ` is `G` at bodies only (it is `⊥` at `★`, a base
    type and a variable, which are not bodies), so at a given stage it
    calls itself only on a smaller body.  At positive stages it is `𝒱`
    at a body (`Gᵇ⇔𝒱`).  The relation's upper bound k must also be visible:
    `allOnlyG` matches the clause stage `suc k`.
* **The matching guardedness refinement** (done).
  * Conversion lemmas: in `≻`, at a body into `★`, the lemma at stage
    k + 1 needs the bound k only (`rev★G`, `con★G`).  The left-only
    cases take a slack g (`OnlyRev`, `OnlyCon` over `OnlyCl d g`: the
    stage may exceed the bound by g, the new variable's relation is bounded
    by the stage minus g, its conversion hypotheses are at bound
    s ∸ g).  g = 0 is the old `allOnly`, g = 1 the guarded clause.  The
    closure oracle uses it: `StarG` closes `G (k + 1)` at bound k.
  * Substitution lemma: `Gᵇ-subst` at stage n needs the substitution
    hypotheses up to n only (`n ≤ N`).
  * Identity casts: `idB`, `idG` on the guarded clause.
* **F1: the clause said nothing about the right's tag** (probe C).
  * C1.  Casts: left `∀ᶜ (id ↦ id) : ∀X.X→X ∼ ∀X.X→X`, right
    `？(★→★)`.  Source `∀X.X→X ⊑ ★`, target `∀X.X→X ⊑ ★→★`.  Values:
    left `Λ ƛ x`, right `0!` (injected at ℕ).  Old relation, `≺`,
    stage 1: the clause held because the left's instantiation takes the
    one counted step, whatever the right is.  The goal fails
    (`goalC`): the left is a value and the right's projection blames.
  * C2.  Left `gen (∀ᶜ (id Z ↦ ？X)) : ∀Z.Z→★ ∼ ∀X.∀Z.Z→X`, values
    `Λ ƛ (0!)` against `0!`; the same failure (`goalG`).
  * New conjunct `injOf p Vr`, stage-free: at every stage in `≺`, and
    in `G (suc k)` in `≻` (`G 0 = ⊤` is kept, so that every relation is
    `⊤` at stage 0).  The body predicts the ground:

        injOf (⇒⊑★ p q) V = injFun V      -- V = W ⟨ c ⟩, c injects at ★→★
        injOf (∀⊑ Anv z p) V = injOf p V
        injOf (∀⊑★ p) V = injAll V        -- c injects at ∀★
        injOf p V = ⊤                     -- not bodies

    Examples: `∀X.X→X ⊑ ★` predicts `★→★`; `∀X.∀Y.X→Y ⊑ ★` predicts
    `★→★`; `∀X.∀Y.X→X ⊑ ★` (Y dead) predicts `∀★`.
  * The probe's hypotheses are now refuted (`noHypC`, `noHypG`: `0!` is
    injected at ℕ).  Probe B's hypothesis (the old `hypB`) was deleted:
    its refutation needs the left's runs under the new clause, which is
    `goalB`'s argument again.
  * Preserved by world monotonicity (`injOf-rename`), equivalent
    interpretations, the conversion lemmas (the right is not converted
    at `★`, or takes an identity step), identity casts, renaming
    (`injOf-ren`) and substitution (`injOf-subst`: a body is not a
    variable, and a dead `∀` stays a dead `∀`).
* **Dischargeability (checked on paper).**  No counterexample was
  found; the stop rule did not fire.
  * F1 by `lamOnly` (left-only `Λ V` against `Vr`): the right does not
    move, and V is a value.  The fundamental lemma's hypothesis for V,
    at stage 1, gives a pair of values at the body's derivation, in
    `≺` (the left takes 0 steps) and in `≻` (the right takes 0
    steps).  At a positive stage the body's clause carries the tag:
    `funStar`'s `IsInj⇒`, `allDeadStar`'s `IsInj∀`, or the nested
    `injOf`.  So `injOf p Vr` holds, at every stage of the goal, from
    the hypothesis at stage 1.
  * F1 by the cast lemma's producers (a goal target `∀⊑` into `★`):
    with a right `c′ !` the right value is injected at the ground of
    `c′`, and `groundAgree` with `injOf-fun`/`injOf-all` gives the
    conjunct; with a right `id ★` the right value is the hypothesis's,
    and the source `∀⊑` into `★` has the same shape as the target
    (`shape-cast`), so its conjunct carries over (the converse of
    `injOf-sf`, not yet stated).
  * F2 by `lamOnly` in `≻`: the left steps without a count; the body's
    store entry `seals β Xs [] c` is read by `G` at the same stage,
    while the clause's relation is bounded one stage down.  So `lamOnly`'s
    conversion takes slack 1: β's conversion hypotheses at bound
    s − 1 (entry and clause relation agree there), the body converted at
    stage s by `rev★G`, the relation's oracle at s − 1.  All pieces exist;
    `LamOnly` itself is still stated for `allOnly` (g = 0).
  * F2 by `•⊑` in `≻` at `B = ★`: the clause at the value's stage n′
    gives the body at n′ (probe B needs `funStar 2` at 3, and gets it);
    `Gᵇ-subst` needs the substitution up to n′, which the relation bounded
    by n′ − 1 gives in `≻` (`onlyBound`).
  * F2 by case 4 (left `inst`) and case 5 (left `gen`): the hypothesis's
    clause is read at the goal's stage, its body at that stage after
    the left's reveal (slack 1) and the substitution `X ↦ ★` (up to
    that stage).  On probe B this is exactly the `funRel ≻ 2` at
    `★→★ ⊑ ★→★` that `goalB` asks for.
  * Case 7 (two correspondences, wrappers) is not affected: the slack
    and `Gᵇ` concern the stage and the derivation, not the descriptors.

**Ground agreement** (`proof/LR/GroundAgree.agda`, done).

* **Shapes.**  `shapeOf : Ty Δ → Shape Δ`: a base type, a variable, a
  function `sf`, `★` `sn`, and `sa` for a `∀` whose ground is `∀★` (its
  variable does not occur, or `∀X.X`); a `∀` whose variable occurs has
  its body's shape (`down`).
* **Casts keep the shape** (`shape-cast`): for `c : μ ⊢ A ∼ B` with
  A, B not `★`, `shapeOf A ≡ shapeOf B`.  The one nontrivial case is
  `∀ᶜ`, whose binder has mode `X∼X`: a variable of mode `X∼X` occurs in
  a cast's target exactly when it occurs in its source (`occ→`,
  `occ←`).  Example: no cast `Y→Y ∼ ★` exists at Y of mode `X∼X`
  (Y would occur in `★`), so `∀Y.Y→Y` is never cast to `∀★`.
* **Precision relates the shapes** (`shape-prec`): for `C ⊑ C′` with
  `C′ ≢ ★`, `ShapeRel Φ (shapeOf C) (shapeOf C′)` (equal, variables
  paired by Φ).
* **Statement:**

      groundAgree : Φ ⊢ C ⊑ C′ → C′ ≢ ★
        → ν ⊢ C ∼ B → B ≢ ★ → ν′ ⊢ C′ ∼ B′ → B′ ≢ ★
        → ShapeRel Φ (shapeOf B) (shapeOf B′)

  No eagerness and no mode hypothesis is needed.
* **Uses.**
  * `ground⊑`: two grounds with related shapes are related by
    precision, the hypothesis the `!` against `!` row needs at the
    grounds.  Example: left `(inst ((？X) ↦ (X!)))!` from `∀X.X→X`,
    right `(c₀′)!` from `∀Y.Y→Y`: both grounds are `★→★`.
  * `injOf-fun`, `injOf-all`: a left type `B ⊑ ★` whose shape is
    related to the right's ground predicts it (F1's producers).
  * `⊑★⇒★`: at function shape, `B ⊑ ★→★`, the target of the
    hypothesis in the row `inst` against `(inst)!`.  Example (probe A):
    left `inst (？X ↦ X!)`, right `(inst (？Y ↦ Y!))!`, target
    `★→★ ⊑ ★`: the hypothesis at `inst` against `inst` is at
    `★→★ ⊑ ★→★`.
* **Right starFree** (`CastHyp.starFreeR`, `proof/LR/CastLemma.agda`).
  * Forcing example: ν′ = `[X∼★]`, the right `((？Y) ↦ id ★)!` from
    `Y ⇒ ★` with `σR Y = ★`.  After σR it is `(id ★ ↦ id ★)!`, an
    injection that takes no `ground` step, while the left's
    `(c !)` (c not the identity) does: the `!` against `!` row has no
    proof there.
  * The field: `starFreeR : ∀ Y → ν′ ‼ Y ≢ X∼X → σR Y ≢ ★`, the mirror
    of `starFree`.  With it the right's collapse is refuted by the same
    lemmas (`collapse!ι`, `collapse!⇒`, `collapse!∀` are generic in the
    substitution).
  * Dischargeability, checked on paper:
    * fundamental lemma: σR sends every right type variable to the
      store variable of its `Λ` (`＇ α′`), never `★`;
    * `CastHyp-↑` (renaming keeps non-`★`, `ren≡★`) and `flipHyp`
      (`flipVar∼ X∼X = X∼X`): mechanized;
    * case 6's `hyp₂`: the right environment is still ν′, since the
      hypothesis is at `c₁′ [★/0]ᶜ` (the right's bound variable is
      substituted away, not kept at `★`); σ₂ is σR renamed
      (`σeq`): mechanized;
    * a right-only `inst` in the open rows (`∀instOnly`, and
      `inst` against `inst`) uses its hypothesis at `c′ [★/0]ᶜ` as
      case 6 does, so no right variable is sent to `★`;
    * a right `gen` (cases 1, 7): its variable has mode `★∼X` and σR
      sends it to the store variable `α′` that `β-gen` allocates;
    * a right `∀ᶜ`: its binder has mode `X∼X`, so the field is not
      asked even when the type argument is `★`.
* **Rows wired** (`proof/LR/CastCases4.agda`, `CastInduction`).
  * `!` against `!` (`case!!`): the grounds are related by `ground⊑`
    (`gpair`).  Ground variable: `VarI.toP`.  Closed ground: both casts
    the identity: both sides are injections (`injPairι`, `injPair⇒`,
    `injPair∀`; the pair clause at `★⊑★` is `★`'s `∀★` payload one
    stage down, `pair→dead★`); neither the identity: both `ground`
    steps (`ℰ-step2`), the hypothesis at the grounds, both injections;
    a collapse is refuted by `starFree` (left) or `starFreeR` (right);
    only the left the identity: then the right is too (`aboveι`,
    `above⇒`, `above∀`); only the right the identity at ι: refuted
    (`belowι`).
  * **Left open (`RowIdR`): only the right the identity, at `★⇒★` or
    `∀★`.**  Example: left `((？ℕ) ↦ (ℕ!))!` from `ℕ→ℕ`, right
    `(id ★ ↦ id ★)!` from `★→★`, at `ℕ→ℕ ⊑ ★→★` to `★⊑★`.  In `≻` at
    stage k + 1 the goal is `★`'s `★⇒★` payload, `funRel ≻ k` between
    `Vl ⟨c⟩` and `Vr`.  The hypothesis at c against `id ★ ↦ id ★`
    relates `Vl ⟨c⟩` to the proxy `Vr ⟨id ★ ↦ id ★⟩`, whose every
    application takes three counted right steps that `Vr`'s does not
    (`β-⇒` of the proxy, `β-id` on the argument and on the result), so
    an argument at stage k needs the hypothesis at k + 3 > k + 1.  Not a
    counterexample: on the example the goal holds (the left's
    applications blame on an argument not tagged ℕ and otherwise tag
    `Vl`'s result, which the hypothesis relates to `Vr`'s, at the
    argument's own stage).  It needs a
    lemma dropping the right's identity proxy, the same as the open
    `↦` against `id ★` row.
  * `inst` against `(inst)!` (now `bang⇒`, any left cast): at ground
    `★⇒★` into `⇒⊑★`: the right's `ground` step (counted in `≻`), the
    hypothesis at `inst c` against `inst c′` at `⇒⊑⇒`, and the right's
    injection alone (`injR⇒`).  The left `inst` field of `Rows` is split by the
    right's head (`rowInst` for non-injections; injections are done).
  * **Done since:** the right's ground `∀★`, and target `∀⊑` into `★`
    (left `inst` whose target is a `∀` over a left-only variable, e.g.
    `∀X.★→X`): the hypothesis at the lifted target, then the injection
    with the relation bound lowered (`proof/LR/CaseBInj.agda`, below,
    "Two-sided rows").

**The wrapper rule** (stage bookkeeping of wrappers, audited; done for
everything that needs no new descriptor syntax).

* **The crux, again.**  At `q = ℕ→ℕ ⊑ ℕ→ℕ`, `f = λx.x` and
  `g = λy.7` are related by `𝒱 ≻ 1 q` (every right application runs its
  one counted step) but not by `𝒱 ≻ 2 q` (the argument 3 gives 3
  against 7 at stage 1).  F2, the `allOnlyG` relation bound, the case-7
  relation and `SealR` were all this pair read at the wrong one of the two
  stages.
* **Wrappers.**  A *right wrapper* is a seal `V ↓ seal Y R` or an
  injection `V ⟨ G ! ⟩` (G a store variable, `★⇒★`, `∀★` or a base
  type) around the right value.  The right removes it by a step of its
  own: `conceal-reveal` for a seal, `tag-untag` (or `？G`'s `ground`
  step) for an injection.  `≻` counts these steps; `≺` does not.  A
  *left wrapper* is the mirror, and its removal is counted by `≺` only.
  Adding a wrapper costs no step: `W ⟨ α′ ! ⟩` and `W ↓ seal α′ R` are
  values.
* **The rule.**  Call the wrappers of the side that d counts d's
  *counted wrappers*.
  * (R1) A relation that peels a nonempty run of counted wrappers reads
    its core one stage down: `⊤` at stage 0, the core at k at stage
    k + 1.  One stage for the whole run, however long.
  * (R2) Exception: a pair-clause relation (`relBelowS`) reads its core at
    the same stage, but only strictly below its clause's stage n′.  The
    clause's strict bound is the stage that R1 would charge.
  * (R3) A relation that peels only uncounted wrappers reads its core at
    the same stage; in `≻` with a core into `★`, by `G` (guarded,
    Section 6.6).
  * (R4) A lemma that turns an R1 relation into an R2 relation must take a
    counted step of the counted side in between, or borrow one that its
    caller has already taken.
* **Why R1, from the reduction rules.**  Consumers: in `≻` the right's
  unseal or untag is a counted step, so a consumer that peels a right
  wrapper at stage k may continue at k − 1.  Producers: adding the
  wrapper takes no step, and the core at k gives the core at k − 1 by
  downward closure.  So reading one stage down always suffices.  It is
  also necessary wherever a relation must be produced with no counted
  step from another that reads one stage down: a store entry reads its
  contents one stage down (Section 6.11; with a right seal its mode is
  `later`), and a left-only reveal (`lamOnly`), a left `gen`'s
  projection `？α` (case 5) and a left `inst` (case 4) are not counted
  in `≻`.  Every relation they produce behind the same right wrappers
  must read the same stage as the entry: one down.  That is the Part B
  counterexample.
* **Why R2 is consistent.**  A pair-clause relation is produced only by a
  conversion in which the counted side steps, or as the clause's body
  relation, read below the clause's stage.  Its one crossing with an R1
  relation and no step is the right-only conceal (`SealR`), fixed below.
  The alternative, making `relBelowS` itself R1 in `≻`, also works on
  paper, but it changes `sealS→`, `sealSR→`, `entryP⇔`, the oracle's
  `wrapR` and `Case6` at once; R2 with the `SealR` fix touches only
  `ConvRight` and `Case6`.
* **In `≺`** the rule is the mirror: entries (always a left seal) read
  one stage down; `star ≺` charges a stage at the left injections
  `★⇒★`, `∀★` (`funStar`, `allDeadStar` at `★⊑★` and k); the right
  injections of `funStar ≺` and `allDeadStar ≺` are uncounted and read
  at the same stage (R3).

**The audit** (every place where `≻` reads a relation, entry, core or clause
body; "consistent" means a convention other than R1 that no proved or
planned lemma crosses without a step):

| place | stage read | rule | verdict |
|---|---|---|---|
| `𝒱 ≻ n` into `★` | `G n` | R3 / guard | agrees |
| `G (k+1) ★⊑★` | `star ≻ (k+1)`; grounds `★⇒★`, `∀★` at k; `＇ X` by `tagRel` at k + 1 | R1 at the right ground injection | agrees |
| `tagRel (just Y , e)` | right `Y!` peeled, then `entry` at the same stage | R1 (right tag) | agrees when e has a right seal (`later`); with e's right list empty it reads `G` at the same stage: stronger than R1, consistent, and unreachable (a right value tagged at a store variable has type `＇ Y`, so it is sealed by Y) |
| `tagRel (nothing , e)` | `entry` at the same stage | R3 | agrees |
| `G (k+1) ι⊑★` | no contents | — | agrees |
| `G (k+1) (⇒⊑★ p q)` | `funStar ≻ k` | R1 (right `★⇒★!`) | agrees |
| `G (k+1) (X⊑★ x)` | the relation at k + 1 | R3 (no wrapper peeled here) | agrees |
| `G (k+1)` at `∀⊑` into `★` | clause at k + 1, body by `Gᵇ`, relation bound n′ − 1 | R1, charged once by the body's `funStar k`, `allDeadStar k` | agrees (F2 fixed the double charge) |
| `G (k+1) (∀⊑★ p)` | `allDeadStar ≻ k` | R1 (right `∀★!`) | agrees |
| `G (k+1) p`, p not into `★` | `𝒱 ≻ k p` | guard | agrees |
| `entry`, right list empty | `G` at the same stage | R3 | agrees |
| `entry`, right list nonempty | contents at k − 1 (`later`) | R1 | agrees |
| `relBelow` (no seals) | same stage, below n′ | — | agrees |
| `relBelowS`, right seals | same stage, below n′ | R2 | consistent; crossed by `SealR` (fixed) |
| `relG`, `onlyRelS ≻`, no right wrapper | `G` at the same stage, up to n′ | R3 | agrees |
| `onlyRelS ≻` behind right wrappers | the wrappers peeled, then the core one stage down (`laterΩ`: `⊤` at 0, `relBelow` at k at k + 1) | R1 | agrees (D-1, done) |
| `allPair ≻` | body at n′ ≤ n, relation below n′ | R2 | agrees |
| `allOnly ≻` (right type not `★`) | body at n′, relation up to n′ | R3 | agrees |
| `allDead ≻`; `funStar ≻`, `allDeadStar ≻` as `★`'s payloads | body or payload at the stage given | the callers charge R1 | agrees |
| `Monotone`, `InterpProps`, `Replay` | stage-preserving | — | agrees |
| `SubstLemma` (`onlyBound ≻ n′ = n′ + 1`, positive stages) | as the relations | R3 | agrees |
| `ConvLemma`, `SealI` pair mode | reveal k to k − 1; conceal k to k (k < N) | R1 both sides; R2 both sides | agrees |
| `ConvLemma`, `SealI` left mode | reveal and conceal at k (`onlyStage ≻`) | R3 | agrees |
| `ConvRight`, `SealR` reveal | k to k − 1 (`rStage`) | R1 | agrees |
| `ConvRight`, `SealR` conceal | was k to k (k < N) | R1 for the new right seal | **disagreed**; fixed: k to k − 1 (k ≤ N) |
| `ConvClose` (`FreshR`, `GClose`, `StarG`) | identity steps counted; `G` at k + 1 closed at bound k | R1, guard | agrees |
| `ConvLambda`, `entryP⇔` | entry at k + 1 ⇔ pair relation at k | R1 ⇔ R2 across the counted reveal | agrees |
| `ConvLambda`, `entryO⇔` (`≻`) | entry with the clause's wrappers ⇔ left-only relation, same stage (`contentsO⇔`) | R3 without a wrapper, R1 with | agrees (D-1, done) |
| the oracle (`oracle-all`, `oracleR-all`) | as `ConvClose` | — | agrees |
| `IdentityCast` (`idB`, `idG`) | as `Gᵇ`, `G` | — | agrees |
| `Case6` | hypothesis at bound n + 1 (the right's counted cast steps); `relRev` k − 1 to k − 1 | R1 | agrees |
| `Case6`, `relCon` | was the left-only relation at k to the pair relation at k | R4 | changed with `SealR`: now k to k − 1 |
| `CastCases`–`CastCases4`, `CaseB*`, `CastLemma` (`lowOnly`, `bang⇒`, `bangι`, `bang∀`) | the right's `ground` step counted before the hypothesis | R1 | agrees |

No place in the current definitions is actually wrong: both
disagreements are latent until the D2 wrappers exist.

* **D-1, the left-only relation behind right wrappers (needs D2).**  Setting:
  `≻`, stage 2, left store `[β := ℕ→ℕ]`, right store `[α′ := ℕ→ℕ]`,
  descriptor `sdesc [] [tag α′ , seal α′] (desc q [] [])`, left
  `f ↓ seal β`, right `(g ↓ seal α′) ⟨α′!⟩`.  β's entry reads q at
  stage 1, which holds; a relation that read q at stage 2 fails, and
  `lamOnly`'s left reveal cannot pay for the difference.  Fix (R1):
  `onlyRelS` peels the right wrappers and, in `≻` with a nonempty run,
  reads the core one stage down (`⊤` at 0, `relBelow` at k at stage
  k + 1); `allOnlyG` keeps its bound n′ − 1.  Applied (`onlyRel`,
  `laterΩ` in `proof/LR/Relation.agda`).
* **D-2, `SealR`'s conceal (fixed).**  Forcing example (with D-1's
  relation): case 6 at the goal descriptor
  `sdesc [] [tag γ′ , seal γ′] (desc q [] [])`.  The conceal must turn
  the goal's relation at stage 2 (q read at 1, so `(f , g)` passes) into the
  hypothesis's pair relation `sdesc [] [seal α′ , tag γ′ , seal γ′]
  (desc q [] [])` at stage 2, which reads q at 2 (R2): `(f , g)` fails.
  By R1 the source needs q only at 1.
  * New `SealR` conceal: the target relation at k (0 < k ≤ N) gives the
    source relation, sealed, at `rStage d k` (k − 1 in `≻`, k in `≺`).  Both
    halves of `SealR` now have the same shape.
  * The stage is borrowed (R4): the right uses a concealed value only
    after a counted step of its own, the β step of a function proxy
    (`β-conceal-⇒`; `β-reveal-⇒` for an argument) or the instantiation
    of a `∀` proxy (`β-conceal-∀`).  `ConR` now reads its target at
    `upS (slackOf b p) d k`: one stage up in `≻` at a variable in pair
    mode, the same stage otherwise (`isVarP`; `ConR₀` away from
    variables).  The callers pay it: `rev-at` has the argument at the
    stage before the right's step; `con-at` and `pairConR` relate the
    inner term at that stage and read its values one stage up
    (`ℰ-shift≻`, `conBind`).  Mode none (`ConvClose`) has no slack
    (`conR-none`).
  * `ℰ-shift≻` (`proof/LR/Expression.agda`): `ℰ ≻ (s+1)` gives `ℰᵍ ≻ s`
    with the values read one stage up; a value reached with no stage
    left took more than s right steps, so it runs out.
  * Producers: `SealNewR.sealNewR` reads the target one stage down and
    seals strictly below the bound (`conS`); case 6's `SealR-tgt` reads
    the goal's relation at k into the clause relation at k − 1 (`relCon`,
    through `𝒱≻★-G` and `𝒱-down`) and then uses `conS`.
* **Dischargeability (checked on paper).**  No counterexample; the stop
  rule did not fire.
  * The fundamental lemma never calls the right-only lemma in pair mode
    directly: `Λ` uses the main lemma (`lamPair`, `lamOnly`), and the
    cast lemma uses `revR` (case 6, and case 7 as planned).  The new
    `ConR` slack stays inside `ConvRight`.
  * The producers of `SealR` are the callers of `RConvI-newR`: `PairR`
    (`SealNewR`, proved), case 6 (proved), and case 7 as planned.  In
    case 7, after the right's counted `？α′` (`tag-untag`), the source
    is the hypothesis's relation `sdesc Xs (seal α′ ∷ Ys) c` and the target
    the goal's pair relation `sdesc Xs Ys c`; the new conceal there is the
    goal's relation at k to the hypothesis's at k − 1, by downward closure.
  * With D-1 applied, case 6's `relCon` (goal relation at k, core at
    k − 1, to the clause relation at k − 1, core at k − 1) holds as is.  The
    old shape (to the clause relation at k, core at k) fails on `(f , g)` at
    k = 2.
* **What remained** (all done; "The D2 wrappers" below):
  * the D2 wrappers (`data Wrap Δ = rseal Y | rtag Y` in the right lists
    of `SDesc` and `Entry`; `repR` after a tag is `★`; `peelSR` and
    `peelR` peel a tag by `IsInjVarᴿ`), touching `proof.LR.Desc`,
    `proof.LR.Relation`, `WorldProps`, `Monotone`, `InterpProps`, `SubstLemma`,
    the conversion lemmas and the oracle;
  * D-1 in `onlyRelS`, then `lamOnly` keeping the clause's right
    wrappers in β's entry (`seals β Xs Ys c`, R1 on both sides);
  * case 6 keeping the goal's right wrappers in the hypothesis's
    descriptor (`sdesc Xs (seal α′ ∷ Ys) c` instead of dropping Ys).

**The D2 wrappers** (done; `proof/LR/Desc.agda`, `proof/LR/Relation.agda`; `make
check` passes).

* **Definitions, exactly.**

      data Wrap (Δ : TyCtx) : Set where
        rseal rtag : TyVar Δ → Wrap Δ
      -- right lists of `Entry` (`seals`) and `SDesc` (`sealsR`): List (Wrap ΔR)
      repR [] c = rightTy c
      repR (rseal Y ∷ Ys) c = ＇ Y
      repR (rtag Y ∷ Ys) c = ★
      RightStar [] c = CoreStar c
      RightStar (rseal Y ∷ Ys) c = ⊥
      RightStar (rtag Y ∷ Ys) c = ⊤
      OnlyS c = WFS c × RightStar (sealsR c) (core c)
      peelW ι (rseal Y) R P (V ↓ s) = IsSealᴿ ι Y R s × P V
      peelW ι (rtag Y) R P (V ⟨ c ⟩) = IsInjVarᴿ ι Y c × P V
      peelW ι W R P V = ⊥                                 -- otherwise
      peelSR ι (W ∷ Ys) c P V V′ = peelW ι W (repR Ys c) (peelSR ι Ys c P V) V′
      peelR d n w g (W ∷ Ys) c V V′ =
        peelW (ιʷ w) W (repR Ys c) (peelR d n w g Ys c V) V′
      modeOf ≻ (W ∷ Ys) = later
      laterΩ R zero … = ⊤ ;  laterΩ R (suc k) … = R k …
      onlyRel ≺ le Ys c = relBelow ≺ le c
      onlyRel ≻ le [] c = relG le c
      onlyRel ≻ le (W ∷ Ys) c = laterΩ (relBelow ≻ le c)
      onlyRelS d le (sdesc Xs Ys c) m w τL τR =
        peelSL Xs′ c′ (peelSR (ιʷ w) Ys′ c′ (onlyRel d le Ys c m w τL τR))

  `RSealed` asks for an outer `rseal`.  World tags are unchanged.
* **Ported.**  `WorldProps` (`renameWrap`, `RightStar-rename`),
  `Monotone` (`peelW-map`, `peelW-ren`, `peelSL-W→`/`←`, the `laterΩ`
  relation lemmas), `InterpProps`, `SubstLemma` (the `•⊑` relation has no
  wrapper), `ConvLemma` (the left-only relation lemmas take the wrappers),
  `ConvMain`, `ConvRight`, `ConvClose`, `ConvLambda`, `CastLemma`
  (`onlyRel-lower`), `IdentityCast`, `Case6`.
* **New lemmas in the oracle** (`ConvClose`): a right tag passes a left
  conversion (`wrapTR`, by the cast frame); at a right tag the right's
  conversion at `★` is an identity step (`idR★-rev`/`con`); the left-only
  relation behind wrappers in `≻` is closed under left conversions
  (`LaterClose`: at stage j + 2 the lemma at bound j + 1 read one stage
  up, the right being a value; at stage 1 an identity step or a proxy
  value, every clause being trivial at stage 0).  These are lemmas
  about the relation, not clauses, so the fundamental lemma owes nothing
  for them.
* **D-1 and `lamOnly`** (`ConvLambda`).  β's entry is
  `seals β Xs Ys c`, keeping the clause's wrappers; `entryO⇔` relates it
  to the clause relation for every Ys (`contentsO⇔`: in `≻` both read the
  core one stage down behind a wrapper, by `G` at the same stage
  without one; in `≺` the entry one stage up).
* **Case 6** (`Case6.agda`).  The hypothesis's descriptor is
  `sdesc Xs (rseal α′ ∷ Ys) c` (`cP`), the goal's wrappers kept.
  `relRev`/`relCon` read the clause relation at `c` itself: equal in `≺`;
  in `≻` with no wrapper as before; behind a tag, `relCon` is the
  identity (both read the core at k − 1) and `relRev` is downward
  closure.  An outer right seal is excluded by `OnlyS`.
* **Dischargeability (checked on paper).**  No counterexample.
  * `allOnly`/`allOnlyG` now quantify over descriptors with an outer
    tag.  Their producer in the fundamental lemma is `lamOnly`, which is
    proved for every such descriptor (above).  The consumer `•⊑`
    instantiates at `desc q env envR`, no wrapper, unchanged.
  * Case 6 is proved at every goal descriptor.
  * Forcing example (case 7, `[ℕ]·3`): `relH-ex` in
    `proof/LR/Case7Probe.agda`, deleted; in git history checks that the clause
    relation at `sdesc [] [rtag α′ , rseal α′] (ι⊑ι)` relates `$3` to
    `($3 ↓ seal α′ ℕ) ⟨α′!⟩`; `clauseIsTag` checks that this clause
    relation is, at positive stages in both directions, the planned source
    relation: the tag wrapper around the target's relation
    `relBelowS (sdesc Xs (rseal α′ ∷ Ys) c)`, one stage down in `≻`.

**Case 7: status** (done; a `∀` source is impossible, see "Case 7:
done" and "Positions" below).

**The cast lemma over two correspondences** (done for the statement
and every proved case; `proof/LR/CastLemma.agda`).

* **Forcing example.**  Left `∀ᶜ (id X ↦ id X)`, right
  `gen ((Y!) ↦ (？Y))`, values `Λ ƛ x` against `ƛ y`, run at `[ℕ]·3`.
  The right's argument is `($3 ↓ seal α′ ℕ) ⟨α′!⟩`.  The body casts
  `id X ↦ id X` and `(Y!) ↦ (？Y)` need X left-only at the source
  (`X→X ⊑ ★→★`) and paired at the target (`X→X ⊑ Y→Y`); with one
  correspondence the body's hypothesis is vacuous (`no-body-source`).
* **Encodings considered.**
  * (E1) Same-length contexts: the source and the target correspondence
    are both `Corr Δ Δ′`, so the right cast, p's right type and r's
    right type share one context and no `renameᵗ` appears.
  * (E2) Inversion views for `renameᵗ ρ T ≡ A ⇒ B`, `≡ ∀ …`, `≡ ★`,
    `≡ ＇ Y`, `≡ ι`, one adapter per case.
  * (E3) Every case restated over a renamed right type.
* **Chosen: E1, with no relation between the two correspondences.**
  Reason: under E1 the proved cases do not inspect how the two
  correspondences differ; they only pass p's parts to one side and r's
  parts to the other.  The difference is confined to the base cases
  (`VarI`).  So the statement quantifies over any `Φs Φt : Corr Δ Δ′`
  and needs no `≼` relation: a function's domain swaps them
  (`flipHyp`), which is the polarity flip.  On the example: the
  domain cast `α′!` reads X paired in its source (the target's Φt) and
  left-only in its target (Φs), the codomain `？α′` the other way.
  E2 and E3 touch every case's matching (case 6 alone matches through
  `[★/0]ᶜ` and `extsᵗ`); E1 changed about 150 lines in the case files.
* **Definitions, exactly** (`proof/LR/CastLemma.agda`).

      _⟪_⟫ : Interp Δ Δ′ ΘL ΘR → (TyVar Δ → Relation ΘL ΘR) → Interp Δ Δ′ ΘL ΘR
      δ ⟪ ls ⟫ = interp (δl δ) (δr δ) ls

      CastRel d k (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w δs δt fl fr =
        ∀ {Vl Vr} → Value Vl → Value Vr
        → 𝒱 d k p w δs Vl Vr → ℰ d k r w δt (fl Vl) (fr Vr)

      record VarI Φs Φt d w δs δt sL sR   -- fields, each a CastRel
        selfP   : Φs ∋ Z ↔ Y′ → Φt ∋ Z ↔ Y′ → … (self sL Z) (self sR Y′)
        selfO   : Φs ∋ Z only → Φt ∋ Z only → … (self sL Z) (id ★)
        toP     : Φs ∋ Z ↔ Y′ → … to ★⊑★ (toW sL Z) (toW sR Y′)
        toO     : Φs ∋ Z only → … to ★⊑★ (toW sL Z) (id ★)
        fromP   : Φt ∋ Z ↔ Y′ → … from ★⊑★ (fromW sL Z) (fromW sR Y′)
        fromO   : Φt ∋ Z only → … from ★⊑★ (fromW sL Z) (id ★)
        genTo   : Φs ∋ Z ↔ Y′ → Φt ∋ Z only → … (self sL Z) (toW sR Y′)
        genFrom : Φs ∋ Z only → Φt ∋ Z ↔ Y′ → … (self sL Z) (fromW sR Y′)

      record CastHyp Φs Φt d w δ ν ν′   -- target δ, source δ ⟪ ls ⟫
        sL, σR, sR                     -- as before (δl, δr are shared)
        ls     : TyVar Δ → Relation (ΔL w) (ΔR w)
        good   : GoodI δ ;  goodS : GoodI (δ ⟪ ls ⟫)
        freshP, freshO, freshR    -- δ's relations, at Φt
        freshPS, freshOS, freshRS -- ls, at Φs
        starFree, starFreeR       -- as before
        var  : ∀ e″ → VarI Φs Φt d w″ ((δ ⟪ ls ⟫) ↑ᴵ e″) (δ ↑ᴵ e″) …
        varF : ∀ e″ → VarI Φt Φs d w″ (δ ↑ᴵ e″) ((δ ⟪ ls ⟫) ↑ᴵ e″)
                 (flipped environments)

      srcI h = δ ⟪ ls h ⟫

      CastCase c c′ = ∀ d n {Φs Φt} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ A′) w
        {δ} (h : CastHyp Φs Φt d w δ ν ν′) → PreB … C′ → PreB … A′
        → 𝒱ᵀ d n p w (srcI h) Vl Vr
        → ℰ d n r w δ (Vl ⟨ subst∼ (sL h) c ⟩) (Vr ⟨ subst∼ (sR h) c′ ⟩)

  The source shares the target's δl and δr definitionally, so the left
  cast `subst∼ (sL h) c` and the right's `PreB` are read the same way on
  both sides, and `flipHyp h : CastHyp Φt Φs d w (srcI h) …` with
  `ls = rel δ`: its source `(δ ⟪ ls ⟫) ⟪ rel δ ⟫` is δ by η.
* **The new base cases** are `genTo` (case 7's domain, `α′!`) and
  `genFrom` (its codomain, `？α′`); `rowId` uses them where it used to
  refute `X ⊑ Y` against `X ⊑ ★` by `↔-only-⊥`.
* **Ported** (all pass): `CastLemma` (`VarI-ext` now extends both sides
  with a left-only variable, `VarI-≅` at two equivalences,
  `CastRel-map`, `CastRel-resp`; the `Case6` module, whose `Ob` gains
  `srcEq`), `CastCases` (`rowId`, `caseVarP`/`caseVarO` through
  `varAt`), `CastCases2` (`case↦↦`: the domain's hypothesis at
  `flipHyp`, so from the target to the source), `CastCases3`,
  `CastCases4` (a `★⊑★` result moved from Φs to Φt by `★-at`),
  `Case6` (the replay's inner part is the source's: `Side`, `FreshAt`),
  `CastInduction`, `IdentityCast` (`selfO` at δ δ).
* **The fundamental lemma** uses `Φs = Φt = Φ` and `ls = rel δ`.
  Then `srcI h` is δ by η, `goodS`, `fresh*S` are the target's fields,
  and the new fields are trivial: `genTo`/`genFrom` ask for
  `Φ ∋ Z ↔ Y′` and `Φ ∋ Z only` at once (`↔-only-⊥`), and
  `selfP`/`selfO` get two memberships of one Φ, equal by `↔-unique`,
  `only-unique`.  No counterexample; the stop rule did not fire.

**`gonly`: the source correspondence of case 7's body** (done;
`proof/LR/Precision.agda`).

* **Forcing example.**  The body casts `id X ↦ id X` (left, Δ = 1) and
  `(Y!) ↦ (？Y)` (right, Δ′ = 1) need a source `Corr 1 1` with X
  left-only.  No old correspondence has one: every right variable was
  paired.  New constructor

      gonly : Corr Δ Δ′ → Corr (suc Δ) (suc Δ′)
      -- X left-only (only-gonly-here, only-gonly), Y paired with nothing
      -- (↔-gonly shifts both; _∋_orphan names Y)

  On the example: `bodyP : gonly [] ⊢ X→X ⊑ ★→★`, against
  `bodyR : pair [] ⊢ X→X ⊑ Y→Y` (`proof/LR/Case7Probe.agda`, deleted; in git history).  No
  precision rule binds a `gonly` variable; only the cast lemma's case 7
  creates one.
* **What it touched.**
  * Totality: `↔-unique`, `only-unique`, `↔-functional`, `↔-injective`,
    `↔-only-⊥`, `↔-dead-⊥`, `only-dead-⊥` (`dead-gonly`), `↔-fun`,
    `↔-inj`, `embed-pair`, `impEnv-only`, `only-from-env`.
  * Elaboration's converse `back` is false at an orphan: in `gonly []`
    the Imprecision derivation `＇0 ⊑ ＇0` embeds the orphan onto the
    left-only X, and `X ⊑ Y` would need a pair.  So `back` takes
    `EnvOf μ Φ` (the pointwise equation and "no orphan"), and
    `proof/LR/Elaboration.agda`, `proof/LR/Meta.agda` pass it (elaboration's
    correspondences never have `gonly`; at `[]` both fields are `λ ()`).
  * Descriptors: `WFDesc` now also says that an orphan's right type is
    `★`.  Forcing example: a descriptor at `gonly []` with `envR = [ℕ]`
    would have a right store type that a right conversion at a fresh
    variable does not pass over (`tyR-ok` needs `replaceRC rc (σ Y′)
    ≡ σ Y′` at every Y′; `σ-var` in `proof/LR/ConvClose.agda` gave it
    through `partner`, which is false at an orphan).  `partner` returns
    the orphan, and `σ-var` reads it as `★`.
* **Dischargeability (paper check).**  The fundamental lemma's
  correspondences come from the program (no `gonly`), so the orphan
  conjunct of `WFDesc` is vacuous for every descriptor it creates (the
  `•⊑` instantiation `desc q env envR`).  The clauses quantify over more
  descriptors (those with orphans, read as `★`); their producer
  `lamOnly`/`lamPair` is proved for every descriptor, and the oracle
  (`ConvClose`) passed with the new `σ-var`.  `CastHyp` at the
  fundamental lemma is unchanged by `gonly`.  No counterexample.

**Case 7: done for `∀⊑` to `∀⊑∀`** (`proof/LR/Case7.agda`, `case7`;
used by `CastInduction`).  The field `∀gen` of `Rows` is split by the
shapes of the derivations; `∀⊑` to `∀⊑` is done too (`case7o`), and
a `∀⊑∀` source is impossible (below, "Positions").

* **Example** (the probe's): left `∀ᶜ (id X ↦ id X)`, right
  `gen ((Y!) ↦ (？Y))`, values `Λ ƛ x` against `ƛ y`, at `[ℕ]·3`.  The
  right's argument is `($3 ↓ seal α′ ℕ) ⟨α′!⟩`; the body's hypothesis
  is at source `gonly [] ⊢ X→X ⊑ ★→★` and target `pair [] ⊢ X→X ⊑ Y→Y`.
* **The proof, as planned** (one clause of the target's pair value, at a
  descriptor c, stage n′ ≤ n, type arguments T and T₀):
  1. Left `β-∀` (counted in `≺`), right `β-gen` (`bind T₀`, counted in
     `≻`; `twoSteps`).  The right's reduct is
     `⇑ᵗᵐ Vr′ ⟨ cb ⟩ ↑ 〖 0 , ⇑ᵗ T₀ ↑ B 〗`, where cb is the `gen` body
     cast read by `gen-SubstEnv∼ (sR h)` and renamed into the clause's
     world.
  2. A bind around the right's reveal frame: `revR`, mode `r-pair` at
     α′, its hypotheses `RConvI-newR` at T₀ with `SealNewR.sealNewR`
     (as `PairR.pairRevR` does).  The source relation for X is
     `Ls = relBelowS (sdesc Xs (rseal α′ ∷ Ys) c)`, bounded by n′ (the
     same bound as the hypothesis's clause; both `UpBR` hold by `≤-refl`).
  3. Inside: a bind with the casts (`ℰ-bind₂ᵀ`), the inner pair from the
     hypothesis's left-only clause at
     `cH = sdesc Xs (rtag α′ ∷ rseal α′ ∷ Ys) c` (moved to the clause's
     world by `OnlyCl-mono`, then brought down by `ℰ-down`).
  4. The induction hypothesis at the bodies, source `gonly Φs`: p₁ moved
     there by the substitution lemma at `gonlyˢ` (right variables shifted
     past the orphan), positive stages only (stage 0 is `ℰ-zero`).
  5. `CastHyp` for it (`IH.hyp₂`): the left as in case 6 (`CastL`), the
     right environment the `gen` body's, `renSE (ρS e″)` of
     `gen-SubstEnv∼ (renSE ρs sR)` (`castR₂` by `rns`, `rq-gen`,
     `ren-sl`); X's closure from `oracle-all` (both sides) and
     `storeFreshR` (target, a store variable on the right); `VarI` by
     `VarI-extG` / `VarI-extGF` (old variables as `VarI-ext`).
  6. The base cases at X (`GenRels`, through `clauseIsTag`):
     `genFromBase` (`？α′`: the right's `tag-untag`, the left's identity
     cast by `relBelowS-closed`), `genToBase` (`α′!`: a value; the tag
     added, `relBelowS-down` in `≻`).
* **A statement change was needed: the right's environment in `VarI`.**
  * Forcing example: Δ = Δ′ = 1 with an outer paired variable Z, left
    `∀ᶜ (id X ↦ id Z)`, right `gen ((Y!) ↦ id Z)`, from
    `∀X.X→Z ⊑ ★→Z` to `∀X.X→Z ⊑ ∀Y.Y→Z`.  The codomain's hypothesis is
    `VarI.selfP` at Z.  After `β-gen` the right's body cast lives in
    `genᵐ νR`, which gives α′ the mode `★∼X`; `CastHyp.var` gave `VarI`
    only at `renSE (ρS e″) sR`, whose environment gives α′ the mode
    `X∼X` (`renameEnv∼` at a skipped variable).  Casts carry their
    environment, so `V ⟨ id {μ = …α′:★∼X…} (＇Z) ⟩` and
    `V ⟨ id {μ = …α′:X∼X…} (＇Z) ⟩` are different terms, and the second
    `VarI` does not give the first.
  * Change: `CastHyp.var`/`varF` quantify over every right environment
    νR′ that keeps the store's modes (`eν`), with the right casts
    `renAfter {ν′ = νR′} (toRenameᵗ (ρS e″)) eν sR`.  `varR` is the old
    form.  `flipHyp` uses `agree-FLg`/`agree-FFg` (`CastSubst`),
    `CastHyp-↑` and case 6's `Var` use `agree-ren`.
  * Dischargeability (paper): the fundamental lemma's world casts are
    identity casts and `α!`, `?α` at store variables; their `VarI` is by
    `β-id`, `tag-untag` and the relations, none of which reads the
    environment index.  So the same proof gives every νR′.  The cast
    lemma's own producers (`flipHyp`, `CastHyp-↑`, case 6, case 7) are
    mechanized.  No counterexample.
* **Done: `∀⊑` to `∀⊑`** (`case7o`; the field `∀genOnly` is gone).
  Reachable; example: left `∀ᶜ (∀ᶜ (id Z ↦ id X)) : ∀X.∀Z.Z→X ∼
  ∀X.∀Z.Z→X`, right `gen ((Y!) ↦ id ★) : ★→★ ∼ ∀Y.Y→★`; source
  `∀X.∀Z.Z→X ⊑ ★→★` (X, Z left-only), target `∀X.∀Z.Z→X ⊑ ∀Y.Y→★` (X
  left-only, Z paired with Y).  Case 7's plan does not cover it: only
  the left instantiates.  Proof (`MainO`): the target's left-only
  clause at a descriptor c; the left's `β-∀` (`oneStepL`); the
  hypothesis's left-only clause at c (both X left-only with the same
  relation, so `VarI-ext` and `selfO-only` as in case 6); a bind with the
  induction hypothesis at the left's body against the whole `gen c′`,
  whose right is a value (no step, no replay).  Its measure:
  `castSize c + castSize (gen c′) < castSize (∀ᶜ c) + castSize (gen c′)`.
* **Impossible: a source `∀⊑∀`** (the field `∀genAll` is gone;
  mechanized in "Positions" below).  X is paired with the source's binder Z, which the right's
  cast keeps at mode `X∼X` (its `∀ᶜ`); X has mode `X∼X` on the left.  A
  cast keeps an `X∼X` variable at its positions (it can be neither
  injected nor projected, so no `★` covers it).  The source puts X at
  exactly Z's positions.
  * Target `∀⊑∀` (X paired with the `gen`'s Y): the target puts X at
    Y's positions, and Y occurs (`zero ∈ᵗ D`), so some position of D
    holds both Z and Y.
  * Target `∀⊑` (X left-only): the target puts `★` at or above X's
    positions, where D holds Z.  So X does not occur in the target, but
    `∀⊑` needs it to (`zero ∈ᵗ B`).
  * Example of the first: left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`,
    right `gen (∀ᶜ ((id Z) ↦ (？Y)))` from `∀Z.Z→★` to `∀Y.∀Z.Z→Y`;
    the target would need `X→★ ⊑ ∀Z.Z→Y`, which no rule derives.
  * Mechanized by the occurrence lemma on positions (`keep→`,
    `keep←`; below, "Positions").

**Positions and the impossible rows** (`proof/LR/Positions.agda`,
done).

* **Paths.**  A path is a list of function sides (`dom`, `cod`); `∀`
  nodes are transparent, so one path names the same position in `∀X.A`
  and in `A`, across `inst`, `gen`, `∀⊑` and `∀⊑∀`.  `X at π ∈ A`: the
  variable X sits at π; `★Along π A`: a `★` of A sits at π or above.
* **The occurrence lemma** (`keep→`, `keep←`):

      keep→ : μ ⊢ A ∼ B → μ ‼ X ≡ X∼X → X at π ∈ A → X at π ∈ B
      keep← : μ ⊢ A ∼ B → μ ‼ X ≡ X∼X → X at π ∈ B → X at π ∈ A

  A cast keeps each `X∼X` variable at the same positions (it is never
  injected or projected, `noTo★`, `noFrom★`).  No eagerness needed.
* **Companions.**  A variable the source lacks reaches the target only
  below a source `★` (`fresh→`; `fresh←` the other way), for every
  mode.  Precision: a paired variable sits at its partner's positions
  (`pair→`, `pair←`), a left-only one below a right `★` (`only⊑`), a
  left `★` is a right `★` (`★⊑`).  An eager non-`inst` cast from `∀S`
  keeps the binder's positions, unless S is the variable (`allKeep`:
  a `∀ᶜ`, or `gen`s over one, or `bot-elim`).
* **The rows closed**, each on its example:
  * `genAllPair`: left `∀ᶜ (id X ↦ id ★)`, right
    `gen (∀ᶜ (id Z ↦ ？Y))`, from `∀X.X→★ ⊑ ∀Z.Z→★`.  Y sits at `cod`
    of the target, so (pair) X does, so (keep) X at `cod` of the left
    source, so (pair) Z at `cod` of the right source; but Y is not in
    the right's source, so (fresh) that source has `★` at `cod`.
  * `genAllOnly` (target `∀⊑`): X occurs in the target's body, so it
    sits below a right `★`, where the right keeps Z (`allKeep`).
  * `instAllAll` (`∀ᶜ` against `inst`, `∀⊑∀` to `∀⊑∀`): the right's
    binder sits where X does and is not in `⇑(∀B₁)`, so the right's
    target has `★` there, where the target pairs X with a variable.
  * `crossPO`, `crossOP` (`∀ᶜ` against `∀ᶜ`, across `∀⊑∀` and `∀⊑`):
    both casts keep their binders; the left-only one is below a `★` in
    the other side's type, where the paired one sits.
  * `instPair` (`inst` against `∀ᶜ` or `gen`, source `∀⊑∀`): the
    left's `inst` puts `★` where X sat (`fresh←`), the right keeps X's
    partner there.  (`instAllStar`, the same against `(∀ᶜ c″)!`, was
    deleted: that row is now proved for every right cast.)
* **Statement changes** (no LR change): `Rows` loses `∀genAll`,
  `∀inst∀`; `rowInst` takes the derivations and `OpenInst` (a right
  `∀ᶜ` or `gen` at a source `∀⊑∀` is excluded).

**Left `∀ᶜ` against right `inst`, X left-only** (`∀instOnlyO`,
`proof/LR/CaseBAllInst.agda`, done for the target `∀⊑`).

* Example: left `∀ᶜ (∀ᶜ (id Z ↦ id X))` on `∀X.∀Z.Z→X`, right
  `inst (？Y ↦ id ★)` on `∀Y.Y→★`.  Source `∀⊑ (∀⊑∀ (⇒⊑⇒ X⊑Y X⊑★))`
  (`∀X.∀Z.Z→X ⊑ ∀Y.Y→★`), target `∀⊑ (∀⊑ (⇒⊑⇒ Z⊑★ X⊑★))`
  (`∀X.∀Z.Z→X ⊑ ★→★`).
* Route (case 6's skeleton): the left `Vl ⟨∀ᶜ cl₁⟩` is a value; the
  right `Vr ⟨inst …⟩` runs to a value U (`inst-cast-value`; its first
  step allocates).  At a clause of the target's left-only clause, at a
  future w′ of the run's arrival, the left takes `β-∀` and the right's
  run is replayed at the replay world over w's store, where the right
  is its cast-time term `Vr ⟨inst …⟩` again.  There case 7's `MainO`
  core applies unchanged (`MainO.Clause.coreO`): the hypothesis's
  left-only clause at the same descriptor, then the induction
  hypothesis at `c₁` against the whole `inst c₁′`.  `MainO` needed one
  change: its argument that the right's cast gives a value moved from
  the module to `goal`, the only place that uses it.
* The relation bound at the replay (`bnd`, `stepReplayB`).  In `≻` the
  replay's stage is s = K + n′ (K the run's counted steps, n′ the
  clause's stage), and `ℰ-runR` gives K + m ≤ n for the clause's m ≥ n′.
  Case 6 bounds the new relation by s + 1, paid by its allocation, counted
  before the replay (`AllocB`).  Here the allocation is inside the
  replayed run, so s + 1 may exceed n by one (n′ = m = n − K), and
  `MainO` reads the hypothesis's clause up to the bound.  So in `≻` the
  bound is s itself (`MainO`'s clause at stage s, bound s), lowered to
  n′ by the substitution lemma (`lowB`, as `lowOnly`); in `≺` it is
  s + 1 = n′, as in case 6.  Nothing new for the fundamental lemma.
* The target `∀⊑∀` (X paired in the target) is `∀instOnly`, proved by
  closing the right's `inst` first (notes/outer-replay.md).
* **`∀instOnly` into `∀⊑∀` is reachable** (checked on paper: the casts
  are eager, the derivations exist).
  * Left `∀ᶜ (inst (id X ↦ W!)) : ∀X.∀W.X→W ∼ ∀X.X→★` (inside the
    `inst`, W has mode `X∼★`).  Right
    `inst (gen ((Z!) ↦ (Y!))) : ∀Y.★→Y ∼ ∀Z.Z→★` (in the `gen` body Z
    has mode `★∼X`, so `Z!` is allowed in the flipped domain; Y has
    mode `X∼★`).  `inst (gen …)` is eager (only `gen (inst …)` is
    not).
  * Source `∀X.∀W.X→W ⊑ ∀Y.★→Y`: `∀⊑` with X left-only, then
    `∀⊑∀ (⇒⊑⇒ (X⊑★) (W⊑Y))`.  Target `∀X.X→★ ⊑ ∀Z.Z→★`:
    `∀⊑∀ (⇒⊑⇒ (X⊑Z) ★⊑★)`.  The `gen` puts Z at the position where the
    source had `★`, under which X sat.
  * What it needs: the right runs its `inst` first (case 6's replay;
    α′ := `★` for Y), giving a `gen` proxy; at a clause of the
    target's pair value the left takes `β-∀` and the right `β-gen`
    (case 7's `Main`, at the replay world), then the hypothesis at c₁
    (the left's `inst`) against the body of c₁′ read at `★` (the
    `gen`'s body), X left-only in the source and paired with the
    `gen`'s variable in the target (`gonly`).  So it is case 6's skeleton around case 7's
    core.  Not mechanized: the replay cannot carry the clause's right
    type argument (below, "`∀instOnly` and `genInstPair` into `∀⊑∀`:
    blocked by the replay").

**Left `∀ᶜ` against right `∀ᶜ`** (`proof/LR/CaseAll.agda`).

* **`∀⊑` to `∀⊑`** (`caseAllOnly`, done): case 7's `MainO`, now generic
  in the right value cast (a `gen` or a `∀ᶜ`); the induction hypothesis
  at c against the whole right `∀ᶜ`.
* **`∀⊑∀` to `∀⊑∀`** (`caseAllPair`, done from `SelfPair`).  At a clause
  (descriptor cd, store type T₀): both sides take `β-∀` (`twoPure`), the
  hypothesis's pair clause at the same cd and le (`clauseH`, the same
  relation L on both sides), the right's type application typed by `⊢•`
  (`typedH`), then `ℰ-bind₂ᵀ` with the induction hypothesis at the
  bodies under `extPairI T TR L`.  `CastHyp` (`IH.hyp₂`): both sides'
  environments by `CastL.envL` (the right's at T₀); `FreshP`, `FreshR`
  at the new variable from `oracle-all`, `oracleR-all`; `VarI` by
  `VarI-extP` (old variables as `VarI-ext`, new one by `selfPair`).
* **Done: the base case at the new variable** (was the field
  `SelfPair`; now `selfPairW`, `proof/LR/IdentityCastR.agda`, at a
  well-formed descriptor, and the left alone `selfP-pair`).  The text
  below is the original statement; as stated, without `WFS cd`, it is
  false (a paired entry with no right seal, in `≻` at k = 1).  At the
  new paired variable
  both sides are cast by `refl∼` of the clause's types,

      CastRel d k (X⊑Y here) (X⊑Y here) w″ δS δT
        (λ V → V ⟨ refl∼ T ⟩) (λ V → V ⟨ refl∼ T₀ ⟩)

  with the relation `relBelowS d le cd` at the variable on both sides.
  Example: both casts `∀ᶜ (id X ↦ id X)` at `∀X.X→X ⊑ ∀Y.Y→Y`, the
  clause at `ℕ → ℕ`: the right's body is `(id ℕ ↦ id ℕ) ↦ (id ℕ ↦ id
  ℕ)`, so the right's argument is wrapped in the proxy
  `⟨ id ℕ ↦ id ℕ ⟩`.  The left half is the identity-cast lemma
  (`relBelowS-closed`); the right half needs the same lemma for right
  casts (a right proxy over a value related by the clause's relation), which
  is not mechanized.  It holds on paper: in `≺` the right's steps are
  free, in `≻` they are counted and the relation is downward closed
  (unlike dropping a proxy, `proof/LR/DropId.agda`); at the clause's
  variables the right types are store variables or `★` (`WFDesc`), so
  only the core descriptor's type is inert.  Not a fundamental-lemma
  obligation: it is a lemma about the relation alone.

**Two-sided rows: `↦`, `？`, `inst` against `!`** (`proof/LR/CaseBFun.agda`,
`CaseBProj.agda`, `CaseBInst.agda`).

* **The DropId lesson, applied.**  Whenever the right cast is the
  identity at its ground (`(id ★ ↦ id ★)!`, `？(id ★ ↦ id ★)`,
  `？(id ι)`, `(∀ᶜ (id ★))!`), the right takes no step at the cast, so
  the row goes through the left cast alone (`CastCaseL`), never through
  the hypothesis against `idᵍ G`, which would relate the left to an
  identity proxy the right does not run.  Example (checked on paper,
  both directions): left `(？ℕ ↦ ℕ!)` from `ℕ→ℕ`, right
  `(id ★ ↦ id ★)!` from `★→★`, values `λx.x` and `λy.y`, at
  `ℕ→ℕ ⊑ ★→★` to `★→★ ⊑ ★`.  Both sides are values; in `≻` at stage
  k + 1 the goal is `funRel ≻ k` between the left proxy and `λy.y`,
  which the left cast alone gives at k + 1 (then downward closure);
  with arguments `5!`, `5!` both return `5!`.
* **Reachable right heads, by precision and ground agreement.**
  * Left `↦`: a right `!` has ground `★⇒★` and cast `c₁′ ↦ c₂′`; a
    right `？` likewise (a ground variable or `ι` has no cast into or
    out of a function type, `∀★` none from `inst`/`gen` without the
    variable).  `∀ᶜ`, `inst`, `gen`, `bot-intro` have no precision.
  * Left `？` against `？`: the grounds are related (`projAgree`:
    `shape-cast` on both casts, `shape-prec` on the target), so both
    are the same closed ground or paired variables.
  * Left `!` or `？` against anything but `!`, `？`, `id ★`: no
    precision, since `★` is below `★` only.
  * Left `inst` against `c′ !`: the target's shape is the ground's
    (`instShape`).  At `ι` the target is `ι ⊑ ★` (`shape-sb`); at
    `★⇒★` it is `⇒⊑★` or `∀⊑` into `★`; at `∀★` it is
    `bot⊑★`, `∀⊑` into `★`, or `∀⊑★`; a ground variable is impossible.
* **Stages.**  `projR⇒`: in `≻` the right's `tag-untag` is paid by the
  guard of `⇒⊑★` (`funStar ≻ k` at stage k + 1); in `≺` it is free.
  The right's `ground` and `expand` steps are counted in `≻` before the
  hypothesis.  At the ground `∀★` the injection is (I2) below
  (`pairToDead`), at the same stage.
* **No new hypothesis.**  The rows use only the induction hypothesis,
  the left cast alone, and `CastHyp`'s existing fields (`starFreeR` for
  the right collapses); nothing new for the fundamental lemma to
  establish.
* **`rowInst!`, `rowAll!` and the `？` head of `row∀`: done**
  (`proof/LR/CaseBInj.agda`, `proof/LR/CaseBRows.agda`).  A left `∀ᶜ`
  or `inst` against a right `c′ !` reduces, after the right's `ground`
  step, to the hypothesis at the whole left against c′, whose target
  is the original one lifted to the ground (`Lift`):

      ⇒⊑★ q₁ q₂  ↦  ⇒⊑⇒ q₁ q₂          (ground ★→★)
      ∀⊑★ q      ↦  ∀⊑∀ (dp q)          (ground ∀★; X dead read paired;
                                         ∀⊑★ ★⊑★ ↦ ∀⊑∀ ★⊑★)
      bot⊑★      ↦  bot-elim
      ∀⊑ a z q   ↦  ∀⊑ a z q′           (q′ the lift of q)

  The lift exists exactly when the target's shape is the ground's
  (`lift⇒`, `lift∀`), which `allShape`/`instShape` give.  Example:
  left `Λ ƛ x` at `∀X.X→X`, right `ƛ y`; target `∀⊑ (⇒⊑★ X⊑★ X⊑★)`
  (`∀X.X→X ⊑ ★`), lifted `∀⊑ (⇒⊑⇒ X⊑★ X⊑★)` (`∀X.X→X ⊑ ★→★`).
  * (I1), (I2), as proved (`injTop`): if
    `𝒱 d k r′ w δ Vl Vr` then `𝒱 d k r w δ Vl (Vr ⟨ c ⟩)`, for an
    inert injection c at the ground, at the **same stage** k.
    * The example in `≻`: at k = 2 the hypothesis is `allOnly ≻ 2`,
      body `funRel n′` with the relation bounded by n′ (n′ ≤ 2); the goal
      is `allOnlyG ≻ 2`, body `Gᵇ n′ = funStar (n′ − 1)` with the relation
      bounded by n′ − 1.  At n′ = 2: `funRel 2` with bound 2 goes down
      to `funRel 1`, whose relations are read at stages ≤ 1 only, so the
      bound 2 lowers to 1 (`agreeV`, the substitution lemma at the
      identity, `Agree`).  The right `ƛ y ⟨(★→★)!⟩` is a value, wrapped
      in place (`ℰᵍ-frameR`).  At k = 1 the goal's body is
      `funStar 0`, trivial beyond the tag.
    * Stage k to k + 1, as first planned, is **false** in `≻`: at
      n′ = 1 the goal `allOnlyG ≻ (k+1)` needs the left's
      instantiation to stop, and `allOnly ≻ k` at n′ − 1 = 0 says
      nothing.  Counterexample at k = 0: `Vl = ƛ x. x` (no `∀`
      type; `𝒱` does not type the left), any value `Vr`: `allOnly ≻ 0` holds,
      `allOnlyG ≻ 1` fails since `(ƛ x. x) ⦂∀ [T]` is stuck.  The rows
      need only the same stage: the right's `ground` step is counted
      before the hypothesis (`bang∀`, `bangF`), and with c′ the
      identity the left cast alone gives the stage directly.
    * (I2) is the case `∀⊑★` (ground `∀★`): the pair clause at `dp q`
      is the dead clause at q (`pairToDead`, `deadToPair`, both
      directions, every stage): the same instantiations at a
      well-formed descriptor's two types, the right's annotation `★`
      both times, and the bodies related alike by the substitution
      lemma at `dead → pair` (`deadPairˢ`: X ↦ X, Y ↦ Y + 1; a dead
      variable has no relation condition).  Example: `∀X.★→★ ⊑ ★` with X
      dead, lifted to `∀X.★→★ ⊑ ∀★`.
  * The converses (`projTop`): if `𝒱 d (tickR d k) r w δ Vl (W ⟨ c ⟩)`
    then `𝒱 d k r′ w δ Vl W`, one stage down in `≻` (the right's
    untag is counted).  On the example at stage 2: `allOnlyG ≻ 2` at
    n′ + 1 = 2 gives the body `funStar 1` with the relation bounded by 1,
    which is `allOnly ≻ 1`'s body at n′ = 1 exactly; the value inside
    the right's `ℰᵍ` takes no step, so the stage drops by one
    (`ℰᵍ-unframe≻`).  In `≺` the same stage.
  * The right's projection (`proj？F`, `proj？A`) is `case↦？⇒` with the
    left cast generic: the right's value is injected at the ground
    (`injTopOf`, from F1's `injOf` and the clauses' tags), it untags,
    then the hypothesis at the lifted source (after the right's
    `expand`), or the left cast alone.
  * No new hypothesis: only the induction hypothesis, the left cast
    alone and `CastHyp`'s fields.  `inst∀★`, `OpenInst!`, `OpenAll!`,
    `Open∀` and `instAllStar` were deleted: the generic rows need no
    case split on the right cast.
* **Left `∀ᶜ` against the other right heads** (`step∀`, `stepAll!`).
  * `↦` (`caseAllFun`, done).  Example: left `∀ᶜ (id X ↦ id ★)` from
    `∀X.X→★`, right `id ★ ↦ id ★`, at `∀X.X→★ ⊑ ★→★` on both sides.  By
    precision both derivations are `∀⊑`; the right's cast at a value is
    a function proxy, a value, so this is case 7's `MainO` with the
    whole right `↦` (the hypothesis at c against `c₁′ ↦ c₂′`).
  * `id ι`, `id Y`: impossible, X would occur below `ι` or `Y`
    (`onlyNotInι`, `onlyNotIn`).
  * `c′ !` into `bot⊑★` (done, `bang∀`).  A ground `ι` or `★⇒★`
    there is impossible by shapes (`allShape`), a ground variable by
    `onlyNotIn`.  Into `∀⊑` or `∀⊑★`: done (`bangO⇒`, `bangO∀`), the
    injection lemmas above.  Example: left `∀ᶜ ((？ι ↦ ι!) !)` from
    `∀X.ι→ι` to `∀★`, right `(∀ᶜ ((？ι ↦ ι!) !)) !` from `∀Y.ι→ι`, at
    `∀⊑∀ (ι→ι ⊑ ι→ι)` to `∀⊑★ ★⊑★`.
  * `？ c′` (done, `proj？F`, `proj？A`): the right's value is an
    injection, which the right untags; then the hypothesis at the whole
    left against c′, by the converses of (I1) and (I2).  A ground `ι`
    or a variable is impossible: the ground has the source's shape
    (`allProjShape`, `noVarShape`).
* **`inst` against `inst`, X paired: done** (`caseInstInst`,
  `proof/LR/CaseInstInst.agda`; its hypothesis at `c [★/0]ᶜ` against
  `c′ [★/0]ᶜ`, below the casts' sizes by `castSize-instInst`).
  * The subcase `δl B ≡ ★` does not arise (`instTgt≢★`, `instB★`):
    `δl B ≡ ★` with B ≢ ★ forces B to be a variable Z, and the body
    cast `c : A ∼ ⇑ Z` would target a variable (`castVar`), against
    `NonVar A`, `zero ∈ᵗ A`.  The same at σR on the right.
  * Example: both sides `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`,
    from `∀X.X→X ⊑ ∀Y.Y→Y` to `★→★ ⊑ ★→★`.  Both allocate (α, α′ :=
    `★`); applied to related arguments at `★`, both untag at `★` (the
    identity), seal at α (α′), the bodies return the sealed values, the
    reveals unseal them, both tag them: related at `★`.
  * Proof: both sides take `β-inst` (`allocLR`, in `worldLR w ★`; one
    counted step in each direction, so the rest is at s < n); the
    source's pair clause at `sdesc [α] [rseal α′] (desc ★⊑★ [] [])`
    (well formed; right type α′) relates the two instantiations at
    stage s (`clause`, annotations by `annot`); the main conversion
    lemma in pair mode reveals both as `★` (`ConvI-newP`, the seal
    hypotheses `SealNewP.sealNewP` with the target relation `★⊑★` bounded
    by s + 1); X := `★` on both sides (`SubI★★`, `𝒱-subst` at
    `singleˢ ★⊑★`); `ℰ-bind₂ᵀ` with the two casts (the right's
    instantiation typed as in preservation, `typedI`) and the
    hypothesis, its `CastHyp` the goal's moved along the allocation
    (`IH.hyp₂`: `CastR.envR` on both sides, `VarI-≅`).
  * New hypotheses: none; nothing new for the fundamental lemma.

**Case 4 against a moving right cast** (`rowInst`, done;
`proof/LR/CaseInstInst.agda`, `caseInstOnly`; the field is gone,
`rowInst` is a function of `proof/LR/CastInduction.agda`).
* Example: left `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` against a right
  `(id ★ ↦ id ★) : ★→★ ∼ ★→★`, values `Λ ƛ x`, `ƛ y`, from
  `∀X.X→X ⊑ ★→★` to `★→★ ⊑ ★→★`.  The left allocates α := `★` and
  reveals it; the right's proxy is a value; applied, both return their
  arguments.  True in both directions.
* Proof: `CaseLInst`'s `InstL`, made generic in the right: its right
  term is the right value in a frame (none for the left cast alone,
  `□ ⟨ c′ ⟩` here, renamed by the left allocation's identity right
  embedding, `ren-refl`), and the casts are related by the caller
  (`ihL`: the left cast alone; `ihB`: the hypothesis at `c [★/0]ᶜ`
  against c′, the right's cast read in the futures by `HypL.castR₂`).
  `HypL` (the moved hypotheses) is now a top-level module.
* The other sources (`rowInst`): `∀⊑∀` against a right `inst`
  (`caseInstInst`), against a right `∀ᶜ` or `gen` impossible
  (`instPair`), against `bot-elim` empty (`caseBotR`), against
  `bot-intro` impossible (X paired below `★`, `pairNotOnly`); the
  sources `bot-elim`, `bot⊑★`, `∀⊑★` contradict `NonVar A` or
  `zero ∈ᵗ A`.  `OpenInst` is deleted.
* No new hypothesis.

**Two-sided `gen`: done but for a right `inst` into `∀⊑∀`** (`rowGen`
is gone; `stepGen` in `proof/LR/CastInduction.agda`; the open field is
`genInstPair`).
* **Case 1, `gen` against `gen` into `∀⊑∀`: done** (`caseGenGen`,
  `proof/LR/CaseGenGen.agda`).
  * Example (checked on paper in both directions, then mechanized):
    both `gen((Y!) ↦ (？Y)) : ★→★ ∼ ∀Y.Y→Y` on `ƛ y`.  At the pair
    clause (types T, T₀) both take `β-gen` (α := T, α′ := T₀).
    Applied to arguments related at X's relation, each side conceals at its
    variable and tags it, `ƛ y` returns it, `？` untags it, the reveal
    unseals it: the arguments.
  * Proof (at clause stage s + 1; stage 0 is `ℰ-zero`): `anti₁₁` takes
    both `β-gen` steps into `worldLRT w′ T₀ tg`, a world where α's tag
    is `tg = (just α′ , seals α Xs (rseal α′ ∷ Ys) c₀)`, its entry
    tagged by α′; `LamPair`, now with the tag as a parameter
    (`proof/LR/ConvLambda.agda`, `worldLRT`, `extLRT`), reveals both;
    inside, the hypothesis at `(c , c′)` under `pair Φs`/`pair Φt`, X
    read as α against α′ with the entry as its relation.  The source is p
    weakened past X on both sides (`renᵖ wk-pairᴿ`, `𝒱-ren`).
  * X's base cases (`NewVarP`), from the tag: `id α` against `id α′`,
    one `β-id` each; `？α` against `？α′`, `tag-untag` on both sides
    (`★` at the ground α reads α's tag, whose right variable says the
    right is tagged α′; the entry relates the payloads at the same
    stage), or the left's blame at another ground; flipped, `α!`
    against `α′!` are values related at `★` through the tag.  The old
    variables by `VarI-extPV` (paired on both sides, any modes; the
    `gen` bodies give X the mode `★∼X`, flipped `X∼★`).
  * New hypotheses: none.  `LamPair`'s tag is a parameter, not a
    hypothesis: the fundamental lemma's `Λ⊑Λ` chooses it (no
    counterexample; the stop rule did not fire).
* **Case 5 with the right moving or not (target `∀⊑`): done**
  (`proof/LR/CaseGen.agda`).
  * `MainGB` is `MainGL` with the induction hypothesis at the body c
    against the whole right cast g; the right term is `Vr ⟨ g ⟩`,
    renamed, untouched by the left's allocation and reveal.
  * A right value cast (`↦`, `∀ᶜ`, `gen`; `caseGenVal`): `MainGB` at
    once.  Example (paper, both directions): left
    `gen ((X!) ↦ (？X)) : ★→★ ∼ ∀X.X→X`, right `id ★ ↦ id ★`, values
    `ƛ x`, `ƛ y`, from `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.  At the clause at
    T the left allocates α := T and returns its argument through the
    seal and tag at α; the right proxy returns its argument after two
    identity steps (counted in `≻`, where the relation is downward
    closed).
  * A right `inst` (`caseGenInstO`): case 6's skeleton, as
    `∀instOnlyO`; the right runs to a value, and at each clause its run
    is replayed at the replay world, where `MainGB`'s clause applies to
    the cast-time term.  The left's `β-gen` is inside `MainGB`, so the
    replay takes no left step first (`replay0`): in `≺` at the clause's
    stage, in `≻` at K + n′ (K the run's counted steps), its relation bound
    read back at n′ by `lowB` (`lowStg`).
  * A right `c′ !` (into `★`): `bangO⇒`, `bangO∀` (generic in the left
    cast) by the ground, whose shape is the left target's (`genShape`);
    a ground variable or `ι` is impossible by shapes.  A right `？ c′`:
    `proj？F`, `proj？A` with the source lifted to the ground, whose
    shape is the left source's (`projShape`, `shapeG`).
* **The `∀⊑★` (dead variable) clause:** impossible, X occurs in the
  `gen`'s target (`deadZ`; this includes `∀X.★ ⊑ ★`); so are `bot⊑★` and
  a target `∀X.X` (`NonVar`).
* **Impossible:** `gen` against `∀ᶜ` into `∀⊑∀` (`genAllPairR`: the
  target puts X where the right keeps its binder, X is not in the
  left's source, so that source, and by precision the right's, has `★`
  above it); against `id ι`, `id Y` (`⊑ι-closed`, `nv⊑var`); against
  `bot-intro` (`belowBot`, `onlyNotIn`); against `bot-elim` the right
  source is empty (`caseBotR`).
* **Open: `gen` against `inst` into `∀⊑∀` (`genInstPair`), blocked as
  `∀instOnly` into `∀⊑∀` below.**  Reachable (paper): left
  `gen (∀ᶜ ((X!) ↦ id W)) : ∀W.★→W ∼ ∀X.∀W.X→W`, right
  `inst (gen ((Z!) ↦ (Y!))) : ∀Y.★→Y ∼ ∀Z.Z→★`; source
  `∀⊑∀ (⇒⊑⇒ ★⊑★ W⊑Y)`, target `∀⊑∀ (∀⊑ (⇒⊑⇒ X⊑Z W⊑★))`.

**`∀instOnly` and `genInstPair` into `∀⊑∀`: blocked by the replay**
(superseded: both are proved by closing the right's `inst` first,
notes/outer-replay.md).
Both have a right `inst`, which runs at the cast, and a target pair
clause, which instantiates the right's result at its own type T₀.
* Example (the task's): left `∀ᶜ (inst (id X ↦ W!))`, right
  `inst (gen ((Z!) ↦ (Y!)))`, cast world w with right store `[]`.  The
  right's run allocates α′ (`inst`, α′ := `★`) and gives
  `U = P ⟨ gen … ⟩`.  Later the right program allocates γ′.  The target
  `∀⊑∀ (⇒⊑⇒ X⊑Z ★⊑★)` is a pair clause: at w′ (right store `[α′ γ′]`),
  descriptor `sdesc [] [rseal γ′] (desc ι⊑ι [] [])`, T₀ = `＇γ′`, it
  asks about `U ⦂∀ [＇γ′]`.
* What is known about U comes only from the hypothesis about Vr, whose
  instantiations must be compared at the right's actual allocation α′:
  case 6's replay, at a world whose right store is `[]` with α′ and γ′
  reserved.  The replayed run allocates α′, but γ′ stays reserved (it is
  newer than α′; a store is a prefix of the scope), so
  `U ⦂∀ [＇γ′]` is not a term over any replay store.  Replaying only up
  to U and then instantiating at w′ needs the relation at U itself,
  which is the goal.
* So the proof route the notes planned (case 6's replay around case 7's
  core) does not go through with the current definitions: right terms
  are store terms (Design (W)), and the pair clause's T₀ ranges over the
  whole store of the clause's world (`allPair`, `PreTy`).  Changing
  either is a change to `proof/LR/Relation.agda` or `proof/LR/World.agda`; not
  done.  Both rows stay open as fields of `Rows`.

**Next, in order** (items 5–9 of Section 6.9):
1. conversions;
2. identity casts;
3. the cast lemma, with the world-change lemma;
4. compatibility lemmas;
5. the fundamental lemma;
6. the guarantee.

**Not yet checked against the definitions** (they were checked on paper
against Section 6.5, before the switch to descriptors):
* the fundamental lemma's `Λ` cases, beyond their conversion
  instances (`ConvLambda`);
* the shared type application;
* the cast lemma's cases 4–8.

The descriptor version should not change them, because every relation the
paper proofs use is a descriptor (Section 6.11).

**The right cast alone** (the rule `⊑⟨⟩`; `proof/LR/CastLemmaR.agda`,
done).

* **The rule is narrowed to the one cast elaboration inserts on the
  right alone.**  Example: left `f 3` with `f : ℕ → ℕ`, right `g 3`
  with `g : ★` (source rule `·⊑·★ᴳ`, `case-·★` of
  `proof/LR/Elaboration.agda`).  They elaborate to

      left   f · (3⟨c⟩)
      right  (g ⟨？(id ★ ↦ id ★)⟩) · (3⟨d⟩)

  The argument casts are two-sided (`⟨⟩⊑⟨⟩`); the operator cast
  `dynamic-function-cast = ？(id ★ ↦ id ★) : ★ ∼ ★→★` is on the right
  only.  No other source rule inserts a right cast alone (`Λ⊑ᴳ` and
  `[]⊑ᴳ` insert none), so `⊑⟨⟩` in `proof/LR/CastPrecision.agda` fixes that
  cast, and `Eᴱ-·★` in `Elaborate.agda` fixes the operator cast of
  an application at `★` to `dynamic-function-cast` (`compileᴱ` already
  inserts exactly it):

      ⊑⟨⟩ : Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ ★ ∶ p → (r : Φ ⊢ A ⊑ ★ ⇒ ★)
          → Φ ∣ γ ⊢ M ⊑ M′ ⟨ dynamic-function-cast ⟩ ⦂ A ⊑ ★ ⇒ ★ ∶ r

  So a right `inst` or `gen` alone never arises (rows 3 and 4 of
  `notes/cast-reachability.md`).
* **The lemma** (`castLemmaR`), at that cast in any right environment
  μ′ (so at `subst∼ s dynamic-function-cast`, which reduces to it):
  one correspondence Φ and one interpretation δ, as in the rule.

      castLemmaR : ∀ d n (p : Φ ⊢ A ⊑ ★) (r : Φ ⊢ A ⊑ ★ ⇒ ★) w
        → Value Vl → Value Vr → 𝒱 d n p w δ Vl Vr
        → ℰ d n r w δ Vl (Vr ⟨ ？(id ★ ↦ id ★) ⟩)

  Proof: A is below `★ ⇒ ★`, so p lifts to the ground (`lift⇒`), the
  right untags (`projRF`, one counted step in `≻`, paid by the `⇒⊑★`
  guard), and the lifted derivation is r (`⊑-unique`).  The cast is the
  identity at its ground, so there is no recursion, no `CastHyp` and
  no transfer between correspondences.
* **Deleted** with the narrowing: the general right-alone induction
  (`CastInductionR`, `RowsR` with its open fields `rowInstR`,
  `rowGenPairR`), its heads (`CaseRFun`, `CaseROnly`, `CaseRAll`,
  `CaseRGen`, `CaseRInj`, `CaseRProj`), its statement and hypotheses
  (`CaseRStatement`, `CaseRHyp`: `CastHypR`, `VarIR`), the transfer
  (`CaseRTransfer`), and the stale one-sided section of
  `proof/LR/CastCases.agda`.  They are in git history (commit
  8d09fd0b) if a right cast alone other than `？(id ★ ↦ id ★)` is ever
  needed.

**Compatibility lemmas** (step 4 of the plan; `proof/LR/Semantic.agda`,
`proof/LR/Compat*.agda`, all in `All.agda`).  All eleven rules of
`proof.LR.CastPrecision` are done, and so is the fundamental lemma's fold
(`proof/LR/Fundamental.agda`, `fundamental`: term precision implies
the semantic judgment, by induction on the derivation).  The guarantee
(step 5) is done too: see "The guarantee" below.

* **The semantic judgment** (`proof/LR/Semantic.agda`), Section 6.8's
  statement made exact:

      record _∣_⊨_⊑_⦂_⊑_∶_ Φ γ M M′ A B p : Set₁ where
        field
          typedR : ⟨ Δ′ , liftsᵗ Δ′ , rightCtx γ ⟩ ⊢ M′ ⦂ B
          run : ∀ d n w (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ′ ↪ᵗ storeR w) δ
            → FundI Φ w ηL ηR δ
            → ∀ σL σR → 𝒢 d n γ w δ σL σR
            → ℰ d n p w δ (close ηL σL M) (close ηR σR M′)

  * `close η σ M = subst σ (renameᵗᵐ η M)`: the term's type variables
    are renamed into the store (Section 6.4: they are the store
    variables of the enclosing `Λ`s), then values are substituted.
  * `FundI Φ w ηL ηR δ`: δ reads X as `＇ ηL X` and Y as the store
    variable `ηR Y` in the scope; every relation is an entry `ent X`, whose
    outermost seal is `ηL X` (`entL`) and which, for a paired X ↔ Y, is
    right-sealed by `ηR Y` (`rsealP`); X's tag is its entry, tagged by
    its partner (`tagP`) or by nothing (`tagO`); no orphan
    (`noOrphan`).  At `Φ = []` every field is vacuous.
  * `𝒢 d n γ w δ σL σR`: at each variable of γ, values related by
    `𝒱ᵀ` at its precision.
  * Why `typedR`: an application gives the function clause a typed
    right argument (Section 7, "Typing the right").  The right term's
    type is not determined by the closed term (`ƛ` is unannotated:
    `ƛ y. y` has every type `B → B`), so the type the precision rule
    predicts must be carried.  Every rule's typing is immediate;
    `liftsᵗ Δ′` binds Δ′'s variables to nothing, so renaming into any
    store is a store renaming (`lifts-ren`), and the closed term is
    typed at `δr` (`closeTyped`).
* **Done** (each: semantic premises to semantic conclusion):
  * `x⊑x`, `κ⊑κ`, `ƛ⊑ƛ`, `·⊑·`, `⊕⊑⊕` (`proof/LR/CompatTerm.agda`).
    `ƛ⊑ƛ`: both sides take `β`, the body's judgment at the future and
    the extended substitutions (`close-β`, from the fusion laws of
    `proof/LR/CompatSubst.agda`).  `⊕⊑⊕`: `𝒱` at `ι⊑ι` does not fix the
    constant's type (`$ true` against `$ true` is related at `ℕ ⊑ ℕ`),
    so the right values' typing (`ℰ-bind₂ᵀ`) gives the constants their
    type and `δ-⊕` fires on both sides.
  * `⟨⟩⊑⟨⟩` via `castLemma`, `⊑⟨⟩` via `castLemmaR`
    (`proof/LR/CompatCast.agda`).  The cast lemma's hypotheses
    (`hypF`), checked against the paper check of "`gonly`" above:
    `Φs = Φt = Φ`, `ls = rel δ`; `sL`, `sR` are the store renamings
    `renAfter (ηL) … idE`, so `subst∼ sL c` is the program's renamed
    cast (`subst-ren`); `starFree`/`starFreeR` hold because every type
    is a store variable; the relations are entries (`good-syn`,
    `storeFreshP/O/R`).  `var`/`varF`: every world cast at Z is
    `id α`, `α!` or `？α` at Z's store variable α, in any environment
    (`Shape`, read off `renAfter` and its flip), and α's tag is Z's
    entry (`VarFacts`, moved to futures by `tags≡`); so the base cases
    are `NewVarP` (paired) and `NewVar` (left-only), and
    `genTo`/`genFrom` are refuted by `↔-only-⊥`.  No counterexample.
  * `Λ⊑Λ` (`proof/LR/CompatLam.agda`): at a clause (descriptor
    `sdesc Xs Ys c₀`, types T, T₀) both sides take `β-Λ` (`anti₁₁`);
    the body's judgment at `keep ηL`, `keep ηR`, the bound variable's
    relation its store entry `seals β Xs (β′ ∷ Ys) c₀`, tagged by β′
    (`FundI-pair`); `LamPair` turns it into the clause's relation.  The
    substitutions move by `𝒱-ren` at `wk-pairᴿ` (`LiftPair` weakens
    their precisions).
  * `•⊑•`, `•⊑` (`proof/LR/CompatTyApp.agda`): the clause at the
    descriptor `desc q env envR` of the rule's premise, over δ's own
    entries (`Inst`); it is well formed by `rsealP`, `noOrphan`.
    `𝒱-tyapp`/`𝒱-tyappO` give r.  The strict bounds are met because a
    type application is not a value: the counted side steps before a
    value is read (`ℰᵍ-map<`, `ℰᵍ-mapL<`).  `•⊑` into `★` in `≻`
    reads the guarded clause, through `Gᵇ-subst` (the right takes no
    step there, so the value is read at the clause's own stage, where
    `𝒱-tyappO` does not apply but `Gᵇ` reads one stage down).
* **`Λ⊑`** (`proof/LR/CompatLamOnly.agda`, `compat-Λ⊑`).  The right
  term need not be a value.  Example (Φ = [], X left-only;
  `proof/LR/LamOnlyProbe.agda`, deleted; in git history, `prec₁`, `sem₁`):

      left   Λ X. (ƛ x. x) ⟨ id X ↦ X! ⟩
      right  ((ƛ y. y) ⟨ (id ★ ↦ id ★)! ⟩) ⟨ ？(id ★ ↦ id ★) ⟩

  related at `∀X. X → ★ ⊑ ★ → ★` by `Λ⊑` over `⊑⟨⟩` over `⟨⟩⊑⟨⟩`
  over `ƛ⊑ƛ`; the right takes `tag-untag` to `ƛ y. y`
  (`right₁-step`).  The proof follows `caseGenInstO`
  (`proof/LR/CaseGen.agda`):
  * The core (`Main.Core.out`): at a future and a descriptor
    `sdesc Xs Ys c₀`, the left takes `β-Λ` (`allocL`), allocating β
    with tag `(nothing , seals β Xs Ys c₀)`; `LamOnly` reveals β; inside,
    the premise's judgment at the body, β's relation its store entry
    (`FundI-only`), the substitutions moved by `𝒱-ren` at `wk-onlyᴿ`,
    against the right term unchanged.
  * The right's run, from the core at the reflexive extension: there
    the left body is a value, so in `≺` `ℰ ≺ 1` forces the right to a
    value U (`extract≺`: the left neither runs a step nor blames); in
    `≻` the right runs out (the goal's first disjunct), or arrives
    (`extract≻`).  No typing of the right is needed for termination.
  * The clauses at the arrival (`ℰ-runR`, `Main.AtArr`): at each
    clause the run is replayed at the replay world, where the right is
    its original term and the core applies (`replay0`).
  * Into `★`.  In `≺` the clause also needs `injOf p U`: the core's
    arrival relates the body to U at p, and `injSame` reads the ground.
    In `≻` the arrival at a positive stage m is read by `G`: the
    injection the same way (the core's arrival stage is at least m,
    `posArr`), and the guarded clause from the clause with slack 1
    (`Cl→allOnlyG`, `revL₁`), whose replayed relation, bounded at
    `(K + n′) ∸ 1`, is read back at `n′ ∸ 1` by `lowG`: `Gᵇ-subst` at
    the identity with `SubI-lower`, at stages up to n′ (the body `Gᵇ`
    reads its relation one stage down, so the bound n′ ∸ 1 suffices at
    stage n′).  At stage 0, `G 0` is `⊤`.
  * No definition or statement changed; no counterexample.
* **Compiled program pair** (`LamOnlyProbe`, example 2): the source
  programs `Λ X. λx:X. x` and `λx:★. x`, related by `Λ⊑ᴳ`, compile to
  `Λ (ƛ x)` and `ƛ y`; `elaboration-preserves-precision` relates them,
  every derivation between a `Λ` and a `ƛ` is `Λ⊑` (`Λ⊑-inv`,
  `reaches₂`), and `fundamental` gives the semantic judgment
  (`sem₂`).

**The guarantee** (step 5; the theorem is `GradualGuarantee.agda` at
the top of `GTSFImp/`, imported by `All.agda`; proof
`proof/LR/Adequacy.agda` and `proof/LR/Guarantee.agda`; examples
`GradualGuaranteeExamples.agda`).

* **Observational precision** (`ObservationalPrecision.agda`): for
  closed cast-calculus programs L : A and R : B, `L ⊑ᵒᵇˢ R ⦂ A ⊑ B` is
  a record with four fields:
  1. (`left-value`) L reaches a value V: R reaches a value V′, and if
     A is a base type ι, then V is a constant κ and V′ is κ or κ
     injected into ★ at ι (`Reduction.ConstOrInj`);
  2. (`left-diverges`) L diverges: R diverges (`Divergesᶜ`: neither a
     value nor `blame` is reached);
  3. (`right-value`) R reaches a value V′: L reaches a value V, and if
     B is a base type then V and V′ are the same constant; or L blames;
  4. (`right-diverges`) R diverges: L never gets stuck
     (`DivergeOrBlameᶜ`).
* **Statement** (`dynamic-gradual-guarantee`): for closed source
  programs `μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p` and any typing derivations
  `M⊢`, `M′⊢`, `compileᴱ M⊢ ⊑ᵒᵇˢ compileᴱ M′⊢ ⦂ A ⊑ B`.

  Example (`GradualGuaranteeExamples`, `id-three`): L = `(λx:ℕ. x) 3`
  returns `3`; R = `(λx:★. x) 3` returns `3⟨ℕ!⟩`; part 1 says R's value
  is `3` or `3` injected, and it is the injection.

  Observational precision observes constants only, so the logical
  relation stays out of the audit surface.  The relation gives more:
  final values are related by `𝒱 d n q` at every stage n, in a world
  over the two final stores (`RelAt`, `part1`, `part3` in the proof), for the `q` that
  elaboration gives.  The observation is read off `𝒱` at stage 0
  (`obsBase≺`, `obsBase≻`): at `ι⊑ι` both values are `$ κ`; at `ι⊑★`
  (`≺`) the right value is `$ κ` under an injection at ι (`baseInj`);
  into a base type only `ι⊑ι` applies (`⊑-base`: `∀⊑` into a base
  type would need its variable to occur in it).  The condition is on
  the types, not on V being a constant: at a function type `𝒱` is
  `funRel`, which does not by itself refute a constant.
* **Proof** (`dgg`), in three pieces: compilation preserves precision
  (`elaboration-preserves-precision`), the fundamental lemma at the
  closed instance (`closedℰ`), and adequacy (`adequacy`, in
  `proof/LR/Adequacy.agda`: programs in `ℰ d n` at `w₀` for both
  directions and every n are related by `⊑ᵒᵇˢ`).
  * The closed instance (`closedℰ`): at Φ = [], γ = [], the initial
    world `w₀` and `closedI`, `FundI` and `𝒢` are vacuous and closing is
    the identity (`subst-id`, `renameᵗᵐ-id`); so the compiled programs
    are in `ℰ d n` for both directions and every n.
  * Adequacy, by determinism (`det`, `det-value-run`, `det-value-↠`).
    If the left reaches V in k steps, `ℰ ≺ (k + suc n)` can only be its
    third disjunct (the left neither runs past a value nor blames,
    `valBlame`), at a right value V′ related at stage `suc n`, hence at
    n (`𝒱-down`); V′ is the same for every n.  Part 3 is the mirror
    with `ℰ ≻`, where the left may blame.  Part 2: a right value gives
    part 3; a right `blame` in k steps makes `ℰ ≻ (suc k)` a left blame
    (the right cannot run past `blame`, `noExtend`, nor reach a value,
    `valBlame`).  Part 4: the left reaches N in k steps; `ℰ ≺ (suc k)`
    says the left runs one step further (so N steps, `nextStep`), or
    blames within k steps (so N is `blame`), or the right converges
    (excluded).
* **Grounded checks** (`GradualGuaranteeExamples`, top-level imports
  only):
  * `idℕ`: part 1 at the left's `eval` run, read at the right's run
    (`det-↠-value`), says the right's value is `3` or `3` injected
    (`id-three`); it is `3` under a cast (`r₁-cast`).
  * `add`: `(λx:ℕ. x) 3 + 1` against `(λx:★. x) 3 + 1`, both at ℕ: part
    3 at the right's run gives the same constant on the left
    (`add-part3`); both return `4`.
  * left `(λx:ℕ. x) ((λy:★. y) true)` blames (the argument cast from
    `★` to `ℕ` fails); right `(λx:★. x) ((λy:★. y) true)` returns
    `true`.  Part 3 at the right's run must be the blame branch
    (`b-part3`), since the left reaches no value (`↠-value-blame`).
* Nothing open.  The public statement, through `⊑ᵒᵇˢ`, observes
  constants instead of `𝒱`; the relation and its proof are unchanged.
