module proof.LR.Positions where

-- File Charter:
--   * Positions of type variables (notes/logrel-dgg.md, "Positions and
--     the impossible rows").  A path is a list of function sides; `∀`
--     nodes are transparent, so one path names the same position in
--     `∀X.A` and in A, across `inst`, `gen`, `∀⊑` and `∀⊑∀`.
--     `X at π ∈ A`: the variable X sits at π.  `★Along π A`: a `★` of
--     A sits at π or above it.
--   * The occurrence lemma (`keep→`, `keep←`): a cast keeps each
--     variable of mode `X∼X` at the same positions.
--   * A variable that a cast's source lacks reaches its target only
--     where the source has `★` (`fresh→`, and `fresh←` for the target).
--   * At most one variable sits at a position (`at-unique`).
--   * Precision: a paired variable sits at its partner's positions
--     (`pair→`, and `pair←` for a partner that is not an `rvar` and has
--     no other partner), a left-only one where the right has `★`
--     (`only⊑`); a left `★` is a right `★` (`★⊑`).
--   * The binder of the source of an eager cast that is not an `inst`
--     keeps its positions (`allKeep`), unless the source is `∀X.X`.
--   * The impossible rows of the cast lemma (`genAllPair`,
--     `genAllOnly`, `instAllAll`, `instAllOP`, `genAllOP`, `crossPO`,
--     `crossOP`, `instPair`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using () renaming (suc to sucℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong)

open import Types
open import Consistency
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager; NotInst; e-gen)
open import proof.ImprecisionConsistency using (unshift-occurs)
open import proof.LR.ConvBase using (↔-only-⊥)
open import proof.LR.GroundAgree using (∈⇒R; noTo★; noFrom★; flip-XX;
  ↔-fun; Sole; sole-here; sole-pair; sole-only; sole-link)
open import proof.LR.PrecisionSubst using (only★)
open import TypeRenaming using (∈→≢★)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Paths
------------------------------------------------------------------------

data Side : Set where
  dom cod : Side

Path : Set
Path = List Side

infix 4 _at_∈_

-- the variable X sits at π (`∀` nodes transparent)
data _at_∈_ : ∀ {Δ} → TyVar Δ → Path → Ty Δ → Set where
  at-var : ∀ {Δ} {X : TyVar Δ} → X at [] ∈ ＇ X
  at-dom : ∀ {Δ} {X : TyVar Δ} {π A B}
    → X at π ∈ A → X at dom ∷ π ∈ A ⇒ B
  at-cod : ∀ {Δ} {X : TyVar Δ} {π A B}
    → X at π ∈ B → X at cod ∷ π ∈ A ⇒ B
  at-all : ∀ {Δ} {X : TyVar Δ} {π A}
    → suc X at π ∈ A → X at π ∈ `∀ A

-- a `★` sits at π or above it
data ★Along : ∀ {Δ} → Path → Ty Δ → Set where
  sa-★ : ∀ {Δ π} → ★Along {Δ} π ★
  sa-dom : ∀ {Δ π} {A B : Ty Δ} → ★Along π A → ★Along (dom ∷ π) (A ⇒ B)
  sa-cod : ∀ {Δ π} {A B : Ty Δ} → ★Along π B → ★Along (cod ∷ π) (A ⇒ B)
  sa-all : ∀ {Δ π} {A : Ty (sucℕ Δ)} → ★Along π A → ★Along π (`∀ A)

unall : ∀ {π} {A : Ty (sucℕ Δ)} → ★Along π (`∀ A) → ★Along π A
unall (sa-all s) = s

-- a variable's position has no `★` along it
at★ : ∀ {X : TyVar Δ} {π A} → X at π ∈ A → ★Along π A → ⊥
at★ at-var ()
at★ (at-dom i) (sa-dom s) = at★ i s
at★ (at-cod i) (sa-cod s) = at★ i s
at★ (at-all i) (sa-all s) = at★ i s

at-unique : ∀ {X Y : TyVar Δ} {π A} → X at π ∈ A → Y at π ∈ A → X ≡ Y
at-unique at-var at-var = refl
at-unique (at-dom i) (at-dom j) = at-unique i j
at-unique (at-cod i) (at-cod j) = at-unique i j
at-unique (at-all i) (at-all j) with at-unique i j
at-unique (at-all i) (at-all j) | refl = refl

at→∈ : ∀ {X : TyVar Δ} {π A} → X at π ∈ A → X ∈ᵗ A
at→∈ at-var = var-∈
at→∈ (at-dom i) = ∈-fun-left (at→∈ i)
at→∈ (at-cod i) = ∈⇒R (at→∈ i)
at→∈ (at-all i) = ∈-all (at→∈ i)

∈→at : ∀ {X : TyVar Δ} {A} → X ∈ᵗ A → Σ Path (λ π → X at π ∈ A)
∈→at var-∈ = [] , at-var
∈→at (∈-fun-left i) with ∈→at i
∈→at (∈-fun-left i) | π , j = dom ∷ π , at-dom j
∈→at (∈-fun-right n i) with ∈→at i
∈→at (∈-fun-right n i) | π , j = cod ∷ π , at-cod j
∈→at (∈-all i) with ∈→at i
∈→at (∈-all i) | π , j = π , at-all j

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

at-ren : ∀ {Δ Δ′} (ρ : Δ ⇒ʳ Δ′) {X π A}
  → X at π ∈ A → ρ X at π ∈ renameᵗ ρ A
at-ren ρ at-var = at-var
at-ren ρ (at-dom i) = at-dom (at-ren ρ i)
at-ren ρ (at-cod i) = at-cod (at-ren ρ i)
at-ren ρ (at-all i) = at-all (at-ren (extᵗ ρ) i)

at-unren : ∀ {Δ Δ′} (ρ : Δ ⇒ʳ Δ′) (A : Ty Δ) {Z π}
  → Z at π ∈ renameᵗ ρ A → Σ (TyVar Δ) (λ X → ρ X ≡ Z × X at π ∈ A)
at-unren ρ (＇ Y) at-var = Y , refl , at-var
at-unren ρ (A ⇒ B) (at-dom i) with at-unren ρ A i
at-unren ρ (A ⇒ B) (at-dom i) | X , e , j = X , e , at-dom j
at-unren ρ (A ⇒ B) (at-cod i) with at-unren ρ B i
at-unren ρ (A ⇒ B) (at-cod i) | X , e , j = X , e , at-cod j
at-unren ρ (`∀ A) (at-all i) with at-unren (extᵗ ρ) A i
at-unren ρ (`∀ A) (at-all i) | zero , () , j
at-unren ρ (`∀ A) (at-all i) | suc X , refl , j = X , refl , at-all j

at-unshift : ∀ {A : Ty Δ} {X π} → suc X at π ∈ ⇑ᵗ A → X at π ∈ A
at-unshift {A = A} i with at-unren suc A i
at-unshift {A = A} i | X , refl , j = j

zero∉⇑ : ∀ (A : Ty Δ) → zero ∈ᵗ ⇑ᵗ A → ⊥
zero∉⇑ A i with ∈→at i
zero∉⇑ A i | π , j with at-unren suc A j
zero∉⇑ A i | π , j | X , () , k

★-unren : ∀ {Δ Δ′} (ρ : Δ ⇒ʳ Δ′) (A : Ty Δ) {π}
  → ★Along π (renameᵗ ρ A) → ★Along π A
★-unren ρ (＇ Y) ()
★-unren ρ (‵ ι) ()
★-unren ρ ★ sa-★ = sa-★
★-unren ρ (A ⇒ B) (sa-dom s) = sa-dom (★-unren ρ A s)
★-unren ρ (A ⇒ B) (sa-cod s) = sa-cod (★-unren ρ B s)
★-unren ρ (`∀ A) (sa-all s) = sa-all (★-unren (extᵗ ρ) A s)

------------------------------------------------------------------------
-- The occurrence lemma: a cast keeps each `X∼X` variable at its
-- positions
------------------------------------------------------------------------

mutual
  keep→ : ∀ {μ : Env∼ Δ} {A B} → μ ⊢ A ∼ B → ∀ {X π} → μ ‼ X ≡ X∼X
    → X at π ∈ A → X at π ∈ B
  keep→ (id a) eq i = i
  keep→ {μ = μ} (c ↦ d) {X} eq (at-dom i) =
    at-dom (keep← c (flip-XX μ X eq) i)
  keep→ (c ↦ d) eq (at-cod i) = at-cod (keep→ d eq i)
  keep→ (∀ᶜ c) eq (at-all i) = at-all (keep→ c eq i)
  keep→ (_! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c) eq i =
    ⊥-elim (noTo★ g s eq (at→∈ (keep→ c eq i)))
  keep→ (？ c) eq ()
  keep→ ((inst c) n) eq (at-all i) = at-unshift (keep→ c eq i)
  keep→ ((gen c) n) eq i = at-all (keep→ c eq (at-ren suc i))
  keep→ bot-elim eq (at-all ())
  keep→ bot-intro eq (at-all ())

  keep← : ∀ {μ : Env∼ Δ} {A B} → μ ⊢ A ∼ B → ∀ {X π} → μ ‼ X ≡ X∼X
    → X at π ∈ B → X at π ∈ A
  keep← (id a) eq i = i
  keep← {μ = μ} (c ↦ d) {X} eq (at-dom i) =
    at-dom (keep→ c (flip-XX μ X eq) i)
  keep← (c ↦ d) eq (at-cod i) = at-cod (keep← d eq i)
  keep← (∀ᶜ c) eq (at-all i) = at-all (keep← c eq i)
  keep← (c !) eq ()
  keep← (？_ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c) eq i =
    ⊥-elim (noFrom★ g s eq (at→∈ (keep← c eq i)))
  keep← ((inst c) n) eq i = at-all (keep← c eq (at-ren suc i))
  keep← ((gen c) n) eq (at-all i) = at-unshift (keep← c eq i)
  keep← bot-elim eq (at-all ())
  keep← bot-intro eq (at-all ())

------------------------------------------------------------------------
-- A variable the source lacks reaches the target only below a `★`
------------------------------------------------------------------------

mutual
  fresh→ : ∀ {μ : Env∼ Δ} {S T} → μ ⊢ S ∼ T → ∀ {Y π}
    → (Y ∈ᵗ S → ⊥) → Y at π ∈ T → ★Along π S
  fresh→ (id a) n i = ⊥-elim (n (at→∈ i))
  fresh→ (c ↦ d) n (at-dom i) =
    sa-dom (fresh← c (λ j → n (∈-fun-left j)) i)
  fresh→ (c ↦ d) n (at-cod i) = sa-cod (fresh→ d (λ j → n (∈⇒R j)) i)
  fresh→ (∀ᶜ c) n (at-all i) = sa-all (fresh→ c (λ j → n (∈-all j)) i)
  fresh→ (c !) n ()
  fresh→ (？ c) n i = sa-★
  fresh→ ((inst c) m) n i =
    sa-all (fresh→ c (λ j → n (∈-all j)) (at-ren suc i))
  fresh→ {S = S} ((gen c) m) n (at-all i) =
    ★-unren suc S (fresh→ c (λ j → n (unshift-occurs j)) i)
  fresh→ bot-elim n (at-all ())
  fresh→ bot-intro n (at-all ())

  fresh← : ∀ {μ : Env∼ Δ} {S T} → μ ⊢ S ∼ T → ∀ {Y π}
    → (Y ∈ᵗ T → ⊥) → Y at π ∈ S → ★Along π T
  fresh← (id a) n i = ⊥-elim (n (at→∈ i))
  fresh← (c ↦ d) n (at-dom i) =
    sa-dom (fresh→ c (λ j → n (∈-fun-left j)) i)
  fresh← (c ↦ d) n (at-cod i) = sa-cod (fresh← d (λ j → n (∈⇒R j)) i)
  fresh← (∀ᶜ c) n (at-all i) = sa-all (fresh← c (λ j → n (∈-all j)) i)
  fresh← (c !) n i = sa-★
  fresh← (？ c) n ()
  fresh← {T = T} ((inst c) m) n (at-all i) =
    ★-unren suc T (fresh← c (λ j → n (unshift-occurs j)) i)
  fresh← ((gen c) m) n i =
    sa-all (fresh← c (λ j → n (∈-all j)) (at-ren suc i))
  fresh← bot-elim n (at-all ())
  fresh← bot-intro n (at-all ())

------------------------------------------------------------------------
-- Precision
------------------------------------------------------------------------

pair→ : ∀ {Φ : Corr Δ Δ′} {C C′ X Y π} → Φ ⊢ C ⊑ C′ → Φ ∋ X ↔ Y
  → X at π ∈ C → Y at π ∈ C′
pair→ ★⊑★ x ()
pair→ ι⊑ι x ()
pair→ (X⊑Y q) x at-var with ↔-fun q x
pair→ (X⊑Y q) x at-var | refl = at-var
pair→ (⇒⊑⇒ p q) x (at-dom i) = at-dom (pair→ p x i)
pair→ (⇒⊑⇒ p q) x (at-cod i) = at-cod (pair→ q x i)
pair→ (∀⊑∀ p) x (at-all i) = at-all (pair→ p (↔-pair x) i)
pair→ r@(⇒⊑★ p q) x i = ⊥-elim (↔-only-⊥ x (only★ r (at→∈ i)))
pair→ ι⊑★ x ()
pair→ (X⊑★ o) x at-var = ⊥-elim (↔-only-⊥ x o)
pair→ (∀⊑ a z p) x (at-all i) = pair→ p (↔-only x) i
pair→ (∀⊑ᴸ y a z p) x (at-all i) = pair→ p (↔-link x) i
pair→ r@(∀⊑★ p) x i = ⊥-elim (↔-only-⊥ x (only★ r (at→∈ i)))
pair→ bot-elim x (at-all ())
pair→ bot⊑★ x (at-all ())

pair← : ∀ {Φ : Corr Δ Δ′} {C C′ X Y π} → Φ ⊢ C ⊑ C′ → Sole Φ X Y
  → Y at π ∈ C′ → X at π ∈ C
pair← ★⊑★ x ()
pair← ι⊑ι x ()
pair← (X⊑Y q) (u , nr) at-var with u q
pair← (X⊑Y q) (u , nr) at-var | refl = at-var
pair← (⇒⊑⇒ p q) x (at-dom i) = at-dom (pair← p x i)
pair← (⇒⊑⇒ p q) x (at-cod i) = at-cod (pair← q x i)
pair← (∀⊑∀ p) x (at-all i) = at-all (pair← p (sole-pair x) i)
pair← (⇒⊑★ p q) x ()
pair← ι⊑★ x ()
pair← (X⊑★ o) x ()
pair← (∀⊑ a z p) x i = at-all (pair← p (sole-only x) i)
pair← (∀⊑ᴸ y a z p) x i = at-all (pair← p (sole-link y x) i)
pair← (∀⊑★ p) x ()
pair← bot-elim x (at-all ())
pair← bot⊑★ x ()

-- a left-only variable sits where the right has `★`
only⊑ : ∀ {Φ : Corr Δ Δ′} {C C′ X π} → Φ ⊢ C ⊑ C′ → Φ ∋ X only
  → X at π ∈ C → ★Along π C′
only⊑ ★⊑★ o ()
only⊑ ι⊑ι o ()
only⊑ ι⊑★ o ()
only⊑ (X⊑Y q) o at-var = ⊥-elim (↔-only-⊥ q o)
only⊑ (⇒⊑⇒ p q) o (at-dom i) = sa-dom (only⊑ p o i)
only⊑ (⇒⊑⇒ p q) o (at-cod i) = sa-cod (only⊑ q o i)
only⊑ (∀⊑∀ p) o (at-all i) = sa-all (only⊑ p (only-pair o) i)
only⊑ (⇒⊑★ p q) o i = sa-★
only⊑ (X⊑★ o′) o i = sa-★
only⊑ (∀⊑ a z p) o (at-all i) = only⊑ p (only-only o) i
only⊑ (∀⊑ᴸ y a z p) o (at-all i) = only⊑ p (only-link o) i
only⊑ (∀⊑★ p) o i = sa-★
only⊑ bot-elim o (at-all ())
only⊑ bot⊑★ o i = sa-★

-- a left `★` is a right `★`
★⊑ : ∀ {Φ : Corr Δ Δ′} {C C′ π} → ★Along π C → Φ ⊢ C ⊑ C′
  → ★Along π C′
★⊑ sa-★ ★⊑★ = sa-★
★⊑ (sa-dom s) (⇒⊑⇒ p q) = sa-dom (★⊑ s p)
★⊑ (sa-dom s) (⇒⊑★ p q) = sa-★
★⊑ (sa-cod s) (⇒⊑⇒ p q) = sa-cod (★⊑ s q)
★⊑ (sa-cod s) (⇒⊑★ p q) = sa-★
★⊑ (sa-all s) (∀⊑∀ p) = sa-all (★⊑ s p)
★⊑ (sa-all s) (∀⊑ a z p) = ★⊑ s p
★⊑ (sa-all s) (∀⊑ᴸ y a z p) = ★⊑ s p
★⊑ (sa-all s) (∀⊑★ p) = sa-★
★⊑ (sa-all ()) bot-elim
★⊑ (sa-all s) bot⊑★ = sa-★

-- a non-variable is not below a variable
nvVar : ∀ {Φ : Corr Δ Δ′} {A Y} → NonVar A → Φ ⊢ A ⊑ ＇ Y → ⊥
nvVar () (X⊑Y q)
nvVar n (∀⊑ a z p) = nvVar a p
nvVar n (∀⊑ᴸ y a z p) = nvVar a p

------------------------------------------------------------------------
-- The binder of an eager non-`inst` cast's `∀` source
------------------------------------------------------------------------

unrenZero : ∀ (S : Ty (sucℕ Δ)) → renameᵗ (extᵗ suc) S ≡ ＇ zero
  → S ≡ ＇ zero
unrenZero (＇ zero) refl = refl
unrenZero (＇ suc X) ()
unrenZero (‵ ι) ()
unrenZero ★ ()
unrenZero (A ⇒ B) ()
unrenZero (`∀ A) ()

-- the cast is `∀ᶜ`, or a stack of `gen`s over one, or into `∀★` from
-- `∀X.X` (`bot-elim`)
allKeep : ∀ {μ : Env∼ Δ} {S : Ty (sucℕ Δ)} {T}
    (c : μ ⊢ `∀ S ∼ T) → Eager c → NotInst c → T ≢ ★
  → ∀ {π} → zero at π ∈ S → S ≡ ＇ zero ⊎ (★Along π T → ⊥)
allKeep (id ()) e ni T≢★ i
allKeep (∀ᶜ c) e ni T≢★ i = inj₂ (λ s → at★ (keep→ c refl i) (unall s))
allKeep (c !) e ni T≢★ i = ⊥-elim (T≢★ refl)
allKeep ((inst c) n) e () T≢★ i
allKeep {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    with allKeep c e ni′ (∈→≢★ z) (at-ren (extᵗ suc) i)
allKeep {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    | inj₁ eq = inj₁ (unrenZero S eq)
allKeep {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    | inj₂ f = inj₂ (λ s → f (unall s))
allKeep bot-elim e ni T≢★ i = inj₁ refl
allKeep bot-intro e ni T≢★ ()

------------------------------------------------------------------------
-- The impossible rows
------------------------------------------------------------------------

-- left `∀ᶜ`, right `gen`, source `∀⊑∀`, target `∀⊑∀`.  Example: left
-- `∀ᶜ (id X ↦ id ★)`, right `gen (∀ᶜ (id Z ↦ ？Y))`: Y occurs at the
-- position where the target puts X, the cast keeps X there, the source
-- pairs X with Z, and Y is not in the right's source, so the right's
-- source would have `★` above Z.
genAllPair : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C₀ D : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → genᵐ ν′ ⊢ ⇑ᵗ (`∀ C₀) ∼ D → zero ∈ᵗ D
  → pair Φs ⊢ A ⊑ C₀ → pair Φt ⊢ B ⊑ D → ⊥
genAllPair {C₀ = C₀} c c′ zD p₁ r₁ with ∈→at zD
genAllPair {C₀ = C₀} c c′ zD p₁ r₁ | π , y =
  at★ (at-ren (extᵗ suc) z) (unall (fresh→ c′ (zero∉⇑ (`∀ C₀)) y))
  where
  z = pair→ p₁ ↔-here (keep← c refl (pair← r₁ sole-here y))

-- left `∀ᶜ`, right an eager non-`inst` cast from `∀`, source `∀⊑∀`,
-- target `∀⊑` (X left-only): the right keeps its binder where the
-- target has `★`, unless its source is `∀X.X`
genAllOnly : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C₀ : Ty (sucℕ Δ′)} {T : Ty Δ′} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → (g : ν′ ⊢ `∀ C₀ ∼ T) → Eager g → NotInst g
  → T ≢ ★ → pair Φs ⊢ A ⊑ C₀ → zero ∈ᵗ B → only Φt ⊢ B ⊑ T
  → C₀ ≡ ＇ zero
genAllOnly c g e ni T≢★ p₁ zB r₁ with ∈→at zB
genAllOnly c g e ni T≢★ p₁ zB r₁ | π , x
    with allKeep g e ni T≢★ (pair→ p₁ ↔-here (keep← c refl x))
genAllOnly c g e ni T≢★ p₁ zB r₁ | π , x | inj₁ eq = eq
genAllOnly c g e ni T≢★ p₁ zB r₁ | π , x | inj₂ f =
  ⊥-elim (f (only⊑ r₁ only-here x))

-- left `∀ᶜ`, right `inst`, `∀⊑∀` to `∀⊑∀`: the right's binder sits
-- where X does, and `inst` sends it to `★`
instAllAll : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (sucℕ Δ)}
    {C₁′ B₁ : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ C₁ ∼ A₁ → instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B₁) → zero ∈ᵗ C₁′
  → pair Φs ⊢ C₁ ⊑ C₁′ → pair Φt ⊢ A₁ ⊑ B₁ → ⊥
instAllAll {B₁ = B₁} c₁ c₁′ z′ p₁ r₁ with ∈→at z′
instAllAll {B₁ = B₁} c₁ c₁′ z′ p₁ r₁ | π , y =
  at★ (at-ren (extᵗ suc) z) (unall (fresh← c₁′ (zero∉⇑ (`∀ B₁)) y))
  where
  z = pair→ r₁ ↔-here (keep→ c₁ refl (pair← p₁ sole-here y))

-- left `∀ᶜ`, right `inst (∀ᶜ d)`, `∀⊑` to `∀⊑∀` (Finding F3's
-- `∀instOnly` with a right body that keeps its `∀`).  Example: left
-- `∀ᶜ c₁` on `∀X.∀Z.X→Z`, right `inst (∀ᶜ d)` on `∀Y.∀W.★→Y`: the
-- target pairs X with W, so W sits at the domain, where X does; `∀ᶜ d`
-- keeps W there, but the source has `★` there, X being left-only.
instAllOP : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (sucℕ Δ)}
    {D′ : Ty (sucℕ (sucℕ Δ′))} {B₁ : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ C₁ ∼ A₁ → extᵐ (instᵐ ν′) ⊢ D′ ∼ renameᵗ (extᵗ suc) B₁
  → zero ∈ᵗ C₁ → only Φs ⊢ C₁ ⊑ `∀ (`∀ D′) → pair Φt ⊢ A₁ ⊑ B₁ → ⊥
instAllOP c₁ d z q r₁ with ∈→at z
instAllOP c₁ d z q r₁ | π , x =
  at★ (keep← d refl
        (at-ren (extᵗ suc) (pair→ r₁ ↔-here (keep→ c₁ refl x))))
    (unall (unall (only⊑ q only-here x)))

-- left `gen`, right `inst (∀ᶜ d)`, into `∀⊑∀` (Finding F3's
-- `genInstPair` with a right body that keeps its `∀`): the left's new
-- X sits where its source has `★`, and the target puts W there
genAllOP : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {B : Ty (sucℕ Δ)}
    {D′ : Ty (sucℕ (sucℕ Δ′))} {B₁ : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → genᵐ ν ⊢ ⇑ᵗ A ∼ B → extᵐ (instᵐ ν′) ⊢ D′ ∼ renameᵗ (extᵗ suc) B₁
  → zero ∈ᵗ B → Φs ⊢ A ⊑ `∀ (`∀ D′) → pair Φt ⊢ B ⊑ B₁ → ⊥
genAllOP {A = A} c d zB p r₁ with ∈→at zB
genAllOP {A = A} c d zB p r₁ | π , x =
  at★ (keep← d refl
        (at-ren (extᵗ suc) (pair→ r₁ ↔-here x)))
    (unall (unall (★⊑ (★-unren suc A (fresh→ c (zero∉⇑ A) x)) p)))

-- left and right `∀ᶜ`, source `∀⊑∀`, target `∀⊑`
crossPO : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C D : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → extᵐ ν′ ⊢ C ∼ D
  → pair Φs ⊢ A ⊑ C → zero ∈ᵗ B → only Φt ⊢ B ⊑ `∀ D → ⊥
crossPO c c′ p₁ zB r₁ with ∈→at zB
crossPO c c′ p₁ zB r₁ | π , x =
  at★ (keep→ c′ refl (pair→ p₁ ↔-here (keep← c refl x)))
    (unall (only⊑ r₁ only-here x))

-- left and right `∀ᶜ`, source `∀⊑`, target `∀⊑∀`
crossOP : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C D : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → extᵐ ν′ ⊢ C ∼ D
  → zero ∈ᵗ A → only Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ D → ⊥
crossOP c c′ zA p₁ r₁ with ∈→at zA
crossOP c c′ zA p₁ r₁ | π , x =
  at★ (keep← c′ refl (pair→ r₁ ↔-here (keep→ c refl x)))
    (unall (only⊑ p₁ only-here x))

-- left `inst`, right an eager non-`inst` cast from `∀` (`∀ᶜ`, `gen`),
-- source `∀⊑∀`: the left sends X to `★`, the right keeps its partner
instPair : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (sucℕ Δ)} {B : Ty Δ}
    {C : Ty (sucℕ Δ′)} {T : Ty Δ′} {Φs Φt : Corr Δ Δ′}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B
  → (g : ν′ ⊢ `∀ C ∼ T) → Eager g → NotInst g → T ≢ ★
  → pair Φs ⊢ A ⊑ C → Φt ⊢ B ⊑ T → ⊥
instPair {B = B} Anv zA c g e ni T≢★ p₁ r with ∈→at zA
instPair {B = B} Anv zA c g e ni T≢★ p₁ r | π , x
    with allKeep g e ni T≢★ (pair→ p₁ ↔-here x)
instPair {B = B} Anv zA c g e ni T≢★ p₁ r | π , x | inj₁ refl =
  nvVar Anv p₁
instPair {B = B} Anv zA c g e ni T≢★ p₁ r | π , x | inj₂ f =
  f (★⊑ (★-unren suc B (fresh← c (zero∉⇑ B) x)) r)
