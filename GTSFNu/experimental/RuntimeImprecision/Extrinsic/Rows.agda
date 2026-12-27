module experimental.RuntimeImprecision.Extrinsic.Rows where

-- File Charter:
--   * Tests of the extrinsic version against what the proof of the
--     guarantee asks of entries.
--   * Programs P1 and C1 of notes/step2-f2-options.md: one left name
--     whose leaf and tag differ (`p1-leaf`, `p1-tag`), a tag through two
--     right names (`c1`), and a value with another path is not related
--     (`c1-other`).
--   * No stage is spent at a type application's entry (`core`), nor at a
--     linked name's seal (`seal-in`, `seal-out`).
--   * Case 7: the source's new entry is the target's behind a tag
--     (`noH`), and the two worlds have the same tags (`tagEq`).
--   * The two correspondences of the cast lemma (`_⟪_⟫`, `case7-src`).

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Data.Product using (_,_)
open import Data.Vec using (Vec; _∷_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans;
  cong₂)

open import Types
open import TyStore using (TyStore)
open import Consistency using (Env∼; _‼_; X♯; _⊢_∼★; _↪ᵗ_; id↪ᵗ; wk↪ᵗ; _∘↪_)
import Coercion as C
import CastTerms as CT
open import CastTerms using (Term; $; _⟨_⟩)
open import Primitives using (κℕ)
open import Reduction using (bind; applyStore)
open import proof.LR.Precision
open import proof.LR.WorldProps using (∘↪-idˡ; ∘↪-idʳ)
open import proof.LR.Relation using (IsSealᴿ)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  SealedAt)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  ℕ′ : ∀ {Δ} → Ty Δ
  ℕ′ = ‵ `ℕ

  three : ∀ {Δ} → Term Δ
  three = $ (κℕ 3)

  -- the mode of X, with μ in the type
  record Seals {Δ} (μ : Env∼ Δ) (X : TyVar Δ) : Set where
    constructor seals
    field mode : μ ‼ X ≡ X♯

  -- V ⟨ X ♯ R ⟩ and V ⟨ X ! ⟩
  _⟨_♯_at_⟩ : ∀ {Δ} {μ : Env∼ Δ} → Term Δ → (X : TyVar Δ) → Ty Δ
    → Seals μ X → Term Δ
  _⟨_♯_at_⟩ {μ = μ} V X R (seals m) =
    V ⟨ C._♯_ {μ = μ} X R ⦃ m ⦄ ⟩

  _⟨_!at_⟩ : ∀ {Δ} {μ : Env∼ Δ} → Term Δ → (X : TyVar Δ)
    → μ ⊢ ＇ X ∼★ → Term Δ
  _⟨_!at_⟩ {μ = μ} V X g =
    V ⟨ C._! ⦃ ＇ X ⦄ ⦃ g ⦄ (C.id {μ = μ} (＇ X)) ⦃ nonstar-X ⦄ ⟩

------------------------------------------------------------------------
-- P1: leaf and tag of one left name
------------------------------------------------------------------------

module P1 (Σ : TyStore 1) where

  leafE tagE : Entry 1 1
  leafE = sealᴸ zero ℕ′ (clo (ι⊑★ {Φ = []} {ι = `ℕ}) closedI)
  tagE = sealᴸ zero ℕ′ (tagᴿ (sealᴿ
    (clo (ι⊑★ {Φ = []} {ι = `ℕ}) closedI) zero ★) zero)

  w : World
  w = mkWorld 1 1 (λ { zero → tagE }) 1 pid Σ

  module _ {μ : Env∼ 1} {ν₁ ν₂ ν₃ ν₄ : Env∼ 1} (m : Seals μ zero)
      (g : ν₁ ⊢ ＇ zero ∼★) (m₁ : Seals ν₂ zero) (g₁ : ν₃ ⊢ ＇ zero ∼★)
      (gℕ : ν₄ ⊢ ℕ′ ∼★) where

    3! : Term 1
    3! = three ⟨ C._! ⦃ ‵ `ℕ ⦄ ⦃ gℕ ⦄ (C.id {μ = ν₄} (‵ `ℕ)) ⦃ nonstar-ι ⦄ ⟩

    p1-leaf : ∀ d n → SealedAt d n w leafE (three ⟨ zero ♯ ℕ′ at m ⟩) 3!
    p1-leaf d n = (refl , refl) , lift (refl , refl)

    p1-tag : ∀ d n → 𝒱 d n (★⊑★ {Φ = []}) w closedI
      (three ⟨ zero ♯ ℕ′ at m ⟩ ⟨ zero !at g ⟩)
      (3! ⟨ zero ♯ ★ at m₁ ⟩ ⟨ zero !at g₁ ⟩)
    p1-tag d n = (refl , refl) , refl , (refl , refl) , lift (refl , refl)

------------------------------------------------------------------------
-- C1: a tag through two right names, β₁ (variable 1) and β₂ (variable 0)
------------------------------------------------------------------------

module C1 (Σ : TyStore 2) where

  tagE : Entry 1 2
  tagE = sealᴸ zero ℕ′
    (tagᴿ (sealᴿ (tagᴿ (sealᴿ
      (clo (ι⊑ι {Φ = []} {ι = `ℕ}) closedI) zero ℕ′) zero)
      (suc zero) ★) (suc zero))

  w : World
  w = mkWorld 1 2 (λ { zero → tagE }) 2 pid Σ

  module _ {μ ν : Env∼ 1} {ν₁ ν₂ ν₃ ν₄ : Env∼ 2} (m : Seals μ zero)
      (g : ν ⊢ ＇ zero ∼★) (m₂ : Seals ν₁ zero) (g₂ : ν₂ ⊢ ＇ zero ∼★)
      (m₁ : Seals ν₃ (suc zero)) (g₁ : ν₄ ⊢ ＇ (suc zero) ∼★) where

    left : Term 1
    left = three ⟨ zero ♯ ℕ′ at m ⟩ ⟨ zero !at g ⟩

    inner : Term 2
    inner = three ⟨ zero ♯ ℕ′ at m₂ ⟩ ⟨ zero !at g₂ ⟩

    c1 : ∀ d n → 𝒱 d n (★⊑★ {Φ = []}) w closedI left
      (inner ⟨ suc zero ♯ ★ at m₁ ⟩ ⟨ suc zero !at g₁ ⟩)
    c1 d n = (refl , refl) , refl , (refl , refl) , refl , (refl , refl) ,
      lift (κℕ 3 , refl , refl)

    -- the value that never passed through β₁
    c1-other : ∀ d n → 𝒱 d n (★⊑★ {Φ = []}) w closedI left inner → ⊥
    c1-other d n (_ , () , _)

------------------------------------------------------------------------
-- Stages at a type application's entry
------------------------------------------------------------------------

-- into the entry and out of it: the same relation at the same stage
core : ∀ d k w {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (q : Φ ⊢ A ⊑ B)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → 𝒱ᴿ d k w (clo q δ) ≡ 𝒱 d k q w δ
core d k w q = refl

------------------------------------------------------------------------
-- A linked name's seal (`Case6Var`)
------------------------------------------------------------------------

seal-in : ∀ d k w {α A B β} (D : RImp (ΔL w) (ΔR w))
    {V V′} {ν : Env∼ (storeR w)}
    {A₀ B₀} {s : ν C.⊢ A₀ ⇝ B₀}
  → IsSealᴿ (ιʷ w) β B s → SealedAt d k w (sealᴸ α A D) V V′
  → SealedAt d k w (sealᴸ α A (sealᴿ D β B)) V (V′ ⟨ s ⟩)
seal-in d k w D {V = V ⟨ c ⟩} i (is , r) = is , i , r
seal-in d k w D {V = CT.` x} i ()
seal-in d k w D {V = CT.ƛ M} i ()
seal-in d k w D {V = L CT.· M} i ()
seal-in d k w D {V = CT.Λ M} i ()
seal-in d k w D {V = CT.ν:= T ∙ L ⟨ c ⟩} i ()
seal-in d k w D {V = V CT.•} i ()
seal-in d k w D {V = $ κ} i ()
seal-in d k w D {V = L CT.⊕[ op ] M} i ()
seal-in d k w D {V = CT.blame} i ()

seal-out : ∀ d k w {α A B β} (D : RImp (ΔL w) (ΔR w))
    {V V′} {ν : Env∼ (storeR w)}
    {A₀ B₀} {s : ν C.⊢ A₀ ⇝ B₀}
  → SealedAt d k w (sealᴸ α A (sealᴿ D β B)) V (V′ ⟨ s ⟩)
  → SealedAt d k w (sealᴸ α A D) V V′
seal-out d k w D {V = V ⟨ c ⟩} (is , i , r) = is , r
seal-out d k w D {V = CT.` x} ()
seal-out d k w D {V = CT.ƛ M} ()
seal-out d k w D {V = L CT.· M} ()
seal-out d k w D {V = CT.Λ M} ()
seal-out d k w D {V = CT.ν:= T ∙ L ⟨ c ⟩} ()
seal-out d k w D {V = V CT.•} ()
seal-out d k w D {V = $ κ} ()
seal-out d k w D {V = L CT.⊕[ op ] M} ()
seal-out d k w D {V = CT.blame} ()

------------------------------------------------------------------------
-- Case 7
------------------------------------------------------------------------

-- w with the right name β only
midW : (w : World) → NewPair w → World
midW w np =
  mkWorld (ΔL w) (ΔRᴺ np)
    (λ X → renE id↪ᵗ (ρᴺ np) (tag w X))
    (suc (storeR w)) (preᴺ np) (applyStore (bind (Ar np)) (ΣR w))

noH : ∀ {w} (np : NewPair w) → NewOnly (midW w np)
noH np =
  newOnly (Aᴺ np) (tagᴿ (sealᴿ (Dᴺ np) (βᴺ np) _) (βᴺ np))
    (⊢tagᴿ (⊢sealᴿ (Dᴺ-ok np)))

tagEq : ∀ w (np : NewPair w) t X
  → newTags (midW w np) id↪ᵗ t X ≡ newTags w (ρᴺ np) t X
tagEq w np t zero = refl
tagEq w np t (suc X) =
  trans (renE-∘ wk↪ᵗ id↪ᵗ id↪ᵗ (ρᴺ np) (tag w X))
    (cong₂ (λ πL πR → renE πL πR (tag w X)) (∘↪-idʳ wk↪ᵗ) (∘↪-idˡ (ρᴺ np)))

------------------------------------------------------------------------
-- The two correspondences of the cast lemma
------------------------------------------------------------------------

-- the source's entries with the target's right types
_⟪_⟫ : ∀ {Δ Δ′ ΘL ΘR} → Interp Δ Δ′ ΘL ΘR → Vec (Entry ΘL ΘR) Δ
  → Interp Δ Δ′ ΘL ΘR
interp es Bs ⟪ es′ ⟫ = interp es′ Bs

-- they share their right types by computation
⟪⟫-δr : ∀ {Δ Δ′ ΘL ΘR} (δ : Interp Δ Δ′ ΘL ΘR) es Y
  → δr (δ ⟪ es ⟫) Y ≡ δr δ Y
⟪⟫-δr (interp es Bs) es′ Y = refl

-- case 7's source: read at `gonly Φs`, with the target's right types, in
-- which the new right variable is ＇ β
case7-src : ∀ {Δ Δ′ ΘL ΘR} {Φs : Corr Δ Δ′} {δ : Interp Δ Δ′ ΘL ΘR} {es}
    {e e′ β}
  → e ⦂ᴱ ★ → δ ⟪ es ⟫ ⊨ Φs → extPairI e′ (＇ β) δ ⟪ e ∷ es ⟫ ⊨ gonly Φs
pairs (case7-src {δ = interp es₀ Bs} ⊢e ok) (↔-gonly x) = pairs ok x
onlys (case7-src {δ = interp es₀ Bs} ⊢e ok) only-gonly-here = ⊢e
onlys (case7-src {δ = interp es₀ Bs} ⊢e ok) (only-gonly o) = onlys ok o
