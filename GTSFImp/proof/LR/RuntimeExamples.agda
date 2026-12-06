module proof.LR.RuntimeExamples where

-- File Charter:
--   * The runtime terms of notes/merged-relation.md, Sections 13, 15
--     and 16.1, in the graduality relation's runtime world of their
--     store (`proof.LR.WorldRT`, `proof.LR.ConvRT`), in both directions
--     and at every stage: the conversions of any related values
--     (`conv₁`, `conv₂`), and closed terms with those conversions,
--     related to themselves by the fundamental theorem over runtime
--     typing (`rel₁`, `rel₂`, and `rel₀` of Section 13;
--     `proof.LR.FundamentalRT`).
--   * Store `β := 𝔹` (older), `α := ℕ` (newer).  The first conversion
--     reads α behind an identity at β (the old conversion lemma needed
--     freshness of α for β's leaf, which fails); the second seals at α
--     and unseals at β, a mixed-name conversion the old lemma does not
--     cover (Section 15).

open import Data.Bool using (true)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([])
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import TyStore
open import Conversion
open import Primitives using (κℕ; κ𝔹)
open import CastTerms
open import TermCtx using (Z)
open import proof.LR.Precision using (reflᵖ)
open import proof.LR.Relation using (𝒱; ℰ)
open import proof.LR.WorldRT using (natW; δΣ; natBound)
open import proof.LR.ConvRT using (convRT↑)
open import proof.LR.FundamentalRT using (e-var; e-ƛ; e-$; e-↑; e-↓;
  closedRT)

-- β := 𝔹, then α := ℕ
Σ₂ : TyStore 2
Σ₂ = store-bind (store-bind store-empty (‵ `𝔹)) (‵ `ℕ)

α β : Fin 2
α = zero
β = suc zero

α∋ : Σ₂ ∋ α ⦂ ‵ `ℕ
α∋ = Z∋ refl

β∋ : Σ₂ ∋ β ⦂ ‵ `𝔹
β∋ = S-bind∋ (Z∋ refl) refl

------------------------------------------------------------------------
-- The conversions, for any related values
------------------------------------------------------------------------

-- V ↑ (id↓ (＇β) ↦↑ unseal α ℕ)  :  β ⇒ ℕ
c₁ : Conv↑ 2 (＇ β ⇒ ＇ α) (＇ β ⇒ ‵ `ℕ)
c₁ = id↓ (＇ β) ↦↑ unseal α (‵ `ℕ)

-- W ↑ (seal α ℕ ↦↑ unseal β 𝔹)  :  ℕ ⇒ 𝔹
c₂ : Conv↑ 2 (＇ α ⇒ ＇ β) (‵ `ℕ ⇒ ‵ `𝔹)
c₂ = seal α (‵ `ℕ) ↦↑ unseal β (‵ `𝔹)

conv₁ : ∀ d n {V V′} → Value V → Value V′
  → 𝒱 d n (reflᵖ (＇ β ⇒ ＇ α)) (natW Σ₂) (δΣ Σ₂) V V′
  → ℰ d n (reflᵖ (＇ β ⇒ ‵ `ℕ)) (natW Σ₂) (δΣ Σ₂) (V ↑ c₁) (V′ ↑ c₁)
conv₁ d n = convRT↑ d n (⊢↑-⇒ ⊢↓-id (⊢↑-unseal α∋)) (natBound Σ₂)

conv₂ : ∀ d n {W W′} → Value W → Value W′
  → 𝒱 d n (reflᵖ (＇ α ⇒ ＇ β)) (natW Σ₂) (δΣ Σ₂) W W′
  → ℰ d n (reflᵖ (‵ `ℕ ⇒ ‵ `𝔹)) (natW Σ₂) (δΣ Σ₂) (W ↑ c₂) (W′ ↑ c₂)
conv₂ d n = convRT↑ d n (⊢↑-⇒ (⊢↓-seal α∋) (⊢↑-unseal β∋)) (natBound Σ₂)

------------------------------------------------------------------------
-- Closed runtime terms, related to themselves
------------------------------------------------------------------------

-- (λx:β. 3 ↓ seal α ℕ) ↑ (id↓ (＇β) ↦↑ unseal α ℕ)
term₁ : Term 2
term₁ = (ƛ ($ (κℕ 3) ↓ seal α (‵ `ℕ))) ↑ c₁

⊢term₁ : ⟨ 2 , Σ₂ , [] ⟩ ⊢ term₁ ⦂ (＇ β ⇒ ‵ `ℕ)
⊢term₁ =
  ⊢reveal (⊢↑-⇒ ⊢↓-id (⊢↑-unseal α∋))
    (⊢ƛ (⊢conceal (⊢↓-seal α∋) (⊢$ (κℕ 3))))

rel₁ : ∀ d n → ℰ d n (reflᵖ (＇ β ⇒ ‵ `ℕ)) (natW Σ₂) (δΣ Σ₂) term₁ term₁
rel₁ = closedRT (e-↑ (e-ƛ (e-↓ e-$))) ⊢term₁

-- (λx:α. true ↓ seal β 𝔹) ↑ (seal α ℕ ↦↑ unseal β 𝔹)
term₂ : Term 2
term₂ = (ƛ ($ (κ𝔹 true) ↓ seal β (‵ `𝔹))) ↑ c₂

⊢term₂ : ⟨ 2 , Σ₂ , [] ⟩ ⊢ term₂ ⦂ (‵ `ℕ ⇒ ‵ `𝔹)
⊢term₂ =
  ⊢reveal (⊢↑-⇒ (⊢↓-seal α∋) (⊢↑-unseal β∋))
    (⊢ƛ (⊢conceal (⊢↓-seal β∋) (⊢$ (κ𝔹 true))))

rel₂ : ∀ d n → ℰ d n (reflᵖ (‵ `ℕ ⇒ ‵ `𝔹)) (natW Σ₂) (δΣ Σ₂) term₂ term₂
rel₂ = closedRT (e-↑ (e-ƛ (e-↓ e-$))) ⊢term₂

-- Section 13: (λz. z) ↑ (seal α ℕ ↦↑ unseal α ℕ) in the store α := ℕ
Σ₁ : TyStore 1
Σ₁ = store-bind store-empty (‵ `ℕ)

term₀ : Term 1
term₀ = (ƛ (` 0)) ↑ (seal zero (‵ `ℕ) ↦↑ unseal zero (‵ `ℕ))

⊢term₀ : ⟨ 1 , Σ₁ , [] ⟩ ⊢ term₀ ⦂ (‵ `ℕ ⇒ ‵ `ℕ)
⊢term₀ =
  ⊢reveal (⊢↑-⇒ (⊢↓-seal (Z∋ refl)) (⊢↑-unseal (Z∋ refl))) (⊢ƛ (⊢` Z))

rel₀ : ∀ d n → ℰ d n (reflᵖ (‵ `ℕ ⇒ ‵ `ℕ)) (natW Σ₁) (δΣ Σ₁) term₀ term₀
rel₀ = closedRT (e-↑ (e-ƛ e-var)) ⊢term₀
