module proof.LR.RuntimeExamples where

-- File Charter:
--   * The runtime conversions of notes/merged-relation.md, Sections 15
--     and 16.1, in the graduality relation's runtime world of their
--     store (`proof.LR.WorldRT`, `proof.LR.ConvRT`), in both directions
--     and at every stage.
--   * Store `β := 𝔹` (older), `α := ℕ` (newer).  The first conversion
--     reads α behind an identity at β (the old conversion lemma needed
--     freshness of α for β's leaf, which fails); the second seals at α
--     and unseals at β, a mixed-name conversion the old lemma does not
--     cover (Section 15).

open import Data.Fin using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import TyStore
open import Conversion
open import CastTerms using (Value; _↑_)
open import proof.LR.Precision using (reflᵖ)
open import proof.LR.Relation using (𝒱; ℰ)
open import proof.LR.WorldRT using (natW; δΣ; natBound)
open import proof.LR.ConvRT using (convRT↑)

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
