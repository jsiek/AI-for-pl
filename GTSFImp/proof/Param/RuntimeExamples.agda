{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.RuntimeExamples (res : Resizing) where

-- File Charter:
--   * The runtime terms of notes/merged-relation.md, Sections 13 and 15,
--     related to themselves in the natural world of their store
--     (`proof.Param.FundamentalRT`, `proof.Param.ConvRT`).
--   * Store `β := 𝔹` (older), `α := ℕ` (newer).  The first term reads
--     α behind an identity at β; the second seals at α and unseals at
--     β, the mixed-name conversion outside the old conversion lemma
--     (Section 15).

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
open import ParamWorld
open import ParamRelation res
open import proof.Param.Bound res using (natW; natW-bound; ρΘ)
open import proof.Param.ConvRT res using (convRT↑)
open import proof.Param.FundamentalRT res using (closedΣ)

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

conv₁ : ∀ k {V V′} → Value V → Value V′
  → 𝒱 k (natW Σ₂ k) ρΘ (＇ β ⇒ ＇ α) V V′
  → ℰ k (natW Σ₂ k) ρΘ (＇ β ⇒ ‵ `ℕ) (V ↑ c₁) (V′ ↑ c₁)
conv₁ k = convRT↑ k (⊢↑-⇒ ⊢↓-id (⊢↑-unseal α∋)) (natW-bound Σ₂ k)

conv₂ : ∀ k {W W′} → Value W → Value W′
  → 𝒱 k (natW Σ₂ k) ρΘ (＇ α ⇒ ＇ β) W W′
  → ℰ k (natW Σ₂ k) ρΘ (‵ `ℕ ⇒ ‵ `𝔹) (W ↑ c₂) (W′ ↑ c₂)
conv₂ k = convRT↑ k (⊢↑-⇒ (⊢↓-seal α∋) (⊢↑-unseal β∋)) (natW-bound Σ₂ k)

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

rel₁ : ∀ k → ℰ k (natW Σ₂ k) ρΘ (＇ β ⇒ ‵ `ℕ) term₁ term₁
rel₁ = closedΣ ⊢term₁

-- (λx:α. true ↓ seal β 𝔹) ↑ (seal α ℕ ↦↑ unseal β 𝔹)
term₂ : Term 2
term₂ = (ƛ ($ (κ𝔹 true) ↓ seal β (‵ `𝔹))) ↑ c₂

⊢term₂ : ⟨ 2 , Σ₂ , [] ⟩ ⊢ term₂ ⦂ (‵ `ℕ ⇒ ‵ `𝔹)
⊢term₂ =
  ⊢reveal (⊢↑-⇒ (⊢↓-seal α∋) (⊢↑-unseal β∋))
    (⊢ƛ (⊢conceal (⊢↓-seal β∋) (⊢$ (κ𝔹 true))))

rel₂ : ∀ k → ℰ k (natW Σ₂ k) ρΘ (‵ `ℕ ⇒ ‵ `𝔹) term₂ term₂
rel₂ = closedΣ ⊢term₂

-- Section 13: (λz. z) ↑ (seal α ℕ ↦↑ unseal α ℕ) in the store α := ℕ
Σ₁ : TyStore 1
Σ₁ = store-bind store-empty (‵ `ℕ)

term₀ : Term 1
term₀ = (ƛ (` 0)) ↑ (seal zero (‵ `ℕ) ↦↑ unseal zero (‵ `ℕ))

⊢term₀ : ⟨ 1 , Σ₁ , [] ⟩ ⊢ term₀ ⦂ (‵ `ℕ ⇒ ‵ `ℕ)
⊢term₀ =
  ⊢reveal (⊢↑-⇒ (⊢↓-seal (Z∋ refl)) (⊢↑-unseal (Z∋ refl))) (⊢ƛ (⊢` Z))

rel₀ : ∀ k → ℰ k (natW Σ₁ k) ρΘ (‵ `ℕ ⇒ ‵ `ℕ) term₀ term₀
rel₀ = closedΣ ⊢term₀
