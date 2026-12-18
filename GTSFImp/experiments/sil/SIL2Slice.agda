{-# OPTIONS --prop #-}

module experiments.sil.SIL2Slice where

-- File Charter:
--   * An experiment (notes/sil-experiment.md): the expression closure of
--     `SIL1Relation` in Step-Indexed Logic version 2 (`sil2/`), and one
--     proof in its logic (blame is related to anything), for comparing
--     the two versions.
--   * Terms, counted runs and the value relation's formula are
--     parameters; worlds are left out.
--   * Under `--safe` the library's REWRITE rules are gone, so the proof
--     rewrites the unfolded fixpoint by hand (`let-⊎ᵒ`, `let-pureᵒ`).

open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import StepIndexedLogic2

module Slice (Term : Set) (Value : Term → Set) (blame : Term)
  (_—→^_⟶_ : Term → ℕ → Term → Set) (runs : Term → Setⁱ)
  (none : ∀ {M} → M —→^ zero ⟶ M)
  where

  data Query : Set where
    q𝒱 qℰ : Term → Term → Query

  Pre : Set₁
  Pre = Setᵒ (Query ∷ []) (Later ∷ [])

  ask : Query → Pre
  ask q = ▷ᵒ (q ∈ zeroᵒ)

  ▷ⁿ : ℕ → Pre → Pre
  ▷ⁿ zero P = P
  ▷ⁿ (suc k) P = ▷ᵒ (▷ⁿ k P)

  -- `≺`: the left runs on, blames, or reaches a value in k counted
  -- steps, the right a related value (no `Maybe` needed: v2's ∃ does
  -- not ask for an inhabitant)
  ℰᵍ : (Term → Term → Pre) → Term → Term → Pre
  ℰᵍ 𝒲 M M′ =
    runs M ⁱ
    ⊎ᵒ (Σ[ k ∈ ℕ ] (M —→^ k ⟶ blame)) ᵒ
    ⊎ᵒ ∃ᵒ λ ((k , V , V′) : ℕ × Term × Term) →
         ((M —→^ k ⟶ V) × Value V × Value V′) ᵒ ×ᵒ ▷ⁿ k (𝒲 V V′)

  module Relation (pre𝒱 : Term → Term → Pre) where

    body : Query → Pre
    body (q𝒱 V V′) = pre𝒱 V V′
    body (qℰ M M′) = ℰᵍ (λ V V′ → ask (q𝒱 V V′)) M M′

    ℰ : Term → Term → Setᵏ
    ℰ M M′ = μᵒ body (qℰ M M′)

    -- `subst` for a family of propositions
    substₚ : ∀ {A : Set₁} (P : A → Prop) {x y : A} → x ≡ y → P x → P y
    substₚ P refl p = p

    ℰ-blame : ∀ {𝒫} M′ → 𝒫 ⊢ᵒ ℰ blame M′
    ℰ-blame {𝒫} M′ =
      foldᵒ body (qℰ blame M′)
        (substₚ (𝒫 ⊢ᵒ_) (sym let-⊎ᵒ)
          (inj₂ᵒ (substₚ (𝒫 ⊢ᵒ_) (sym let-⊎ᵒ)
            (inj₁ᵒ (substₚ (𝒫 ⊢ᵒ_) (sym let-pureᵒ)
              (pureᵒI (zero , none)))))))
