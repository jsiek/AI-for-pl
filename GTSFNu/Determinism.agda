module Determinism where

-- File Charter:
--   * Determinism of store-changing reduction (`Reduction`): a term's
--     step is unique, with its store change; two runs of a term to
--     values agree; no term runs both to a value and to blame.
--   * Results over different store sizes are compared as dependent
--     pairs, so no heterogeneous equality is needed.
--   * States the theorems explicitly and delegates their proofs to
--     `proof.Reduction.Determinism`.

open import Data.Empty using (⊥)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import CastTerms using (Term; Value; blame)
open import Reduction using (StoreChange; StoreChanges; _—→[_]_;
  _—↠[_]_)
import proof.Reduction.Determinism as P

det : ∀ {Δ Δ₁ Δ₂} {M : Term Δ}
    {χ₁ : StoreChange Δ Δ₁} {N₁ : Term Δ₁}
    {χ₂ : StoreChange Δ Δ₂} {N₂ : Term Δ₂}
  → M —→[ χ₁ ] N₁ → M —→[ χ₂ ] N₂
  → _≡_ {A = Σ[ Δ′ ∈ TyCtx ] (StoreChange Δ Δ′ × Term Δ′)}
      (Δ₁ , χ₁ , N₁) (Δ₂ , χ₂ , N₂)
det = P.det

det-↠-value : ∀ {Δ Δ₁ Δ₂} {M : Term Δ}
    {χs₁ : StoreChanges Δ Δ₁} {V₁ : Term Δ₁}
    {χs₂ : StoreChanges Δ Δ₂} {V₂ : Term Δ₂}
  → M —↠[ χs₁ ] V₁ → Value V₁ → M —↠[ χs₂ ] V₂ → Value V₂
  → _≡_ {A = Σ[ Δ′ ∈ TyCtx ] (StoreChanges Δ Δ′ × Term Δ′)}
      (Δ₁ , χs₁ , V₁) (Δ₂ , χs₂ , V₂)
det-↠-value = P.det-↠-value

↠-value-blame : ∀ {Δ Δ₁ Δ₂} {M : Term Δ}
    {χs₁ : StoreChanges Δ Δ₁} {V : Term Δ₁} {χs₂ : StoreChanges Δ Δ₂}
  → M —↠[ χs₁ ] V → Value V → M —↠[ χs₂ ] blame → ⊥
↠-value-blame = P.↠-value-blame
