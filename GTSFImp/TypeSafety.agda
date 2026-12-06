module TypeSafety where

-- File Charter:
--   * Type safety of the GTSFImp cast calculus: progress for closed
--     well-typed terms, and preservation for one step and for many
--     steps of store-changing reduction (`Reduction`).
--   * States the theorems explicitly and delegates their proofs to
--     `proof.TypeSafety.Progress` and `proof.TypeSafety.Preservation`.

open import Data.List using ([])
open import Data.Product using (Σ-syntax; ∃-syntax)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import TyStore using (TyStore)
open import CastTerms using (Term; Value; blame; _⊢_⦂_; ⟨_,_,_⟩)
open import Reduction using (StoreChange; StoreChanges; _—→[_]_;
  _—↠[_]_; applyStore; applyTy; applyStores; applyTys)
import proof.TypeSafety.Progress as P-Pr
import proof.TypeSafety.Preservation as P-Pres

-- a closed well-typed term is a value, steps, or is blame
progress : ∀ {Δ} {Σ : TyStore Δ} {M : Term Δ} {A : Ty Δ}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → Value M
    ⊎ (∃[ Δ′ ] Σ[ χ ∈ StoreChange Δ Δ′ ] ∃[ N ] (M —→[ χ ] N))
    ⊎ (M ≡ blame)
progress = P-Pr.progress-⊎

-- a step preserves typing, in the store and at the type it changes to
preservation : ∀ {Δ Δ′} {Σ : TyStore Δ} {M : Term Δ}
    {N : Term Δ′} {A} {χ : StoreChange Δ Δ′}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —→[ χ ] N
  → ⟨ Δ′ , χ ▷ˢ Σ , [] ⟩ ⊢ N ⦂ χ ▷ᵗ A
preservation = P-Pres.preservation

multi-preservation : ∀ {Δ Δ′} {Σ : TyStore Δ} {M : Term Δ}
    {N : Term Δ′} {A} {χs : StoreChanges Δ Δ′}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —↠[ χs ] N
  → ⟨ Δ′ , χs ▶ˢ Σ , [] ⟩ ⊢ N ⦂ χs ▶ᵗ A
multi-preservation = P-Pres.multi-preservation
