{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FundamentalRT (res : Resizing) where

-- File Charter:
--   * The fundamental theorem of the parametricity relation over runtime
--     stores (notes/merged-relation.md, Section 17): a cast-calculus
--     term typed in any `⟨ Δ , Σ , Γ ⟩` is semantically typed over Σ
--     (`fundamentalΣ`), by induction on the typing derivation; seals
--     and unseals at the store's bound names are the conversion lemma
--     (`proof.Param.ConvRT`).
--   * `closedΣ`: a closed term typed in a runtime store Σ is related to
--     itself in the natural world of Σ (every name paired with itself,
--     payloads related at its binding), at every stage.
--   * `fundamental` (`proof.Param.Fundamental`) is the case of a store
--     of lifts, where `Bound` holds vacuously (`Bound-lifts`).

open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

open import Types
open import TyStore using (TyStore)
open import Consistency using (id↪ᵗ)
open import CastTerms
open import TermCtx using (TermCtx)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (ℰ-cong)
open import proof.Param.Bound res using (natW; natW-paired; natW-bound;
  ρΘ)
open import proof.Param.CompatRT res
open import proof.LR.Semantic using (close)
open import proof.LR.CompatSubst using (subst-id)
open import proof.TermRename using (renameᵗᵐ-id)

private
  variable
    Δ : ℕ

fundamentalΣ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → SemΣ Σ Γ M A
fundamentalΣ (⊢` x∈) = compatΣ-var x∈
fundamentalΣ (⊢ƛ {M = N} d) = compatΣ-ƛ {N = N} (fundamentalΣ d)
fundamentalΣ (⊢· {L = L} {M} d e) =
  compatΣ-· {L = L} {M = M} (fundamentalΣ d) (fundamentalΣ e)
fundamentalΣ (⊢Λ {M = V} v d) = compatΣ-Λ {V = V} v (fundamentalΣ d)
fundamentalΣ (⊢• {L = L} d) = compatΣ-• {L = L} (fundamentalΣ d)
fundamentalΣ (⊢$ κ) = compatΣ-$ κ
fundamentalΣ (⊢⊕ {L = L} {M} op d e) =
  compatΣ-⊕ {L = L} {M = M} op (fundamentalΣ d) (fundamentalΣ e)
fundamentalΣ (⊢⟨⟩ {M = M} d c) = compatΣ-⟨⟩ {M = M} (fundamentalΣ d) c
fundamentalΣ (⊢reveal {M = M} x d) = compatΣ-↑ {M = M} x (fundamentalΣ d)
fundamentalΣ (⊢conceal {M = M} x d) = compatΣ-↓ {M = M} x (fundamentalΣ d)
fundamentalΣ ⊢blame = compatΣ-blame

close-id : (M : Term Δ) → close id↪ᵗ `_ M ≡ M
close-id M = trans (subst-id `_ (λ x → refl) (renameᵗᵐ id↪ᵗ M)) (renameᵗᵐ-id M)

closedΣ : ∀ {Σ : TyStore Δ} {M A} → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → ∀ k → ℰ k (natW Σ k) ρΘ A M M
closedΣ {Σ = Σ} {M} d k =
  ℰ-cong refl (close-id M) (close-id M)
    (fundamentalΣ d k (natW Σ k) id↪ᵗ id↪ᵗ `_ `_ (natW-paired Σ k)
      (natW-bound Σ k) (λ ()))
