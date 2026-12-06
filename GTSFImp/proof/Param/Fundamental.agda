{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Fundamental (res : Resizing) where

-- File Charter:
--   * The fundamental theorem of the parametricity relation
--     (notes/parametricity.md, Section 3): a cast-calculus term typed in
--     a source-shaped context (every type variable bound by an
--     enclosing `Λ`, `liftsᵗ Δ`) is semantically typed (`Sem`), by
--     induction on the typing derivation with the compatibility lemmas.
--   * `closed`: a closed well-typed term is related to itself in the
--     empty world, at every stage.

open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import CastTerms
open import TermCtx using (TermCtx)
open import TyStore using (store-empty)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (ℰ-cong)
open import proof.Param.Compat res
open import proof.Param.CompatTyAbs res using (compat-Λ)
open import proof.Param.CompatTyApp res using (compat-•)
open import proof.Param.CompatConv res using (sealFree↑; sealFree↓;
  compat-↑; compat-↓)
open import proof.Param.CompatCast res using (compat-⟨⟩)
open import proof.Param.Closure res using (SF↑-eq; SF↓-eq)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.LR.Guarantee using (close₀)

private
  variable
    Δ : ℕ

fundamental : ∀ {Γ : TermCtx Δ} {M A}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Sem Γ M A
fundamental (⊢` x∈) = compat-var x∈
fundamental (⊢ƛ {M = N} d) = compat-ƛ {N = N} (fundamental d)
fundamental (⊢· {L = L} {M} d e) =
  compat-· {L = L} {M = M} (fundamental d) (fundamental e)
fundamental (⊢Λ {M = V} v d) = compat-Λ {V = V} v (fundamental d)
fundamental (⊢• {L = L} d) = compat-• {L = L} (fundamental d)
fundamental (⊢$ κ) = compat-$ κ
fundamental (⊢⊕ {L = L} {M} op d e) =
  compat-⊕ {L = L} {M = M} op (fundamental d) (fundamental e)
fundamental (⊢⟨⟩ {M = M} d c) = compat-⟨⟩ {M = M} (fundamental d) c
fundamental {Δ = Δ} (⊢reveal {M = M} x d) with SF↑-eq (sealFree↑ Δ x)
fundamental {Δ = Δ} (⊢reveal {M = M} x d) | refl =
  compat-↑ {M = M} (sealFree↑ Δ x) (fundamental d)
fundamental {Δ = Δ} (⊢conceal {M = M} x d) with SF↓-eq (sealFree↓ Δ x)
fundamental {Δ = Δ} (⊢conceal {M = M} x d) | refl =
  compat-↓ {M = M} (sealFree↓ Δ x) (fundamental d)
fundamental ⊢blame = compat-blame

closed : ∀ {M A} → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → ∀ k → ℰ k ∅ʷ ∅ᴵ A M M
closed {M} d k =
  ℰ-cong refl (close₀ M) (close₀ M)
    (fundamental d k ∅ʷ _ _ `_ `_ (paired λ ()) (λ ()))
