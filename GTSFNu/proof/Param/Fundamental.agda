{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Fundamental (res : Resizing) where

-- File Charter:
--   * The fundamental theorem of the parametricity relation
--     (notes/parametricity.md, Section 6): a cast-calculus term typed in
--     a source-shaped context (every type variable bound by an
--     enclosing `Λ`, `liftsᵗ Δ`) is semantically typed (`Sem`), by
--     induction on the typing derivation with the compatibility lemmas.
--     `V •` does not occur in such a term: it needs a bound variable.
--   * `closed`: a closed well-typed term is related to itself in the
--     empty world, at every stage.

open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import CastTerms
open import TermCtx using (TermCtx)
open import TyStore using (store-empty)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (ℰ-cong)
open import proof.Param.Compat res
open import proof.Param.CastLemma res using (cast-lemma)
open import proof.Param.CompatCast res using (compat-⟨⟩; compat-ν; compat-Λ)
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
fundamental (⊢ν {A = A} {L = L} d c refl s) =
  compat-ν {A = A} (cast-lemma s) {L = L} (fundamental d)
fundamental (⊢$ κ) = compat-$ κ
fundamental (⊢⊕ {L = L} {M} op d e) =
  compat-⊕ {L = L} {M = M} op (fundamental d) (fundamental e)
fundamental (⊢⟨⟩ {M = M} d c s) = compat-⟨⟩ {M = M} (fundamental d) s
fundamental ⊢blame = compat-blame

closed : ∀ {M A} → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → ∀ k → ℰ k ∅ʷ ∅ᴵ A M M
closed {M} d k =
  ℰ-cong refl (close₀ M) (close₀ M)
    (fundamental d k ∅ʷ _ _ `_ `_ (paired λ ()) (λ ()))
