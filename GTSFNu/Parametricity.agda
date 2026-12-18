{-# OPTIONS --prop #-}

module Parametricity where

-- File Charter:
--   * Public statements of relational parametricity for the cast
--     calculus (notes/parametricity.md), each a thin wrapper around its
--     proof under `proof/Param/`.
--   * The hypothesis `Resizing` (`Resizing.agda`) brings the relation's
--     quantifications over worlds and relations from `Prop₁` back to
--     `Prop`; it is an argument, never a postulate.
--   * `fundamental`: a term typed in a source-shaped context (every type
--     variable bound by an enclosing `Λ`: the store `liftsᵗ Δ`) is
--     related to itself (`Sem`): closed by related substitutions, at
--     names paired in the world.
--   * `parametricity`: a closed well-typed term is related to itself
--     (`ParamRelation.ℰ`) in the empty world at every stage.
--   * `parametricity-compileᴱ`: the same for every closed well-typed
--     source program compiled by `compileᴱ` (by `CompileTyping`).
--   * Free theorems: `FreeTheorems.agda`.

open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty)
open import TermCtx using (TermCtx)
open import TyStore using (store-empty)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import CastTerms using (Term; ⟨_,_,_⟩; _⊢_⦂_)
open import Resizing using (Resizing)
open import ParamWorld using (∅ʷ)
open import Elaborate using (compileᴱ)
import ParamRelation as PR
import proof.Param.Compat as Compat
import proof.Param.Fundamental as Fund
open import proof.LR.Semantic using (liftsᵗ)
open import CompileTyping using (compileᴱ-⊢)

fundamental : (res : Resizing) {Δ : ℕ} {Γ : TermCtx Δ} {M : Term Δ}
  {A : Ty Δ}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Compat.Sem res Γ M A
fundamental res = Fund.fundamental res

parametricity : (res : Resizing) {M : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → (k : ℕ) → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A M M
parametricity res = Fund.closed res

parametricity-compileᴱ : (res : Resizing) {M : GTerm 0} {A : Ty 0}
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A)
  → (k : ℕ)
  → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A (compileᴱ M⊢) (compileᴱ M⊢)
parametricity-compileᴱ res M⊢ = Fund.closed res (compileᴱ-⊢ M⊢)
