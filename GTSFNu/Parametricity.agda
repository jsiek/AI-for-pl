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
--   * `free-id`: the free theorem for `∀X. X ⇒ X`, exact.  If the type
--     application of F at A (the elaborator's binder `tyApp`), applied
--     to a value V, returns W, then W is V, for every type A and every
--     value V; `free-id-compileᴱ`: the same for a compiled source
--     program.
--   * More free theorems: `FreeTheorems.agda`.

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty; ＇_; _⇒_; `∀)
open import TermCtx using (TermCtx)
open import TyStore using (store-empty)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import CastTerms using (Term; Value; ⟨_,_,_⟩; _⊢_⦂_; _·_)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Resizing using (Resizing; _≐_)
open import ParamWorld using (∅ʷ; wkTm; 0≼)
open import Elaborate using (compileᴱ; tyApp)
import ParamRelation as PR
import proof.Param.Compat as Compat
import proof.Param.Fundamental as Fund
import proof.Param.FreeTheorems as Free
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

free-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)
  → Value V
  → tyApp F (＇ zero ⇒ ＇ zero) A · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
free-id res d v = Free.ident res d v

free-id-compileᴱ : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F : GTerm 0} {V : Term 0} {A : Ty 0}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → Value V
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · V —↠[ χs ] W
  → Value W
  → W ≐ wkTm (0≼ m) V
free-id-compileᴱ res F⊢ v = Free.ident res (compileᴱ-⊢ F⊢) v
