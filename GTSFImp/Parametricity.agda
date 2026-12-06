{-# OPTIONS --prop #-}

module Parametricity where

-- File Charter:
--   * Public statements of relational parametricity for the cast
--     calculus (notes/parametricity.md, Section 3), each a thin wrapper
--     around its proof under `proof/Param/`.
--   * The hypothesis `Resizing` (`Resizing.agda`) brings the relation's
--     quantifications over worlds and relations from `Prop₁` back to
--     `Prop`; it is an argument, never a postulate.
--   * `parametricity`: a closed well-typed term is related to itself
--     (`ParamRelation.ℰ`) in the empty world at every stage.
--   * `parametricity-compileᴱ`: the same for every closed well-typed
--     source program compiled by `compileᴱ` (by `CompileTyping`).
--   * `free-id`: the free theorem for `∀X. X ⇒ X`.  If f [A] V returns
--     W, then W is V wrapped in zero or more inert identity wrappers at
--     A (reflexive casts and seal-free conversions, `IdWrap`);
--     `free-id-atom`: exactly V when A is atomic (a base type or `★`;
--     A is closed, so it is no type variable).  f need not be a value.
--   * `free-id-compileᴱ`: `free-id` for a compiled source program.
--   * More free theorems: `FreeTheorems.agda`.

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty; Atom; ＇_; _⇒_; `∀)
open import TyStore using (store-empty)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import CastTerms using (Term; Value; ⟨_,_,_⟩; _⊢_⦂_; _⦂∀_[_]; _·_)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Resizing using (Resizing; ∥_∥; _≐_)
open import ParamWorld using (∅ʷ; 0≼; wkTy; wkTm)
open import Elaborate using (compileᴱ)
import ParamRelation as PR
import proof.Param.Fundamental as Fund
import proof.Param.FreeTheorems as Free
open import CompileTyping using (compileᴱ-⊢)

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
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
free-id res = Free.ident res

free-id-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)
  → Atom A → Value V
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
free-id-atom res = Free.ident-atom res

free-id-compileᴱ : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F : GTerm 0} {V : Term 0} {A : Ty 0}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → Value V
  → (compileᴱ F⊢ ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W
  → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
free-id-compileᴱ res F⊢ = Free.ident res (compileᴱ-⊢ F⊢)
