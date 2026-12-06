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
--   * `free-id`: the free theorem for `∀X. X ⇒ X`.  If f [A] V returns
--     W, then W is V wrapped in zero or more inert identity wrappers at
--     A (reflexive casts and seal-free conversions, `IdWrap`);
--     `free-id-atom`: exactly V when A is atomic (a base type or `★`;
--     A is closed, so it is no type variable).

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty; Atom; ＇_; _⇒_; `∀)
open import TyStore using (store-empty)
open import CastTerms using (Term; Value; ⟨_,_,_⟩; _⊢_⦂_; _⦂∀_[_]; _·_)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Resizing using (Resizing; ∥_∥; _≐_)
open import ParamWorld using (∅ʷ; 0≼; wkTy; wkTm)
import ParamRelation as PR
import proof.Param.Fundamental as Fund
import proof.Param.FreeId as Free

parametricity : (res : Resizing) {M : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → (k : ℕ) → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A M M
parametricity res = Fund.closed res

free-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero) → Value F
  → Value V
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
free-id res = Free.free-id res

free-id-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero) → Value F
  → Atom A → Value V
  → (F ⦂∀ (＇ zero ⇒ ＇ zero) [ A ]) · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
free-id-atom res = Free.free-id-atom res
