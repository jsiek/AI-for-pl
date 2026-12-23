{-# OPTIONS --prop #-}

module FreeTheorems where

-- File Charter:
--   * Public free theorems of closed terms (notes/parametricity.md,
--     Section 9), each a thin wrapper around its proof in
--     `proof.Param.FreeTheorems`.  The identity is in
--     `Parametricity.agda` (`free-id`).
--   * A type application is the elaborator's binder
--     `tyApp F B A = να:=A. F α ⟨c⟩`.  Every theorem holds for every
--     type A and every value argument, and is exact: no wrappers.
--   * `free-choice` (`∀X. X ⇒ X ⇒ X`): the result is one of the two
--     arguments.
--   * `free-const` (`∀X. X ⇒ ι`): at any two types and any two
--     arguments, both runs return one constant of base type ι.
--   * `free-empty` (`∀X. X`): no type application returns a value.
--   * `free-iter-id` (`∀X. (X ⇒ X) ⇒ X ⇒ X`): at the identity and z, the
--     result is z.
--   * `free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`): the result is a under zero or more
--     reflexive proxies of type A ⇝ A (`IdWrap`: coercions built from
--     `id` at atoms, `↦` and `∀ᶜ`).  It is not exact: at A = ℕ ⇒ ℕ the
--     generated coercions wrap a in `id ↦ id` twice.
--   * `free-comp` (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`): if the type application
--     to f and a returns W, then `f · a` returns some W′, and W, W′ are
--     related at B at every stage.  `free-comp-base`: at a base type ι,
--     W and W′ are one constant.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty; Base; ＇_; ‵_; _⇒_; `∀; ⇑ᵗ)
open import TyStore using (store-empty)
open import Primitives using (Const; constTy)
open import CastTerms
  using (Term; Value; ⟨_,_,_⟩; _⊢_⦂_; _·_; ƛ_; `_; $)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Resizing using (Resizing; _≐_; _∨_; _∧_; ∥_∥; ∃ₚ-syntax)
open import ParamWorld using (World; wkTm; wkTy; 0≼)
import ParamRelation as PR
open import Elaborate using (tyApp)
open import proof.ReflexiveProxy using (IdWrap)
import proof.Param.FreeTheorems as Free

free-choice : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero ⇒ ＇ zero)
  → Value a → Value b
  → tyApp F (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A · a · b —↠[ χs ] W
  → Value W
  → W ≐ wkTm (0≼ m) a ∨ W ≐ wkTm (0≼ m) b
free-choice res d va vb = Free.choice res d va vb

free-const : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a a′ : Term 0} {A A′ : Ty 0} {ι : Base}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ‵ ι)
  → Value a → Value a′
  → tyApp F (＇ zero ⇒ ‵ ι) A · a —↠[ χs ] W → Value W
  → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
      (∥ tyApp F (＇ zero ⇒ ‵ ι) A′ · a′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ κ ∈ Const ]
           (W ≐ $ κ ∧ W′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι))
free-const res d va va′ = Free.const res d va va′

free-empty : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero)
  → tyApp F (＇ zero) A —↠[ χs ] W → Value W → ⊥
free-empty res d = Free.empty res d

free-iter-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F z : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩
      ⊢ F ⦂ `∀ ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero)
  → Value z
  → tyApp F ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero) A · (ƛ (` 0)) · z
      —↠[ χs ] W
  → Value W
  → W ≐ wkTm (0≼ m) z
free-iter-id res d vz = Free.iter res d vz

free-k : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A B : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩
      ⊢ F ⦂ `∀ (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero))
  → Value a → Value b
  → tyApp (tyApp F (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero)) A)
      (⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A) B · a · b —↠[ χs ] W
  → Value W
  → ∥ IdWrap (wkTy (0≼ m) A) (wkTm (0≼ m) a) W ∥
free-k res d va vb = Free.k res d va vb

free-comp : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F f a : Term 0} {A B : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩
      ⊢ F ⦂ `∀ (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero))
  → ⟨ 0 , store-empty , [] ⟩ ⊢ f ⦂ (A ⇒ B)
  → ⟨ 0 , store-empty , [] ⟩ ⊢ a ⦂ A
  → Value f → Value a
  → tyApp (tyApp F (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero)) A)
      ((⇑ᵗ A ⇒ ＇ zero) ⇒ ⇑ᵗ A ⇒ ＇ zero) B · f · a —↠[ χs ] W
  → Value W
  → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
      (∥ f · a —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ (∀ j → ∃ₚ[ w ∈ World j m n ] PR.𝒱 res j w (PR.∅ᴵ res) B W W′))
free-comp res dF df da vf va = Free.comp res dF df da vf va

free-comp-base : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F f a : Term 0} {A : Ty 0} {ι : Base}
  → ⟨ 0 , store-empty , [] ⟩
      ⊢ F ⦂ `∀ (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero))
  → ⟨ 0 , store-empty , [] ⟩ ⊢ f ⦂ (A ⇒ ‵ ι)
  → ⟨ 0 , store-empty , [] ⟩ ⊢ a ⦂ A
  → Value f → Value a
  → tyApp (tyApp F (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero)) A)
      ((⇑ᵗ A ⇒ ＇ zero) ⇒ ⇑ᵗ A ⇒ ＇ zero) (‵ ι) · f · a —↠[ χs ] W
  → Value W
  → ∃ₚ[ n ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n ] ∃ₚ[ W′ ∈ Term n ]
      (∥ f · a —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ κ ∈ Const ]
           (W ≐ $ κ ∧ W′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι))
free-comp-base res dF df da vf va = Free.comp-base res dF df da vf va
