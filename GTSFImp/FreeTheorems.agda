{-# OPTIONS --prop #-}

module FreeTheorems where

-- File Charter:
--   * Public statements of classic free theorems (Wadler, "Theorems
--     for free!") for closed well-typed cast-calculus terms, each a
--     thin wrapper around `proof.Param.FreeTheorems`, which derives
--     them from the fundamental theorem (`Parametricity.parametricity`)
--     with the relation chosen as on paper.
--   * "Returns" means: if the run reaches a value.  Blame and
--     divergence are allowed outcomes, so no theorem says a run
--     returns, only what it returns if it does.
--   * Results are exact at atomic types (base types and `★`) and hold
--     up to inert identity wrappers elsewhere (`IdWrap`: reflexive casts
--     and seal-free conversions, notes/parametricity.md, Section 2).
--   * A run may allocate type variables, so a result `W` lives in a
--     larger store `m`; closed terms and types are weakened into it
--     (`wkTm (0≼ m)`, `wkTy (0≼ m)`).
--   * The relational forms (`…-rel`) take any relation `P` between
--     closed terms and relate a program at `A` to the same program at
--     `A′`; the others are their instances.
--   * Each theorem takes `Resizing` (`Resizing.agda`) as a hypothesis.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (Ty; Base; Atom; ＇_; ‵_; _⇒_; `∀; ⇑ᵗ)
open import Primitives using (Const; constTy)
open import TyStore using (store-empty)
open import CastTerms
  using (Term; Value; Ctx; ⟨_,_,_⟩; _⊢_⦂_; _⦂∀_[_]; _·_; ƛ_; `_; $)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Resizing using (Resizing; ∥_∥; _≐_; _∧_; _∨_; ∃ₚ-syntax)
open import ParamWorld using (0≼; wkTy; wkTm)
import ParamRelation as PR
import proof.Param.FreeTheorems as Free

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

------------------------------------------------------------------------
-- ∀X. X ⇒ X ⇒ X: the result is one of the arguments
------------------------------------------------------------------------

X⇒X⇒X : Ty 1
X⇒X⇒X = ＇ zero ⇒ ＇ zero ⇒ ＇ zero

-- If f [A] a b returns W, then f [A′] a′ b′ returns some W′, and W, W′
-- are, up to identity wrappers, closed values V, V′ with P V V′.
free-choice-rel : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b a′ b′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X
  → Value a → Value b → Value a′ → Value b′ → P a a′ → P b b′
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ W′ ∈ Term m′ ]
      (∥ (F ⦂∀ X⇒X⇒X [ A′ ]) · a′ · b′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
           (P V V′
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m′) A′) (wkTm (0≼ m′) V′) W′ ∥))
free-choice-rel res = Free.choice-rel res

-- at atomic A and A′, exactly
free-choice-rel-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b a′ b′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Atom A → Atom A′
  → Value a → Value b → Value a′ → Value b′ → P a a′ → P b b′
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ W′ ∈ Term m′ ]
      (∥ (F ⦂∀ X⇒X⇒X [ A′ ]) · a′ · b′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
           (P V V′ ∧ W ≐ wkTm (0≼ m) V ∧ W′ ≐ wkTm (0≼ m′) V′))
free-choice-rel-atom res = Free.choice-rel-atom res

-- f [A] a b returns a or b, up to identity wrappers
free-choice : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Value a → Value b
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) a) W ∥
    ∨ ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) b) W ∥
free-choice res = Free.choice res

-- at an atomic A, exactly a or b
free-choice-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ X⇒X⇒X → Atom A → Value a → Value b
  → (F ⦂∀ X⇒X⇒X [ A ]) · a · b —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) a ∨ W ≐ wkTm (0≼ m) b
free-choice-atom res = Free.choice-atom res

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X: the result is the first argument
------------------------------------------------------------------------

-- the body of ∀X. ∀Y. X ⇒ Y ⇒ X, and the body of its instance at A
KBody : Ty 2
KBody = ＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero

KInst : Ty 0 → Ty 1
KInst A = ⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A

-- If k [A] [B] a b returns W, then k [A′] [B′] a′ b′ returns some W′,
-- and W, W′ are, up to identity wrappers, values V, V′ with P V V′;
-- Q relates the second arguments and is never inspected.
free-k-rel : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b a′ b′ : Term 0} {A A′ B B′ : Ty 0}
  (P Q : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody)
  → Value a → Value b → Value a′ → Value b′ → P a a′ → Q b b′
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ W′ ∈ Term m′ ]
      (∥ ((F ⦂∀ `∀ KBody [ A′ ]) ⦂∀ KInst A′ [ B′ ]) · a′ · b′
           —↠[ χs′ ] W′ ∥
       ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
           (P V V′
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m′) A′) (wkTm (0≼ m′) V′) W′ ∥))
free-k-rel res = Free.k-rel res

-- k [A] [B] a b returns a, up to identity wrappers
free-k : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A B : Ty 0}
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody) → Value a → Value b
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) a) W ∥
free-k res = Free.k-first res

-- at an atomic A, exactly a
free-k-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A B : Ty 0}
  → ∅ ⊢ F ⦂ `∀ (`∀ KBody) → Atom A → Value a → Value b
  → ((F ⦂∀ `∀ KBody [ A ]) ⦂∀ KInst A [ B ]) · a · b —↠[ χs ] W
  → Value W
  → W ≐ wkTm (0≼ m) a
free-k-atom res = Free.k-first-atom res

------------------------------------------------------------------------
-- ∀X. X ⇒ ι: a constant function
------------------------------------------------------------------------

-- If f [A] a returns W, then W is a constant κ of type ι, and
-- f [A′] a′ returns the same κ, for any types A, A′ and values a, a′.
free-const : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a a′ : Term 0} {A A′ : Ty 0} {ι : Base}
  → ∅ ⊢ F ⦂ `∀ (＇ zero ⇒ ‵ ι) → Value a → Value a′
  → (F ⦂∀ (＇ zero ⇒ ‵ ι) [ A ]) · a —↠[ χs ] W → Value W
  → ∃ₚ[ κ ∈ Const ]
      (W ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι
       ∧ ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ]
           ∥ (F ⦂∀ (＇ zero ⇒ ‵ ι) [ A′ ]) · a′ —↠[ χs′ ] $ κ ∥)
free-const res = Free.const res

------------------------------------------------------------------------
-- ∀X. X: the empty type
------------------------------------------------------------------------

-- an instance of a closed term of type ∀X. X never returns a value
free-empty : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ (＇ zero)
  → F ⦂∀ (＇ zero) [ A ] —↠[ χs ] W → Value W → ⊥
free-empty res = Free.empty res

------------------------------------------------------------------------
-- ∀X. (X ⇒ X) ⇒ X ⇒ X with the identity as the step function
------------------------------------------------------------------------

IterTy : Ty 1
IterTy = (＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero

-- If f [A] id z returns W, then f [A′] id z′ returns some W′, and W, W′
-- are, up to identity wrappers, values V, V′ with P V V′.
free-iter-id-rel : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F z z′ : Term 0} {A A′ : Ty 0}
  (P : Term 0 → Term 0 → Prop)
  → ∅ ⊢ F ⦂ `∀ IterTy → Value z → Value z′ → P z z′
  → (F ⦂∀ IterTy [ A ]) · (ƛ (` 0)) · z —↠[ χs ] W → Value W
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ W′ ∈ Term m′ ]
      (∥ (F ⦂∀ IterTy [ A′ ]) · (ƛ (` 0)) · z′ —↠[ χs′ ] W′ ∥
       ∧ ∥ Value W′ ∥
       ∧ ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
           (P V V′
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) V) W ∥
            ∧ ∥ PR.IdWrap res (wkTy (0≼ m′) A′) (wkTm (0≼ m′) V′) W′ ∥))
free-iter-id-rel res = Free.iter-id-rel res

-- f [A] id z returns z, up to identity wrappers
free-iter-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F z : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ IterTy → Value z
  → (F ⦂∀ IterTy [ A ]) · (ƛ (` 0)) · z —↠[ χs ] W → Value W
  → ∥ PR.IdWrap res (wkTy (0≼ m) A) (wkTm (0≼ m) z) W ∥
free-iter-id res = Free.iter-id res

-- at an atomic A, exactly z
free-iter-id-atom : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F z : Term 0} {A : Ty 0}
  → ∅ ⊢ F ⦂ `∀ IterTy → Atom A → Value z
  → (F ⦂∀ IterTy [ A ]) · (ƛ (` 0)) · z —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) z
free-iter-id-atom res = Free.iter-id-atom res
