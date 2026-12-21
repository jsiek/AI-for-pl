{-# OPTIONS --prop #-}

module experiments.sil.SIL2Param where

-- File Charter:
--   * An experiment (notes/sil-experiment.md, question 4): the `∀`
--     clause of a parametricity relation quantifying over SIL
--     predicates, in Step-Indexed Logic version 2
--     (`sil2/`, whose predicates are `ℕ → Prop`).
--   * System F types; terms, application, type application and the
--     expression closure `ℰ` are parameters.
--   * A SIL predicate is a relation on terms whose every instance is
--     downward closed (`SILRel`).  The `∀` clause quantifies over all of
--     them: that is a `Prop₁`, brought back to `Prop` by the
--     `Resizing` hypothesis that `proof/Param` uses.
--   * The value relation is downward closed (`𝒱-dc`), so it is itself
--     a SIL predicate (`⟦_⟧ʳ`), and a `∀` instantiates at the relation
--     of any type (`inst-ty`).  `free-id` is the instantiation for
--     `∀X. X → X`.
--   * No recursive predicate: the relation is structural on the type.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ)
open import PropP using (_≤ₚ_; ≤-transₚ)
open import RawSetO using (Setₒ; downClosed)
import Resizing as Rz using (Resizing)
open Rz using (Resizing)

infixr 7 _⇒_

data Ty (Δ : ℕ) : Set where
  ＇_ : Fin Δ → Ty Δ
  _⇒_ : Ty Δ → Ty Δ → Ty Δ
  `∀ : Ty (ℕ.suc Δ) → Ty Δ

module Param (rz : Resizing) (Term : Set)
  (_·_ : Term → Term → Term) (_[] : Term → Term)
  (ℰ : (Term → Term → Setₒ) → Term → Term → Setₒ)
  (ℰ-dc : ∀ {R} → (∀ V V′ → downClosed (R V V′))
    → ∀ M M′ → downClosed (ℰ R M M′))
  where

  open Rz.Resizing rz

  -- a SIL predicate on pairs of terms
  record SILRel : Set₁ where
    field
      rel : Term → Term → Setₒ
      dc : ∀ V V′ → downClosed (rel V V′)

  open SILRel

  infixr 5 _•_

  _•_ : ∀ {Δ} → SILRel → (Fin Δ → SILRel) → Fin (ℕ.suc Δ) → SILRel
  (R • ρ) zero = R
  (R • ρ) (suc X) = ρ X

  𝒱⟦_⟧ : ∀ {Δ} → Ty Δ → (Fin Δ → SILRel) → Term → Term → Setₒ
  𝒱⟦ ＇ X ⟧ ρ = rel (ρ X)
  𝒱⟦ A ⇒ B ⟧ ρ V V′ k = ∀ j → j ≤ₚ k → ∀ W W′
    → 𝒱⟦ A ⟧ ρ W W′ j → ℰ (𝒱⟦ B ⟧ ρ) (V · W) (V′ · W′) j
  𝒱⟦ `∀ A ⟧ ρ V V′ k =
    resize (∀ (R : SILRel) → ℰ (𝒱⟦ A ⟧ (R • ρ)) (V []) (V′ []) k)

  -- the body of the `∀` clause, before resizing
  All : ∀ {Δ} → Ty (ℕ.suc Δ) → (Fin Δ → SILRel) → Term → Term → ℕ → Prop₁
  All A ρ V V′ k = ∀ (R : SILRel) → ℰ (𝒱⟦ A ⟧ (R • ρ)) (V []) (V′ []) k

  -- a `∀` instantiates at any SIL predicate
  inst : ∀ {Δ} (A : Ty (ℕ.suc Δ)) ρ (R : SILRel) {V V′ k}
    → 𝒱⟦ `∀ A ⟧ ρ V V′ k → ℰ (𝒱⟦ A ⟧ (R • ρ)) (V []) (V′ []) k
  inst A ρ R {V} {V′} {k} r = down {P = All A ρ V V′ k} r R

  𝒱-dc : ∀ {Δ} (A : Ty Δ) ρ V V′ → downClosed (𝒱⟦ A ⟧ ρ V V′)
  𝒱-dc (＇ X) ρ = dc (ρ X)
  𝒱-dc (A ⇒ B) ρ V V′ n f k k≤n j j≤k = f j (≤-transₚ {j} {k} {n} j≤k k≤n)
  𝒱-dc (`∀ A) ρ V V′ n r k k≤n =
    up {P = All A ρ V V′ k}
      (λ R → ℰ-dc (𝒱-dc A (R • ρ)) (V []) (V′ []) n (inst A ρ R r) k k≤n)

  -- the relation of a type is a SIL predicate
  ⟦_⟧ʳ : ∀ {Δ} → Ty Δ → (Fin Δ → SILRel) → SILRel
  ⟦ A ⟧ʳ ρ = record { rel = 𝒱⟦ A ⟧ ρ ; dc = 𝒱-dc A ρ }

  -- so a `∀` instantiates at the relation of any type
  inst-ty : ∀ {Δ} (A : Ty (ℕ.suc Δ)) (B : Ty Δ) ρ {V V′ k}
    → 𝒱⟦ `∀ A ⟧ ρ V V′ k → ℰ (𝒱⟦ A ⟧ (⟦ B ⟧ʳ ρ • ρ)) (V []) (V′ []) k
  inst-ty A B ρ = inst A ρ (⟦ B ⟧ʳ ρ)

  closed : Fin 0 → SILRel
  closed ()

  -- ∀X. X → X, at any SIL predicate R
  free-id : (R : SILRel) {V V′ : Term} {k : ℕ}
    → 𝒱⟦ `∀ (＇ zero ⇒ ＇ zero) ⟧ closed V V′ k
    → ℰ (λ U U′ j → ∀ i → i ≤ₚ j → ∀ W W′
           → rel R W W′ i → ℰ (rel R) (U · W) (U′ · W′) i)
        (V []) (V′ []) k
  free-id R = inst (＇ zero ⇒ ＇ zero) closed R
