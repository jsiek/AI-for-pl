{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Adequacy (res : Resizing) where

-- File Charter:
--   * Adequacy of the parametricity relation at every stage, for the
--     composition of the two relations (notes/merged-relation.md,
--     Sections 7 and 8).
--   * In any world and under any interpretation ρ: if M and M′ are
--     related by `ℰ` at every stage and M returns N, then for every k
--     the right one returns some N′ related to N at stage k + 1 under ρ
--     weakened to the two final stores (`ArrivesG`, `adequateG`).
--   * The closed instance, with the weakenings from the empty stores
--     (`Arrives`, `adequateK`).
--   * Unlike `proof.Param.FreeKit.adequate` (stage 1, one variable
--     tracked), the whole interpretation is tracked, as a weakening of
--     ρ, through every left step.

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  trans)

open import Types
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.Param.Wk using (≼-trans)
open import proof.Param.Mono res using (wkᴵ-trans; wkᴵ-≡; substₚ)
open import proof.Param.Expr res using (wkᴵ-refl)
open import proof.Param.FreeKit res using (↠→^)

open Resizing.Resizing res

private
  variable
    Δ m₀ n₀ : ℕ

-- the right program returns a value related to N at stage k + 1, under
-- ρ weakened to the final stores
ArrivesG : ℕ → Interp Δ m₀ n₀ → Ty Δ → ∀ {m₁} → Term m₁ → Term n₀
  → Prop₁
ArrivesG {m₀ = m₀} {n₀} k ρ C {m₁} N M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n₀ n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥
     ∧ ∃ₚ[ p ∈ m₀ ≼ m₁ ] ∃ₚ[ q ∈ n₀ ≼ n₁ ]
         ∃ₚ[ w ∈ World (suc k) m₁ n₁ ] 𝒱 (suc k) w (wkᴵ p q ρ) C N N′)

adequacyG : ∀ k j {m m₁} {w : World (j + suc k) m n₀}
  {ρ₀ : Interp Δ m₀ n₀} (p : m₀ ≼ m) {C : Ty Δ} {M : Term m}
  {M′ : Term n₀} {χs : StoreChanges m m₁} {N : Term m₁}
  → ℰ (j + suc k) w (wkᴵ p ≼-refl ρ₀) C M M′
  → M —→^ j [ χs ] N → Value N
  → ArrivesG k ρ₀ C N M′
adequacyG k zero {ρ₀ = ρ₀} p {C} {N = N} (val , _ , _) none v
    with down (val v)
... | n′ , χs′ , V′ , w′ , e , (r , v′ , rel) =
  n′ , χs′ , V′ , r , v′ , ≼-trans p (leL e) , ≼-trans ≼-refl (leR e) ,
    w′ ,
    substₚ (λ ρ → 𝒱 (suc k) w′ ρ C N V′)
      (wkᴵ-trans p (leL e) ≼-refl (leR e) ρ₀) rel
adequacyG k (suc j) {ρ₀ = ρ₀} p {C} {M′ = M′} (_ , _ , step)
    (more {χ = keep} st ss) v =
  adequacyG k j p (step keep _ st) ss v
adequacyG k (suc j) {ρ₀ = ρ₀} p {C} {M′ = M′} (_ , _ , step)
    (more {χ = bind A} st ss) v =
  adequacyG k j (≼-trans p (≼-step ≼-refl))
    (substₚ (λ ρ → ℰ (j + suc k) _ ρ C _ M′)
      (wkᴵ-trans p (≼-step ≼-refl) ≼-refl ≼-refl ρ₀)
      (step (bind A) _ st))
    ss v

-- related at every stage in w, the left returns: the right returns
adequateG : ∀ {w : ∀ k → World k m₀ n₀} {ρ : Interp Δ m₀ n₀}
  {C : Ty Δ} {M : Term m₀} {M′ : Term n₀} {m₁}
  {χs : StoreChanges m₀ m₁} {N : Term m₁}
  → (∀ k → ℰ k (w k) ρ C M M′)
  → M —↠[ χs ] N → Value N
  → ∀ k → ArrivesG k ρ C N M′
adequateG {ρ = ρ} {C} {M} {M′} h run v k =
  adequacyG k (proj₁ (↠→^ run)) ≼-refl
    (substₚ (λ ρ′ → ℰ (proj₁ (↠→^ run) + suc k) _ ρ′ C M M′)
      (sym (wkᴵ-refl ρ)) (h _))
    (proj₂ (↠→^ run)) v

------------------------------------------------------------------------
-- Closed programs
------------------------------------------------------------------------

-- the right program returns a value related to N at stage k + 1
Arrives : ℕ → Interp Δ 0 0 → Ty Δ → ∀ {m₁} → Term m₁ → Term 0
  → Prop₁
Arrives k ρ C {m₁} N M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥
     ∧ ∃ₚ[ w ∈ World (suc k) m₁ n₁ ]
         𝒱 (suc k) w (wkᴵ (0≼ m₁) (0≼ n₁) ρ) C N N′)

closedArr : ∀ {k} {ρ : Interp Δ 0 0} {C : Ty Δ} {m₁} {N : Term m₁}
  {M′ : Term 0} → ArrivesG k ρ C N M′ → Arrives k ρ C N M′
closedArr {k = k} {ρ} {C} {m₁} {N}
    (n₁ , χs′ , N′ , r , v , p , q , w , rel) =
  n₁ , χs′ , N′ , r , v , w ,
    substₚ (λ ρ′ → 𝒱 (suc k) w ρ′ C N N′)
      (wkᴵ-≡ p (0≼ m₁) q (0≼ n₁) ρ) rel

adequateK : ∀ {ρ : Interp Δ 0 0} {C : Ty Δ} {M M′ : Term 0} {m₁}
  {χs : StoreChanges 0 m₁} {N : Term m₁}
  → (∀ k → ℰ k ∅ʷ ρ C M M′)
  → M —↠[ χs ] N → Value N
  → ∀ k → Arrives k ρ C N M′
adequateK h run v k = closedArr (adequateG {w = λ k → ∅ʷ} h run v k)
