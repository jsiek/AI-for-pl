{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Adequacy (res : Resizing) where

-- File Charter:
--   * Adequacy of the parametricity relation at every stage, for the
--     composition of the two relations (notes/merged-relation.md,
--     Section 7).
--   * If closed terms M and M′ are related by `ℰ` at every stage under a
--     closed interpretation ρ, and M returns N, then for every k the
--     right one returns some N′ related to N at stage k + 1 under ρ
--     weakened to the two final stores (`Arrives`, `adequateK`).
--   * Unlike `proof.Param.FreeKit.adequate` (stage 1, one variable
--     tracked), the whole interpretation is tracked, as a weakening of
--     ρ (`wkᴵ (0≼ m) (0≼ n) ρ`), through every left step.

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
    Δ : ℕ

-- the right program returns a value related to N at stage k + 1
Arrives : ℕ → Interp Δ 0 0 → Ty Δ → ∀ {m₁} → Term m₁ → Term 0
  → Prop₁
Arrives k ρ C {m₁} N M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥
     ∧ ∃ₚ[ w ∈ World (suc k) m₁ n₁ ]
         𝒱 (suc k) w (wkᴵ (0≼ m₁) (0≼ n₁) ρ) C N N′)

-- one more weakening of a weakened interpretation
wk-wk : ∀ {m m′ n n′} (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ 0 0)
  → wkᴵ p q (wkᴵ (0≼ m) (0≼ n) ρ) ≡ wkᴵ (0≼ m′) (0≼ n′) ρ
wk-wk {m = m} {m′} {n} {n′} p q ρ =
  trans (wkᴵ-trans (0≼ m) p (0≼ n) q ρ)
    (wkᴵ-≡ (≼-trans (0≼ m) p) (0≼ m′) (≼-trans (0≼ n) q) (0≼ n′) ρ)

stepᴵ-wk : ∀ {m m₁} (χ : StoreChange m m₁) (ρ : Interp Δ 0 0)
  → stepᴵ χ (wkᴵ (0≼ m) (0≼ 0) ρ) ≡ wkᴵ (0≼ m₁) (0≼ 0) ρ
stepᴵ-wk keep ρ = refl
stepᴵ-wk (bind A) ρ = wk-wk (≼-step ≼-refl) ≼-refl ρ

adequacyK : ∀ k j {m m₁} {w : World (j + suc k) m 0}
  {ρ₀ : Interp Δ 0 0} {C : Ty Δ} {M : Term m} {M′ : Term 0}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → ℰ (j + suc k) w (wkᴵ (0≼ m) (0≼ 0) ρ₀) C M M′
  → M —→^ j [ χs ] N → Value N
  → Arrives k ρ₀ C N M′
adequacyK k zero {ρ₀ = ρ₀} {C} {N = N} (val , _ , _) none v
    with down (val v)
... | n′ , χs′ , V′ , w′ , e , (r , v′ , rel) =
  n′ , χs′ , V′ , r , v′ , w′ ,
    substₚ (λ ρ → 𝒱 (suc k) w′ ρ C N V′) (wk-wk (leL e) (leR e) ρ₀) rel
adequacyK k (suc j) {ρ₀ = ρ₀} {C} {M′ = M′} (_ , _ , step)
    (more {χ = χ} st ss) v =
  adequacyK k j
    (substₚ (λ ρ → ℰ (j + suc k) _ ρ C _ M′) (stepᴵ-wk χ ρ₀)
      (step χ _ st))
    ss v

-- related at every stage, the left returns: the right returns
adequateK : ∀ {ρ : Interp Δ 0 0} {C : Ty Δ} {M M′ : Term 0} {m₁}
  {χs : StoreChanges 0 m₁} {N : Term m₁}
  → (∀ k → ℰ k ∅ʷ ρ C M M′)
  → M —↠[ χs ] N → Value N
  → ∀ k → Arrives k ρ C N M′
adequateK {ρ = ρ} {C} {M} {M′} h run v k =
  adequacyK k (proj₁ (↠→^ run))
    (substₚ (λ ρ′ → ℰ (proj₁ (↠→^ run) + suc k) ∅ʷ ρ′ C M M′)
      (sym (wkᴵ-refl ρ)) (h _))
    (proj₂ (↠→^ run)) v
