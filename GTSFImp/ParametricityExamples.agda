{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module ParametricityExamples (res : Resizing) where

-- File Charter:
--   * The free theorem for `∀X. X ⇒ X` (`Parametricity.free-id`)
--     applied to concrete runs, evaluated by `Eval.eval`.
--   * `f = (ΛX. ƛ x. x) ⟨ ∀ᶜ (id X ↦ id X) ⟩` is what `compileᴱ`
--     produces for `(λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)`
--     (notes/ParamCounterexample.agda).  At `ℕ`, `f [ℕ] 3` returns 3
--     exactly (`free-id-atom`).  At `ℕ ⇒ ℕ`, `f [ℕ ⇒ ℕ] g` returns
--     `g ⟨ c ⟩ ⟨ c ⟩` with `c = id ℕ ↦ id ℕ`: g up to identity wrappers
--     (`free-id`), not g itself.

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ)
open import TyStore using (store-empty)
open import Consistency
open import CastTerms
open import Reduction
open import Eval
import TermCtx
open import GradualTypeCheck using (IsJust; is-just; fromJust)
open import Resizing hiding (Resizing)
open import ParamWorld using (0≼; wkTy; wkTm)
open import ParamRelation res using (IdWrap)
open import Parametricity using (free-id; free-id-atom)

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

X⇒X : Ty 1
X⇒X = ＇ zero ⇒ ＇ zero

ℕ⇒ℕ : ∀ {Δ} → Ty Δ
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

-- the identity cast at ∀X. X ⇒ X
idAll : (`∀ X⇒X) ∼ (`∀ X⇒X)
idAll = ∀ᶜ (id (＇ zero) ↦ id (＇ zero))

f : Term 0
f = (Λ (ƛ (` 0))) ⟨ idAll ⟩

f-⊢ : ∅ ⊢ f ⦂ `∀ X⇒X
f-⊢ = ⊢⟨⟩ (⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` TermCtx.Z))) idAll

f-value : Value f
f-value = (Λ (ƛ (` 0))) 《 all 》

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

-- the value a run returns, if it returns one within the fuel
returned? : ∀ {M : Term 0} → Maybe (EvalOutcome M) → Maybe (EvalResult M)
returned? (just (returned r)) = just r
returned? (just (blamed χs b)) = nothing
returned? nothing = nothing

------------------------------------------------------------------------
-- At ℕ: exactly the argument
------------------------------------------------------------------------

three : Term 0
three = $ (κℕ 3)

runℕ : EvalResult ((f ⦂∀ X⇒X [ ‵ `ℕ ]) · three)
runℕ = fromJust (returned? (eval 20 ((f ⦂∀ X⇒X [ ‵ `ℕ ]) · three)))
  is-just

-- f [ℕ] 3 returns 3
resultℕ : term runℕ ≐ wkTm (0≼ (Δ′ runℕ)) three
resultℕ = free-id-atom res f-⊢ f-value (‵ `ℕ) ($ (κℕ 3)) (trace runℕ)
  (value runℕ)

------------------------------------------------------------------------
-- At ℕ ⇒ ℕ: up to identity wrappers
------------------------------------------------------------------------

-- the identity cast at ℕ ⇒ ℕ that β-∀ creates from `id X`, after the
-- allocation
c : extᵐ (idᶜ {0}) ⊢ ℕ⇒ℕ ∼ ℕ⇒ℕ
c = id (‵ `ℕ) ↦ id (‵ `ℕ)

runFun : EvalResult ((f ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g)
runFun = fromJust (returned? (eval 20 ((f ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g))) is-just

-- the run returns g wrapped twice in c
runFun-term : term runFun ≡ g ⟨ c ⟩ ⟨ c ⟩
runFun-term = refl

-- which the free theorem reads as g up to identity wrappers
resultFun : ∥ IdWrap (wkTy (0≼ 1) ℕ⇒ℕ) (wkTm (0≼ 1) g) (g ⟨ c ⟩ ⟨ c ⟩) ∥
resultFun = free-id res f-⊢ f-value (ƛ (` 0)) (trace runFun) (value runFun)
