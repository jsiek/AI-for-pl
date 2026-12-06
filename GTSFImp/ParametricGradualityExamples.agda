{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module ParametricGradualityExamples (res : Resizing) where

-- File Charter:
--   * `ParametricGraduality.cross-k` applied to a concrete run.
--   * `K = ΛX. ΛY. λx:X. λy:Y. x`, related to itself.  The left program
--     `K [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3` is evaluated by `Eval.eval`; from its
--     run alone, `cross-k` gives that `K [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3`
--     returns its compiled first argument up to identity wrappers
--     (`resultK`).  The right program is also run, and returns
--     (`runR`).

open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)

open import Types
import Imprecision as I
import GradualTerms as G
open import GradualTermImprecision
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)
open import CastTerms using (Term; Value)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Elaborate using (compileᴱ)
open import Eval
open import Resizing hiding (Resizing)
open import ParamWorld using (0≼; wkTy; wkTm)
open import ParamRelation res using (IdWrap)
open import CrossPrograms
open import ParametricGraduality using (cross-k)

-- ΛX. ΛY. λx:X. λy:Y. x
K : G.GTerm 0
K = G.Λ (G.Λ (G.ƛ ＇ suc zero ⇒ (G.ƛ ＇ zero ⇒ G.` 1)))

K-check : IsJust (type-check-expect 0 [] K KAll)
K-check = is-just

K-⊢ : 0 G.∣ [] ⊢ K ⦂ KAll
K-⊢ = fromJust (type-check-expect 0 [] K KAll) K-check

K⊑K : I.idᵐ ∣ [] ⊢ᴳ K ⊑ K ⦂ KAll ⊑ KAll ∶ reflK
K⊑K =
  Λ⊑Λᴳ lift-[] (G.Λ _) (G.Λ _)
    (∈-all (∈-fun-left var-∈)) (∈-all (∈-fun-left var-∈))
    (Λ⊑Λᴳ lift-[] (G.ƛ _ ⇒ _) (G.ƛ _ ⇒ _)
      (∈-fun-right (∉-var fin-zero≢suc) (∈-fun-left var-∈))
      (∈-fun-right (∉-var fin-zero≢suc) (∈-fun-left var-∈))
      (ƛ⊑ƛᴳ (ƛ⊑ƛᴳ (x⊑xᴳ (Sⁱ Zⁱ)))))

-- the result of a run that returns
returned? : ∀ {M : Term 0} → Maybe (EvalOutcome M) → Maybe (EvalResult M)
returned? (just (returned r)) = just r
returned? (just (blamed χs b)) = nothing
returned? nothing = nothing

-- K [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3
runL : EvalResult (compileᴱ (leftK⊢ K-⊢))
runL = fromJust (returned? (eval 40 (compileᴱ (leftK⊢ K-⊢)))) is-just

-- K [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3 returns, too
runR : EvalResult (compileᴱ (dynK⊢ `𝔹 K-⊢))
runR = fromJust (returned? (eval 40 (compileᴱ (dynK⊢ `𝔹 K-⊢)))) is-just

-- from the left run: the right one returns its first argument, up to
-- identity wrappers
resultK : ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
  (∥ compileᴱ (dynK⊢ `𝔹 K-⊢) —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
   ∧ ∥ IdWrap (wkTy (0≼ n₁) 𝔹⇒𝔹) (wkTm (0≼ n₁) (argᶜ `𝔹)) W′ ∥)
resultK = cross-k res K⊑K K-⊢ K-⊢ (trace runL) (value runL)
