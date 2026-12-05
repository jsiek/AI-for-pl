module notes.ParamConvCounterexample where

-- File Charter:
--   * A checked negative record for notes/parametricity.md, Section 9:
--     the closure of a relation under identity casts (decision (A)) is
--     not enough, because reveals and conceals wrap values in identity
--     conversions.
--   * `k2 = ΛX. ΛY. λx. λy. x : ∀X. ∀Y. X ⇒ Y ⇒ X`, instantiated at
--     `ℕ ⇒ ℕ` and `𝔹` and applied to `g = ƛ z. z` and `true`, returns
--     `g ↓ (id↑ ℕ ↦↓ id↓ ℕ) ↑ (id↓ ℕ ↦↑ id↑ ℕ)`, not `g` up to identity
--     casts.

open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.Nat using (ℕ)
open import Data.Bool using (true)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (store-empty)
open import Primitives using (κ𝔹)
open import Conversion
open import CastTerms
open import Reduction
open import Eval
import TermCtx

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

-- X ⇒ Y ⇒ X with X = 1, Y = 0
body : Ty 2
body = ＇ 1 ⇒ ＇ 0 ⇒ ＇ 1

k2 : Term 0
k2 = Λ (Λ (ƛ (ƛ (` 1))))

k2-⊢ : ∅ ⊢ k2 ⦂ `∀ (`∀ body)
k2-⊢ = ⊢Λ (Λ (ƛ (ƛ (` 1))))
  (⊢Λ (ƛ (ƛ (` 1))) (⊢ƛ (⊢ƛ (⊢` (TermCtx.S TermCtx.Z)))))

ℕ⇒ℕ : ∀ {Δ} → Ty Δ
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

-- k2 [ℕ ⇒ ℕ] [𝔹] g true
run : Term 0
run = (((k2 ⦂∀ `∀ body [ ℕ⇒ℕ ]) ⦂∀ (ℕ⇒ℕ ⇒ ＇ 0 ⇒ ℕ⇒ℕ) [ ‵ `𝔹 ])
        · g) · $ (κ𝔹 true)

run-⊢ : ∅ ⊢ run ⦂ ℕ⇒ℕ
run-⊢ = ⊢· (⊢· (⊢• (⊢• k2-⊢)) (⊢ƛ (⊢` TermCtx.Z))) (⊢$ (κ𝔹 true))

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

-- three allocations; g comes back wrapped in two identity conversions
run-result :
  outcome (eval 40 run)
  ≡ just (3 , (g ↓ (id↑ (‵ `ℕ) ↦↓ id↓ (‵ `ℕ)))
              ↑ (id↓ (‵ `ℕ) ↦↑ id↑ (‵ `ℕ)))
run-result = refl
