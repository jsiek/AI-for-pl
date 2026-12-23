{-# OPTIONS --prop #-}

module notes.FreeTheoremRuns where

-- File Charter:
--   * Checked runs for the free-theorem examples of notes/overview.md
--     (Section 13), each by evaluation and `refl`, as
--     notes/ParamNuRuns.agda.  Check with
--     `agda --safe notes/FreeTheoremRuns.agda` from `GTSFNu/`.
--   * Each run is a type application compiled as the source's is
--     (`tyApp`, the elaborator's binder), then applied to arguments.
--     The result is the final term and the number of names allocated.
--   * `idBlame`: a function of type `∀X. X ⇒ X` that blames; no free
--     theorem says anything about it.

open import Data.Bool using (true; false)
open import Data.Maybe using (Maybe; just; map)
open import Data.Fin using (zero; suc)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ; κ𝔹; addℕ)
open import CastTerms
open import Eval
open import Elaborate using (tyApp)

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

-- free-choice: (ΛX. λx. λy. y) [𝔹] true false returns false
choice : Term 0
choice = tyApp (Λ (ƛ (ƛ (` 0)))) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) (‵ `𝔹)
  · $ (κ𝔹 true) · $ (κ𝔹 false)

choice-result : outcome (eval 100 choice) ≡ just (1 , $ (κ𝔹 false))
choice-result = refl

-- free-const: (ΛX. λx. 7) returns 7 at [ℕ] 3 and at [𝔹] true
seven : Term 0
seven = Λ (ƛ ($ (κℕ 7)))

constℕ : Term 0
constℕ = tyApp seven (＇ zero ⇒ ‵ `ℕ) (‵ `ℕ) · $ (κℕ 3)

constℕ-result : outcome (eval 100 constℕ) ≡ just (1 , $ (κℕ 7))
constℕ-result = refl

const𝔹 : Term 0
const𝔹 = tyApp seven (＇ zero ⇒ ‵ `ℕ) (‵ `𝔹) · $ (κ𝔹 true)

const𝔹-result : outcome (eval 100 const𝔹) ≡ just (1 , $ (κℕ 7))
const𝔹-result = refl

-- free-empty: blame [ℕ] blames (blame-ν, no allocation)
empty : Term 0
empty = tyApp blame (＇ zero) (‵ `ℕ)

empty-result : outcome (eval 100 empty) ≡ just (0 , blame)
empty-result = refl

-- free-iter-id: (ΛX. λs. λz. s (s z)) [ℕ] (λx. x) 4 returns 4
iter : Term 0
iter = tyApp (Λ (ƛ (ƛ (` 1 · (` 1 · ` 0)))))
    ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero) (‵ `ℕ)
  · (ƛ (` 0)) · $ (κℕ 4)

iter-result : outcome (eval 100 iter) ≡ just (1 , $ (κℕ 4))
iter-result = refl

-- free-comp-base: (ΛX. ΛY. λf. λa. f a) [ℕ] [ℕ] (λx. x + 1) 4 returns 5
comp : Term 0
comp = tyApp (tyApp (Λ (Λ (ƛ (ƛ (` 1 · ` 0)))))
           (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero)) (‵ `ℕ))
         ((⇑ᵗ (‵ `ℕ) ⇒ ＇ zero) ⇒ ⇑ᵗ (‵ `ℕ) ⇒ ＇ zero) (‵ `ℕ)
  · (ƛ (` 0 ⊕[ addℕ ] $ (κℕ 1))) · $ (κℕ 4)

comp-result : outcome (eval 100 comp) ≡ just (2 , $ (κℕ 5))
comp-result = refl

-- (ΛX. λx. blame) [ℕ] 3 blames, after one allocation
idBlame : Term 0
idBlame = tyApp (Λ (ƛ blame)) (＇ zero ⇒ ＇ zero) (‵ `ℕ) · $ (κℕ 3)

idBlame-result : outcome (eval 100 idBlame) ≡ just (1 , blame)
idBlame-result = refl
