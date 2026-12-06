module notes.EtaCopyCounterexample where

-- File Charter:
--   * A checked negative record for notes/merged-relation.md, Section 22:
--     the eta-expanded middle copy of an environment entry rooted at
--     `∀⊑` is not related to the left value by graduality.
--   * The entry is `x : ∀X. X ⇒ ★ ⇒ X ⊑ ★ ⇒ ★ ⇒ ★`.  The left value is
--     `U` cast by `gen` (U = λa:★. λb:★. b a), as elaboration produces
--     when U is passed at the `∀` type.
--   * The left program instantiates x once (`g = x [ℕ]`, one name β)
--     and calls g twice, the second call nested in the first call's
--     callback; the second call's callback returns the first call's
--     argument, which the first call tagged at β, and the second call
--     untags it at β: the left returns 1 (`left-returns`, `left-value`).
--   * The middle program is the same with x at `★ ⇒ ★ ⇒ ★`, with x bound
--     to the eta-expanded copy `λy. (x ⟨inst⟩) y`: each call
--     instantiates again (names γ₁, γ₂), and the second call untags the
--     first call's argument, tagged at γ₁, at γ₂: the middle blames
--     (`middle-blames`).  So no graduality relation holds between the
--     left value and the eta copy (if left returns, the middle would
--     return).
--   * The copy instantiated once, before the middle program runs
--     (`P = x ⟨inst⟩`, run to a value), returns (`once-returns`); so
--     does the copy that erases the binder, U itself at `★ ⇒ ★ ⇒ ★`
--     (`erased-returns`; Section 23).

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Maybe using (just; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ)
open import CastTerms using (Term; $)
open import Eval using (eval; EvalOutcome; returned; blamed; finalTerm)
import GradualTerms as G
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)
open import Elaborate using (compileᴱ)

------------------------------------------------------------------------
-- The programs
------------------------------------------------------------------------

ℕᵗ : ∀ {Δ} → Ty Δ
ℕᵗ = ‵ `ℕ

-- ∀X. X ⇒ ★ ⇒ X, and its less precise ★ ⇒ ★ ⇒ ★
∀T : Ty 0
∀T = `∀ (＇ zero ⇒ ★ ⇒ ＇ zero)

★T : Ty 0
★T = ★ ⇒ ★ ⇒ ★

one two : ∀ {Δ} → G.GTerm Δ
one = G.$ (κℕ 1)
two = G.$ (κℕ 2)

-- λa:★. λb:★. b a
U : G.GTerm 0
U = G.ƛ ★ ⇒ G.ƛ ★ ⇒ (G.` 0 G.·[ 0 ] G.` 1)

-- λz:★. (λ_:A. z) (g 2 (λz₂:★. z)), with g the variable 1
B₁ : Ty 0 → G.GTerm 0
B₁ A = G.ƛ ★ ⇒ ((G.ƛ A ⇒ G.` 1) G.·[ 0 ]
  ((G.` 1 G.·[ 0 ] two) G.·[ 0 ] (G.ƛ ★ ⇒ G.` 1)))

-- (λg:Tg. g 1 (B₁ A)) (the variable 0, instantiated or not)
body : Ty 0 → Ty 0 → G.GTerm 0 → G.GTerm 0
body Tg A gArg =
  (G.ƛ Tg ⇒ ((G.` 0 G.·[ 0 ] one) G.·[ 0 ] B₁ A)) G.·[ 0 ] gArg

-- left: (λx:∀X. X ⇒ ★ ⇒ X. (λg:ℕ⇒★⇒ℕ. g 1 B₁) (x [ℕ])) U
leftᴳ : G.GTerm 0
leftᴳ = (G.ƛ ∀T ⇒ body (ℕᵗ ⇒ ★ ⇒ ℕᵗ) ℕᵗ (G.` 0 G.`[ ℕᵗ ])) G.·[ 0 ] U

-- the eta-expanded copy: λy:★. (λh:★⇒★⇒★. h y) v, with v the left value
etaCopy : G.GTerm 0
etaCopy = (G.ƛ ∀T ⇒ (G.ƛ ★ ⇒
  ((G.ƛ ★T ⇒ (G.` 0 G.·[ 0 ] G.` 1)) G.·[ 0 ] G.` 1))) G.·[ 0 ] U

-- the copy instantiated once: (λh:★⇒★⇒★. h) v
onceCopy : G.GTerm 0
onceCopy = (G.ƛ ∀T ⇒ ((G.ƛ ★T ⇒ G.` 0) G.·[ 0 ] G.` 0)) G.·[ 0 ] U

-- middle: (λx:★⇒★⇒★. (λg:★⇒★⇒★. g 1 B₁) x) copy
middleᴳ : G.GTerm 0 → G.GTerm 0
middleᴳ copy = (G.ƛ ★T ⇒ body ★T ★ (G.` 0)) G.·[ 0 ] copy

------------------------------------------------------------------------
-- Typing and runs
------------------------------------------------------------------------

left-⊢ : 0 G.∣ [] ⊢ leftᴳ ⦂ ℕᵗ
left-⊢ = fromJust (type-check-expect 0 [] leftᴳ ℕᵗ) is-just

eta-⊢ : 0 G.∣ [] ⊢ middleᴳ etaCopy ⦂ ★
eta-⊢ = fromJust (type-check-expect 0 [] (middleᴳ etaCopy) ★) is-just

once-⊢ : 0 G.∣ [] ⊢ middleᴳ onceCopy ⦂ ★
once-⊢ = fromJust (type-check-expect 0 [] (middleᴳ onceCopy) ★) is-just

erased-⊢ : 0 G.∣ [] ⊢ middleᴳ U ⦂ ★
erased-⊢ = fromJust (type-check-expect 0 [] (middleᴳ U) ★) is-just

-- the run returns a value (does not blame)
returns : ∀ {M : Term 0} → EvalOutcome M → Bool
returns (returned r) = true
returns (blamed χs M↠blame) = false

left-returns : map returns (eval 300 (compileᴱ left-⊢)) ≡ just true
left-returns = refl

-- the run ends at the constant 1
isOne : ∀ {M : Term 0} → EvalOutcome M → Bool
isOne o with finalTerm o
... | $ (κℕ 1) = true
... | _ = false

left-value : map isOne (eval 300 (compileᴱ left-⊢)) ≡ just true
left-value = refl

middle-blames : map returns (eval 300 (compileᴱ eta-⊢)) ≡ just false
middle-blames = refl

once-returns : map returns (eval 300 (compileᴱ once-⊢)) ≡ just true
once-returns = refl

erased-returns : map returns (eval 300 (compileᴱ erased-⊢)) ≡ just true
erased-returns = refl
