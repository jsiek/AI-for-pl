module notes.ParamCounterexample where

-- File Charter:
--   * A checked negative record for notes/parametricity.md, Section 2:
--     the exact free theorem for `∀X. X ⇒ X` fails in the cast
--     calculus when `X` is instantiated at a function type.
--   * `f = Λ (ƛ x) ⟨ ∀ᶜ (id X ↦ id X) ⟩` is well typed at
--     `∀X. X ⇒ X`.  Instantiated at `ℕ ⇒ ℕ` and applied to `g = ƛ x`,
--     it returns `g ⟨ c ⟩ ⟨ c ⟩` with `c = id ℕ ↦ id ℕ`, not `g`:
--     `β-∀` substitutes the type argument into the cast (`c [ C ]ᶜ`),
--     and `refl∼ (ℕ ⇒ ℕ)` is an inert function cast.
--   * The source program `(λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)`
--     compiles (`compileᴱ`) to a term that returns exactly such an `f`.

open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (store-empty)
open import Consistency
open import CastTerms
open import Reduction
open import Eval
import TermCtx
import GradualTerms as G
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)
open import Elaborate using (compileᴱ)

------------------------------------------------------------------------
-- The cast-calculus term
------------------------------------------------------------------------

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

X⇒X : Ty 1
X⇒X = ＇ 0 ⇒ ＇ 0

ℕ⇒ℕ : Ty 0
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

-- the identity cast at ∀X. X ⇒ X
idAll : (`∀ X⇒X) ∼ (`∀ X⇒X)
idAll = ∀ᶜ (id (＇ 0) ↦ id (＇ 0))

f : Term 0
f = (Λ (ƛ (` 0))) ⟨ idAll ⟩

f-⊢ : ∅ ⊢ f ⦂ `∀ X⇒X
f-⊢ = ⊢⟨⟩ (⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` TermCtx.Z))) idAll

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

g-⊢ : ∅ ⊢ g ⦂ ℕ⇒ℕ
g-⊢ = ⊢ƛ (⊢` TermCtx.Z)

-- f [ℕ ⇒ ℕ] g
run : Term 0
run = (f ⦂∀ X⇒X [ ℕ⇒ℕ ]) · g

run-⊢ : ∅ ⊢ run ⦂ ℕ⇒ℕ
run-⊢ = ⊢· (⊢• f-⊢) g-⊢

-- the identity cast at ℕ ⇒ ℕ that β-∀ creates from `id X`, after the
-- allocation (which extends the cast's environment)
c : extᵐ (idᶜ {0}) ⊢ ‵ `ℕ ⇒ ‵ `ℕ ∼ ‵ `ℕ ⇒ ‵ `ℕ
c = id (‵ `ℕ) ↦ id (‵ `ℕ)

-- the final term, with the size of its type context
outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

-- the run allocates one variable and returns g wrapped twice, not g
run-result : outcome (eval 20 run) ≡ just (1 , g ⟨ c ⟩ ⟨ c ⟩)
run-result = refl

------------------------------------------------------------------------
-- The same cast from a source program
------------------------------------------------------------------------

polyIdᴳ : G.GTerm 0
polyIdᴳ = G.Λ (G.ƛ ＇ 0 ⇒ G.` 0)

-- (λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x)
passᴳ : G.GTerm 0
passᴳ = (G.ƛ `∀ X⇒X ⇒ G.` 0) G.·[ 0 ] polyIdᴳ

pass-check : IsJust (type-check-expect 0 [] passᴳ (`∀ X⇒X))
pass-check = is-just

pass-⊢ : 0 G.∣ [] ⊢ passᴳ ⦂ `∀ X⇒X
pass-⊢ = fromJust (type-check-expect 0 [] passᴳ (`∀ X⇒X)) pass-check

-- the compiled program returns f
pass-result : outcome (eval 20 (compileᴱ pass-⊢)) ≡ just (0 , f)
pass-result = refl
