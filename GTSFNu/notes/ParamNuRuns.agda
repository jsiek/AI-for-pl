module notes.ParamNuRuns where

-- File Charter:
--   * Checked runs for notes/param-paper-check.md (the paper check that
--     opens Step 3, relational parametricity), each by evaluation and
--     `refl`, as GTSFImp's notes/ParamCounterexample.agda.
--   * Run 1 (question 1): GTSFImp's stop case 1.  The cast-calculus
--     term `f = (ΛX. λx. x) ⟨ ∀X. (id_X → id_X) ⟩`, which the source
--     program `(λh. h) (ΛX. λx:X. x)` compiles to and returns, applied
--     at `ℕ ⇒ ℕ` (compiled as `να:=ℕ⇒ℕ. f α ⟨ α♯ → α♭ ⟩`) to
--     `g = λy. y`, returns exactly `g` (GTSFImp: `g ⟨ c ⟩ ⟨ c ⟩`).
--   * Run 2 (questions 2 and 3): GTSFImp's stop case 2.
--     `k2 = ΛX. ΛY. λx. λy. x` at `ℕ ⇒ ℕ` and `𝔹`, applied to `g` and
--     `true`, returns `g ⟨ p ⟩ ⟨ p ⟩` with `p = id_ℕ → id_ℕ`: the second
--     binder's generated reveal walks `ℕ ⇒ ℕ`, where its name does not
--     occur, and leaves the proxy `p` on both sides of `X`'s seal.
--   * Run 3: an instantiation at a type variable (c26's Example 19
--     shape): `h = ΛY. λz. (νβ:=Y. f β ⟨ β♯ → β♭ ⟩) · z` at `ℕ ⇒ ℕ`
--     returns exactly `g`; the payload is sealed twice, never proxied.

open import Data.Bool using (true)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; map)
open import Data.Nat using (ℕ)
open import Data.Fin using (zero)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (store-empty)
open import Consistency
import Coercion as C
open import Coercion using (⌈_⌉)
open import Primitives using (κ𝔹)
open import CastTerms
open import Reduction
open import Eval
open import Elaborate using (tyApp; compileᴱ)
open import proof.CompileTyping using (⊢tyApp)
import TermCtx
import GradualTerms as G
open import GradualTypeCheck
  using (type-check-expect; IsJust; is-just; fromJust)

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

X⇒X : ∀ {Δ} → Ty (Data.Nat.suc Δ)
X⇒X = ＇ zero ⇒ ＇ zero

ℕ⇒ℕ : ∀ {Δ} → Ty Δ
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

g-⊢ : ∅ ⊢ g ⦂ ℕ⇒ℕ
g-⊢ = ⊢ƛ (⊢` TermCtx.Z)

------------------------------------------------------------------------
-- Run 1: GTSFImp's stop case 1
------------------------------------------------------------------------

-- the reflexive cast at ∀X. X ⇒ X
idAll : ∀ {Δ} → _∼_ {Δ} (`∀ X⇒X) (`∀ X⇒X)
idAll = ∀ᶜ (id (＇ zero) ↦ id (＇ zero))

f : ∀ {Δ} → Term Δ
f = (Λ (ƛ (` 0))) ⟨ ⌈ idAll ⌉ ⟩

f-⊢ : ∅ ⊢ f ⦂ `∀ X⇒X
f-⊢ = ⊢⟨⟩ (⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` TermCtx.Z))) ⌈ idAll ⌉
  (C.♯-∀ (C.♯-↦ C.♯-id C.♯-id))

-- (να:=ℕ⇒ℕ. f α ⟨ α♯ → α♭ ⟩) · g
run1 : Term 0
run1 = tyApp f X⇒X ℕ⇒ℕ · g

run1-⊢ : ∅ ⊢ run1 ⦂ ℕ⇒ℕ
run1-⊢ = ⊢· (⊢tyApp f-⊢) g-⊢

-- one allocation, and g comes back unwrapped
run1-result : outcome (eval 20 run1) ≡ just (1 , g)
run1-result = refl

run1-rules : evalRules 20 run1 ≡ just
  (ν-step ∷ β-∀• ∷ β-Λ• ∷ β-⇒ ∷ β-⇒ ∷ β-id ∷ β ∷ β-id ∷ seal-unseal ∷ [])
run1-rules = refl

-- the source program (λ h : ∀X. X ⇒ X. h) (ΛX. λ x : X. x) returns f
polyIdᴳ : G.GTerm 0
polyIdᴳ = G.Λ (G.ƛ ＇ zero ⇒ G.` 0)

passᴳ : G.GTerm 0
passᴳ = (G.ƛ `∀ X⇒X ⇒ G.` 0) G.·[ 0 ] polyIdᴳ

pass-check : IsJust (type-check-expect 0 [] passᴳ (`∀ X⇒X))
pass-check = is-just

pass-⊢ : 0 G.∣ [] ⊢ passᴳ ⦂ `∀ X⇒X
pass-⊢ = fromJust (type-check-expect 0 [] passᴳ (`∀ X⇒X)) pass-check

pass-result : outcome (eval 20 (compileᴱ pass-⊢)) ≡ just (0 , f)
pass-result = refl

------------------------------------------------------------------------
-- Run 2: GTSFImp's stop case 2 (identity wrappers from the reveal)
------------------------------------------------------------------------

-- X ⇒ Y ⇒ X with X = 1, Y = 0
body : Ty 2
body = ＇ (Data.Fin.suc zero) ⇒ ＇ zero ⇒ ＇ (Data.Fin.suc zero)

k2 : Term 0
k2 = Λ (Λ (ƛ (ƛ (` 1))))

k2-⊢ : ∅ ⊢ k2 ⦂ `∀ (`∀ body)
k2-⊢ = ⊢Λ (Λ (ƛ (ƛ (` 1))))
  (⊢Λ (ƛ (ƛ (` 1))) (⊢ƛ (⊢ƛ (⊢` (TermCtx.S TermCtx.Z)))))

-- k2 [ℕ ⇒ ℕ] [𝔹] g true, compiled as the source type applications are
run2 : Term 0
run2 = (tyApp (tyApp k2 (`∀ body) ℕ⇒ℕ) (ℕ⇒ℕ ⇒ ＇ zero ⇒ ℕ⇒ℕ) (‵ `𝔹)
          · g) · $ (κ𝔹 true)

run2-⊢ : ∅ ⊢ run2 ⦂ ℕ⇒ℕ
run2-⊢ = ⊢· (⊢· (⊢tyApp (⊢tyApp k2-⊢)) g-⊢) (⊢$ (κ𝔹 true))

-- the proxy the second binder's reveal leaves at ℕ ⇒ ℕ
p : ∀ {μ : Env∼ 2} → μ C.⊢ ℕ⇒ℕ ⇝ ℕ⇒ℕ
p = C.id (‵ `ℕ) C.↦ C.id (‵ `ℕ)

-- two allocations; g comes back under two proxies, not g
run2-result : outcome (eval 60 run2) ≡ just (2 , g ⟨ p ⟩ ⟨ p ⟩)
run2-result = refl

-- the payload sealed at α (the first binder's name) is g ⟨ p ⟩: the
-- second binder's reveal proxies the argument before α♯ seals it
run2-rules : evalRules 60 run2 ≡ just
  (ν-step ∷ β-Λ• ∷ ν-step ∷ β-∀• ∷ β-Λ• ∷ β-⇒ ∷ β-⇒ ∷ β ∷ β-⇒ ∷ β-⇒
    ∷ β-id ∷ β ∷ seal-unseal ∷ [])
run2-rules = refl

------------------------------------------------------------------------
-- Run 3: instantiation at a type variable seals twice
------------------------------------------------------------------------

-- ΛY. λz. (νβ:=Y. f β ⟨ β♯ → β♭ ⟩) · z
h : Term 0
h = Λ (ƛ (tyApp f X⇒X (＇ zero) · ` 0))

run3 : Term 0
run3 = tyApp h X⇒X ℕ⇒ℕ · g

run3-result : outcome (eval 40 run3) ≡ just (2 , g)
run3-result = refl
