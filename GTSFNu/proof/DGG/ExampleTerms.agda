module proof.DGG.ExampleTerms where

-- File Charter:
--   * Ports Cambridge26 Example 12 to the GTSFNu cast calculus.
--   * Records the two executable programs from that example (each type
--     application is the binder `Elaborate.tyApp` produces) and their
--     typing derivations.
--   * Uses Eval and OneStep to compute reduction traces that finish in
--     returned values, and checks the rule fired at each step.

open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (TyStore; store-empty)
open import TermCtx using (Z)
open import Consistency
  using (_⊢_∼_; _∼_; idᶜ; flipᵐ; instᵐ; genᵐ)
import Consistency as ∼
open import Coercion using (⌈_⌉)
open import Primitives
open import CastTerms
open import Reduction
open import Elaborate using (tyApp)
open import Eval using (step?; value?; evalRules; Rule)
open Rule
open import proof.Coercion using (⌈⌉-valid)
open import proof.CompileTyping using (⊢tyApp)
open import proof.LR.EagerCast using (Eager; e-id; e-↦; e-!; e-？;
  e-inst; e-gen)
import proof.DGG.OneStep as Step
open Step using
  (OneStep; Δ′; change; next; reduction; from-just-step; store-after;
   from-just-value)

------------------------------------------------------------------------
-- Shared closed instance of the schematic Cambridge26 terms
------------------------------------------------------------------------

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

ℕᵗ : Ty 0
ℕᵗ = ‵ `ℕ

X⇒X : Ty 1
X⇒X = ＇ 0 ⇒ ＇ 0

instance
  X∈X⇒X-instance : ∀ {Δ} → 0 ∈ᵗ (＇_ {suc Δ} 0 ⇒ ＇ 0)
  X∈X⇒X-instance = ∈-fun-left var-∈

polyId : Term 0
polyId = Λ (ƛ (` 0))

polyId-⊢ : ∅ ⊢ polyId ⦂ `∀ X⇒X
polyId-⊢ = ⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` Z))

c : Term 0
c = $ (κℕ 7)

c-⊢ : ∅ ⊢ c ⦂ ℕᵗ
c-⊢ = ⊢$ (κℕ 7)

X! : instᵐ (idᶜ {Δ = 0}) ⊢ ＇ 0 ∼ ★
X! = ∼.id (＇ 0) ∼.!

X? : genᵐ (idᶜ {Δ = 0}) ⊢ ★ ∼ ＇ 0
X? = ∼.？ (∼.id (＇ 0))

X?-inst-domain : flipᵐ (instᵐ (idᶜ {Δ = 0})) ⊢ ★ ∼ ＇ 0
X?-inst-domain = ∼.？ (∼.id (＇ 0))

X!-gen-domain : flipᵐ (genᵐ (idᶜ {Δ = 0})) ⊢ ＇ 0 ∼ ★
X!-gen-domain = ∼.id (＇ 0) ∼.!

ν̅α-α♯→α♭ : (`∀ X⇒X) ∼ (★ ⇒ ★)
ν̅α-α♯→α♭ = (∼.inst (X?-inst-domain ∼.↦ X!)) (λ ())

να-α!→α? : (★ ⇒ ★) ∼ (`∀ X⇒X)
να-α!→α? = (∼.gen (X!-gen-domain ∼.↦ X?)) (λ ())

-- both casts are in eager normal form, so their embeddings are valid
ν̅α-α♯→α♭-eager : Eager ν̅α-α♯→α♭
ν̅α-α♯→α♭-eager = e-inst (e-↦ (e-？ e-id) (e-! e-id))

να-α!→α?-eager : Eager να-α!→α?
να-α!→α?-eager = e-gen (e-↦ (e-! e-id) (e-？ e-id)) _

cast-⊢ : ∀ {M A B} {μ} {d : μ ⊢ A ∼ B}
  → ∅ ⊢ M ⦂ A → Eager d → ∅ ⊢ M ⟨ ⌈ d ⌉ ⟩ ⦂ B
cast-⊢ {d = d} M⊢ ed = ⊢⟨⟩ M⊢ ⌈ d ⌉ (⌈⌉-valid d ed)

------------------------------------------------------------------------
-- Cambridge26 Example 12: up and then down
------------------------------------------------------------------------

-- GTSFNu writes imprecision as source ⊑ target: the left term is more
-- precise, and the right term is less precise.

example12-right : Term 0
example12-right =
  tyApp ((polyId ⟨ ⌈ ν̅α-α♯→α♭ ⌉ ⟩) ⟨ ⌈ να-α!→α? ⌉ ⟩) X⇒X ℕᵗ · c

example12-right-⊢ : ∅ ⊢ example12-right ⦂ ℕᵗ
example12-right-⊢ =
  ⊢·
    (⊢tyApp (cast-⊢ (cast-⊢ polyId-⊢ ν̅α-α♯→α♭-eager)
      να-α!→α?-eager))
    c-⊢

example12-left : Term 0
example12-left = tyApp polyId X⇒X ℕᵗ · c

example12-left-⊢ : ∅ ⊢ example12-left ⦂ ℕᵗ
example12-left-⊢ = ⊢· (⊢tyApp polyId-⊢) c-⊢

------------------------------------------------------------------------
-- The rules fired by each run
------------------------------------------------------------------------

example12-right-rules : evalRules 100 example12-right ≡ just
  (β-ν̅ ∷ ν-step ∷ β-Λ• ∷ ν-step ∷ β-ν• ∷ β-⇒ ∷ β-⇒ ∷ β-⇒ ∷ β
    ∷ seal-unseal ∷ tag-untag ∷ seal-unseal ∷ [])
example12-right-rules = refl

example12-left-rules : evalRules 100 example12-left ≡ just
  (ν-step ∷ β-Λ• ∷ β-⇒ ∷ β ∷ seal-unseal ∷ [])
example12-left-rules = refl

------------------------------------------------------------------------
-- Checked one-step traces from Eval
------------------------------------------------------------------------

-- The helper record and conversion from executable `Maybe` results live in
-- proof.DGG.OneStep; each intermediate term is the computed next term.

------------------------------------------------------------------------
-- Right program: up through ν̅, down through ν, instantiate, and apply
------------------------------------------------------------------------

right₀ : Term 0
right₀ = example12-right

right-store₀ : TyStore 0
right-store₀ = store-empty

-- 1. β-ν̅ turns the ν̅ cast into a binder at ★.
right-step₀ : OneStep right-store₀ right₀
right-step₀ =
  from-just-step (step? right-store₀ right₀) refl

right₁ : Term (Δ′ right-step₀)
right₁ = next right-step₀

right-store₁ : TyStore (Δ′ right-step₀)
right-store₁ = store-after right-step₀

-- 2. ν-step allocates α := ★.
right-step₁ : OneStep right-store₁ right₁
right-step₁ =
  from-just-step (step? right-store₁ right₁) refl

right₂ : Term (Δ′ right-step₁)
right₂ = next right-step₁

right-store₂ : TyStore (Δ′ right-step₁)
right-store₂ = store-after right-step₁

-- 3. β-Λ• instantiates polyId at α.
right-step₂ : OneStep right-store₂ right₂
right-step₂ =
  from-just-step (step? right-store₂ right₂) refl

right₃ : Term (Δ′ right-step₂)
right₃ = next right-step₂

right-store₃ : TyStore (Δ′ right-step₂)
right-store₃ = store-after right-step₂

-- 4. ν-step allocates β := ℕ for the type application.
right-step₃ : OneStep right-store₃ right₃
right-step₃ =
  from-just-step (step? right-store₃ right₃) refl

right₄ : Term (Δ′ right-step₃)
right₄ = next right-step₃

right-store₄ : TyStore (Δ′ right-step₃)
right-store₄ = store-after right-step₃

-- 5. β-ν• instantiates the ν cast at β.
right-step₄ : OneStep right-store₄ right₄
right-step₄ =
  from-just-step (step? right-store₄ right₄) refl

right₅ : Term (Δ′ right-step₄)
right₅ = next right-step₄

right-store₅ : TyStore (Δ′ right-step₄)
right-store₅ = store-after right-step₄

-- 6. β-⇒ distributes the type application's reveal.
right-step₅ : OneStep right-store₅ right₅
right-step₅ =
  from-just-step (step? right-store₅ right₅) refl

right₆ : Term (Δ′ right-step₅)
right₆ = next right-step₅

right-store₆ : TyStore (Δ′ right-step₅)
right-store₆ = store-after right-step₅

-- 7. β-⇒ distributes the ν body's cast.
right-step₆ : OneStep right-store₆ right₆
right-step₆ =
  from-just-step (step? right-store₆ right₆) refl

right₇ : Term (Δ′ right-step₆)
right₇ = next right-step₆

right-store₇ : TyStore (Δ′ right-step₆)
right-store₇ = store-after right-step₆

-- 8. β-⇒ distributes the ν̅ body's cast.
right-step₇ : OneStep right-store₇ right₇
right-step₇ =
  from-just-step (step? right-store₇ right₇) refl

right₈ : Term (Δ′ right-step₇)
right₈ = next right-step₇

right-store₈ : TyStore (Δ′ right-step₇)
right-store₈ = store-after right-step₇

-- 9. β substitutes the wrapped argument.
right-step₈ : OneStep right-store₈ right₈
right-step₈ =
  from-just-step (step? right-store₈ right₈) refl

right₉ : Term (Δ′ right-step₈)
right₉ = next right-step₈

right-store₉ : TyStore (Δ′ right-step₈)
right-store₉ = store-after right-step₈

-- 10. seal-unseal cancels the α round trip.
right-step₉ : OneStep right-store₉ right₉
right-step₉ =
  from-just-step (step? right-store₉ right₉) refl

right₁₀ : Term (Δ′ right-step₉)
right₁₀ = next right-step₉

right-store₁₀ : TyStore (Δ′ right-step₉)
right-store₁₀ = store-after right-step₉

-- 11. tag-untag cancels the β tag.
right-step₁₀ : OneStep right-store₁₀ right₁₀
right-step₁₀ =
  from-just-step (step? right-store₁₀ right₁₀) refl

right₁₁ : Term (Δ′ right-step₁₀)
right₁₁ = next right-step₁₀

right-store₁₁ : TyStore (Δ′ right-step₁₀)
right-store₁₁ = store-after right-step₁₀

-- 12. seal-unseal cancels the β round trip.
right-step₁₁ : OneStep right-store₁₁ right₁₁
right-step₁₁ =
  from-just-step (step? right-store₁₁ right₁₁) refl

right-final : Term (Δ′ right-step₁₁)
right-final = next right-step₁₁

right-final-is-7 : right-final ≡ $ (κℕ 7)
right-final-is-7 = refl

right-final-value : Value right-final
right-final-value = from-just-value (value? right-final) refl

right-changes : StoreChanges 0 (Δ′ right-step₁₁)
right-changes =
  change right-step₀ ∷ change right-step₁ ∷ change right-step₂ ∷
  change right-step₃ ∷ change right-step₄ ∷ change right-step₅ ∷
  change right-step₆ ∷ change right-step₇ ∷ change right-step₈ ∷
  change right-step₉ ∷ change right-step₁₀ ∷ change right-step₁₁ ∷ []

example12-right-reduction :
  example12-right —↠[ right-changes ] right-final
example12-right-reduction =
  ↠-step (reduction right-step₀) (
  ↠-step (reduction right-step₁) (
  ↠-step (reduction right-step₂) (
  ↠-step (reduction right-step₃) (
  ↠-step (reduction right-step₄) (
  ↠-step (reduction right-step₅) (
  ↠-step (reduction right-step₆) (
  ↠-step (reduction right-step₇) (
  ↠-step (reduction right-step₈) (
  ↠-step (reduction right-step₉) (
  ↠-step (reduction right-step₁₀) (
  ↠-step (reduction right-step₁₁) (
  ↠-refl))))))))))))

------------------------------------------------------------------------
-- Left program: ordinary polymorphic identity instantiated at ℕ
------------------------------------------------------------------------

left₀ : Term 0
left₀ = example12-left

left-store₀ : TyStore 0
left-store₀ = store-empty

-- 1. ν-step allocates α := ℕ.
left-step₀ : OneStep left-store₀ left₀
left-step₀ =
  from-just-step (step? left-store₀ left₀) refl

left₁ : Term (Δ′ left-step₀)
left₁ = next left-step₀

left-store₁ : TyStore (Δ′ left-step₀)
left-store₁ = store-after left-step₀

-- 2. β-Λ• instantiates polyId at α.
left-step₁ : OneStep left-store₁ left₁
left-step₁ =
  from-just-step (step? left-store₁ left₁) refl

left₂ : Term (Δ′ left-step₁)
left₂ = next left-step₁

left-store₂ : TyStore (Δ′ left-step₁)
left-store₂ = store-after left-step₁

-- 3. β-⇒ distributes the reveal.
left-step₂ : OneStep left-store₂ left₂
left-step₂ =
  from-just-step (step? left-store₂ left₂) refl

left₃ : Term (Δ′ left-step₂)
left₃ = next left-step₂

left-store₃ : TyStore (Δ′ left-step₂)
left-store₃ = store-after left-step₂

-- 4. β substitutes the sealed argument.
left-step₃ : OneStep left-store₃ left₃
left-step₃ =
  from-just-step (step? left-store₃ left₃) refl

left₄ : Term (Δ′ left-step₃)
left₄ = next left-step₃

left-store₄ : TyStore (Δ′ left-step₃)
left-store₄ = store-after left-step₃

-- 5. seal-unseal exposes the value.
left-step₄ : OneStep left-store₄ left₄
left-step₄ =
  from-just-step (step? left-store₄ left₄) refl

left-final : Term (Δ′ left-step₄)
left-final = next left-step₄

left-final-is-7 : left-final ≡ $ (κℕ 7)
left-final-is-7 = refl

left-final-value : Value left-final
left-final-value = from-just-value (value? left-final) refl

left-changes : StoreChanges 0 (Δ′ left-step₄)
left-changes =
  change left-step₀ ∷ change left-step₁ ∷ change left-step₂ ∷
  change left-step₃ ∷ change left-step₄ ∷ []

example12-left-reduction :
  example12-left —↠[ left-changes ] left-final
example12-left-reduction =
  ↠-step (reduction left-step₀) (
  ↠-step (reduction left-step₁) (
  ↠-step (reduction left-step₂) (
  ↠-step (reduction left-step₃) (
  ↠-step (reduction left-step₄) (
  ↠-refl)))))
