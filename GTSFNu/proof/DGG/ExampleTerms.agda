module proof.DGG.ExampleTerms where

-- File Charter:
--   * Ports Cambridge26 Example 12 to the GTSFImp cast calculus.
--   * Records the two executable programs from that example and their typing
--     derivations.
--   * Uses Eval and OneStep to compute reduction traces that finish in
--     returned values.

open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TyStore using (TyStore; store-empty)
open import TermCtx using (Z)
open import Consistency
  using (_⊢_∼_; _∼_; idᶜ; flipᵐ; instᵐ; genᵐ; extᵐ; renameEnv∼; wk↪ᵗ;
         X♯)
import Consistency as ∼
open import Coercion
open import Primitives
open import CastTerms
open import Compile using (cast)
open import Reduction
open import Eval using (step?; value?)
import proof.DGG.OneStep as Step
open Step using
  (OneStep; Δ′; reduction; from-just-step; store-after;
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

  -- the seals below are at closed modes, where the mode proof is `refl`
  X♯-refl : X♯ ≡ X♯
  X♯-refl = refl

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

------------------------------------------------------------------------
-- Cambridge26 Example 12: up and then down
------------------------------------------------------------------------

-- GTSFImp writes imprecision as source ⊑ target: the left term is more
-- precise, and the right term is less precise.

example12-right : Term 0
example12-right =
  (((polyId ⟨ ⌈ ν̅α-α♯→α♭ ⌉ ⟩) ⟨ ⌈ να-α!→α? ⌉ ⟩)
    ⦂∀ X⇒X [ ℕᵗ ]) · c

example12-right-⊢ : ∅ ⊢ example12-right ⦂ ℕᵗ
example12-right-⊢ =
  ⊢·
    (⊢• (cast (cast polyId-⊢ ν̅α-α♯→α♭) να-α!→α?))
    c-⊢

example12-left : Term 0
example12-left = (polyId ⦂∀ X⇒X [ ℕᵗ ]) · c

example12-left-⊢ : ∅ ⊢ example12-left ⦂ ℕᵗ
example12-left-⊢ = ⊢· (⊢• polyId-⊢) c-⊢

------------------------------------------------------------------------
-- Checked one-step traces from Eval
------------------------------------------------------------------------

-- The helper record and conversion from executable `Maybe` results live in
-- proof.DGG.OneStep; this module keeps the concrete Example 12 traces.

------------------------------------------------------------------------
-- Right program: up through ν̅, down through ν, instantiate, and apply
------------------------------------------------------------------------

right₀ : Term 0
right₀ =
  ((((Λ (ƛ (` 0)))
    ⟨ (inst_ {μ = idᶜ {Δ = 0}} ⦃ z∈A = ∈-fun-left var-∈ ⦄
        (⌈ X?-inst-domain ⌉ ↦ ⌈ X! ⌉)
        (λ ())) ⟩)
    ⟨ (gen_ {μ = idᶜ {Δ = 0}} ⦃ z∈B = ∈-fun-left var-∈ ⦄
        (⌈ X!-gen-domain ⌉ ↦ ⌈ X? ⌉) (λ ())) ⟩)
    ⦂∀ (＇ 0 ⇒ ＇ 0) [ ‵ `ℕ ]) · $ (κℕ 7)

right-store₀ : TyStore 0
right-store₀ = store-empty

-- 1. β-inst for the ν̅α.α♯→α♭ cast.
right-step₀ : OneStep right-store₀ right₀
right-step₀ = from-just-step (step? right-store₀ right₀) refl

right₁ : Term (Δ′ right-step₀)
right₁ =
  ((((Λ (ƛ (` 0))) ⦂∀ (＇ 0 ⇒ ＇ 0) [ ＇ 0 ])
      ⟨ (0 ♯ ★ ↦ _♭_ {μ = sealᵐ {1}} 0 ★) ⟩
      ⟨ id {μ = flipᵐ (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))} ★ ↦
        id {μ = renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})} ★ ⟩
      ⟨ (gen_ {μ = extᵐ (idᶜ {Δ = 0})}
          ⦃ z∈B = ∈-fun-left var-∈ ⦄
          ((id {μ = flipᵐ (genᵐ (extᵐ (idᶜ {Δ = 0})))} (＇ 0) !)
            ↦
           (？_ {μ = genᵐ (extᵐ (idᶜ {Δ = 0}))} (id (＇ 0))))
          (λ ())) ⟩)
    ⦂∀ (＇ 0 ⇒ ＇ 0) [ ‵ `ℕ ]) · $ (κℕ 7)

right-store₁ : TyStore (Δ′ right-step₀)
right-store₁ = store-after right-step₀

-- 2. β-Λ under the first reveal and cast wrappers.
right-step₁ : OneStep right-store₁ right₁
right-step₁ = from-just-step (step? right-store₁ right₁) refl

right₂ : Term (Δ′ right-step₁)
right₂ =
  (((((ƛ (` 0))
    ⟨ (0 ♯ (＇ 1) ↦ _♭_ {μ = sealᵐ {2}} 0 (＇ 1)) ⟩)
    ⟨ (1 ♯ ★ ↦ _♭_ {μ = extᵐ (sealᵐ {1})} 1 ★) ⟩)
    ⟨ id {μ = flipᵐ (applyEnv (bind (＇ 0))
        (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ↦
      id {μ = applyEnv (bind (＇ 0))
        (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))} ★ ⟩)
    ⟨ (gen_ {μ = extᵐ (extᵐ (idᶜ {Δ = 0}))}
        ⦃ z∈B = ∈-fun-left var-∈ ⦄
        ((id {μ = flipᵐ (genᵐ (extᵐ (extᵐ (idᶜ {Δ = 0}))))}
            (＇ 0) !)
          ↦
         (？_ {μ = genᵐ (extᵐ (extᵐ (idᶜ {Δ = 0})))} (id (＇ 0))))
        (λ ())) ⟩
    ⦂∀ (＇ 0 ⇒ ＇ 0) [ ‵ `ℕ ]) · $ (κℕ 7)

right-store₂ : TyStore (Δ′ right-step₁)
right-store₂ = store-after right-step₁

-- 3. β-gen for the να.α!→α? cast at the ℕ instantiation.
right-step₂ : OneStep right-store₂ right₂
right-step₂ = from-just-step (step? right-store₂ right₂) refl

right₃ : Term (Δ′ right-step₂)
right₃ =
  ((((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    ⟨ (2 ♯ ★ ↦ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★) ⟩)
    ⟨ id {μ = flipᵐ (renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))))} ★ ↦
      id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ (id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) !)
      ↦ (？_ {μ = genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0})))}
        (id (＇ 0))) ⟩)
    ⟨ (0 ♯ (‵ `ℕ) ↦ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ)) ⟩)
    · $ (κℕ 7)

right-store₃ : TyStore (Δ′ right-step₂)
right-store₃ = store-after right-step₂

-- 4. β-⇒ distributes the outer function reveal.
right-step₃ : OneStep right-store₃ right₃
right-step₃ = from-just-step (step? right-store₃ right₃) refl

right₄ : Term (Δ′ right-step₃)
right₄ =
  (((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    ⟨ (2 ♯ ★ ↦ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★) ⟩)
    ⟨ id {μ = flipᵐ (renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))))} ★ ↦
      id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ (id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) !)
      ↦ (？_ {μ = genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0})))}
        (id (＇ 0))) ⟩)
    · ($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₄ : TyStore (Δ′ right-step₃)
right-store₄ = store-after right-step₃

-- 5. β-⇒ pushes the first function cast to the argument/result.
right-step₄ : OneStep right-store₄ right₄
right-step₄ = from-just-step (step? right-store₄ right₄) refl

right₅ : Term (Δ′ right-step₄)
right₅ =
  (((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    ⟨ (2 ♯ ★ ↦ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★) ⟩)
    ⟨ id {μ = flipᵐ (renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))))} ★ ↦
      id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    · (($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
      ⟨ id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) ! ⟩))
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₅ : TyStore (Δ′ right-step₄)
right-store₅ = store-after right-step₄

-- 6. β-⇒ pushes the second function cast to the argument/result.
right-step₅ : OneStep right-store₅ right₅
right-step₅ = from-just-step (step? right-store₅ right₅) refl

right₆ : Term (Δ′ right-step₅)
right₆ =
  (((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    ⟨ (2 ♯ ★ ↦ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★) ⟩)
    · ((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
      ⟨ id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) ! ⟩)
      ⟨ id {μ = flipᵐ (renameEnv∼ wk↪ᵗ
          (applyEnv (bind (＇ 0))
            (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0}))))} ★ ⟩))
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₆ : TyStore (Δ′ right-step₅)
right-store₆ = store-after right-step₅

-- 7. β-id removes an administrative identity cast from the argument.
right-step₆ : OneStep right-store₆ right₆
right-step₆ = from-just-step (step? right-store₆ right₆) refl

right₇ : Term (Δ′ right-step₆)
right₇ =
  (((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    ⟨ (2 ♯ ★ ↦ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★) ⟩)
    · (($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
      ⟨ id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) ! ⟩))
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₇ : TyStore (Δ′ right-step₆)
right-store₇ = store-after right-step₆

-- 8. β-⇒ distributes the next function reveal.
right-step₇ : OneStep right-store₇ right₇
right-step₇ = from-just-step (step? right-store₇ right₇) refl

right₈ : Term (Δ′ right-step₇)
right₈ =
  (((((ƛ (` 0))
    ⟨ (1 ♯ (＇ 2) ↦ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2)) ⟩)
    · ((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
      ⟨ id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) ! ⟩)
      ⟨ _♯_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩))
    ⟨ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₈ : TyStore (Δ′ right-step₇)
right-store₈ = store-after right-step₇

-- 9. β-⇒ distributes the innermost function reveal.
right-step₈ : OneStep right-store₈ right₈
right-step₈ = from-just-step (step? right-store₈ right₈) refl

right₉ : Term (Δ′ right-step₈)
right₉ =
  (((((ƛ (` 0))
    · (((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
      ⟨ id {μ = flipᵐ (genᵐ
          (applyEnv (bind (＇ 0))
            (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
        (＇ 0) ! ⟩)
      ⟨ _♯_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
      ⟨ _♯_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2) ⟩))
    ⟨ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2) ⟩)
    ⟨ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₉ : TyStore (Δ′ right-step₈)
right-store₉ = store-after right-step₈

-- 10. β substitutes the fully wrapped argument into the identity body.
right-step₉ : OneStep right-store₉ right₉
right-step₉ = from-just-step (step? right-store₉ right₉) refl

right₁₀ : Term (Δ′ right-step₉)
right₁₀ =
  ((((((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
    ⟨ id {μ = flipᵐ (genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
      (＇ 0) ! ⟩)
    ⟨ _♯_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ _♯_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2) ⟩)
    ⟨ _♭_ {μ = extᵐ (sealᵐ {2})} 1 (＇ 2) ⟩)
    ⟨ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₁₀ : TyStore (Δ′ right-step₉)
right-store₁₀ = store-after right-step₉

-- 11. seal-unseal cancels one abstract-boundary round trip.
right-step₁₀ : OneStep right-store₁₀ right₁₀
right-step₁₀ = from-just-step (step? right-store₁₀ right₁₀) refl

right₁₁ : Term (Δ′ right-step₁₀)
right₁₁ =
  ((((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
    ⟨ id {μ = flipᵐ (genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
      (＇ 0) ! ⟩)
    ⟨ _♯_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ _♭_ {μ = extᵐ (extᵐ (sealᵐ {1}))} 2 ★ ⟩)
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₁₁ : TyStore (Δ′ right-step₁₀)
right-store₁₁ = store-after right-step₁₀

-- 12. seal-unseal cancels the next abstract-boundary round trip.
right-step₁₁ : OneStep right-store₁₁ right₁₁
right-step₁₁ = from-just-step (step? right-store₁₁ right₁₁) refl

right₁₂ : Term (Δ′ right-step₁₁)
right₁₂ =
  (((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
    ⟨ id {μ = flipᵐ (genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
      (＇ 0) ! ⟩)
    ⟨ id {μ = renameEnv∼ wk↪ᵗ
        (applyEnv (bind (＇ 0))
          (renameEnv∼ wk↪ᵗ (idᶜ {Δ = 0})))} ★ ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩)
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₁₂ : TyStore (Δ′ right-step₁₁)
right-store₁₂ = store-after right-step₁₁

-- 13. β-id removes the remaining administrative identity cast.
right-step₁₂ : OneStep right-store₁₂ right₁₂
right-step₁₂ = from-just-step (step? right-store₁₂ right₁₂) refl

right₁₃ : Term (Δ′ right-step₁₂)
right₁₃ =
  ((($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
    ⟨ id {μ = flipᵐ (genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0}))))}
      (＇ 0) ! ⟩)
    ⟨ ？_ {μ = genᵐ
        (applyEnv (bind (＇ 0))
          (applyEnv (bind ★) (idᶜ {Δ = 0})))}
      (id (＇ 0)) ⟩)
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₁₃ : TyStore (Δ′ right-step₁₂)
right-store₁₃ = store-after right-step₁₂

-- 14. tag-untag cancels the matching variable-ground tag pair.
right-step₁₃ : OneStep right-store₁₃ right₁₃
right-step₁₃ = from-just-step (step? right-store₁₃ right₁₃) refl

right₁₄ : Term (Δ′ right-step₁₃)
right₁₄ =
  ($ (κℕ 7) ⟨ _♯_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩)
  ⟨ _♭_ {μ = sealᵐ {3}} 0 (‵ `ℕ) ⟩

right-store₁₄ : TyStore (Δ′ right-step₁₃)
right-store₁₄ = store-after right-step₁₃

-- 15. seal-unseal exposes the original natural-number value.
right-step₁₄ : OneStep right-store₁₄ right₁₄
right-step₁₄ = from-just-step (step? right-store₁₄ right₁₄) refl

right-final : Term (Δ′ right-step₁₄)
right-final = $ (κℕ 7)

right-final-is-7 : right-final ≡ $ (κℕ 7)
right-final-is-7 = refl

right-final-value : Value right-final
right-final-value = from-just-value (value? right-final) refl

right-changes : StoreChanges 0 (Δ′ right-step₁₄)
right-changes =
  bind ★ ∷ bind (＇ 0) ∷ bind (‵ `ℕ) ∷
  keep ∷ keep ∷ keep ∷ keep ∷ keep ∷ keep ∷
  keep ∷ keep ∷ keep ∷ keep ∷ keep ∷ keep ∷ []

example12-right-reduction : example12-right —↠[ right-changes ] right-final
example12-right-reduction =
  right₀
  —→[ bind ★ ]⟨ reduction right-step₀ ⟩
  right₁
  —→[ bind (＇ 0) ]⟨ reduction right-step₁ ⟩
  right₂
  —→[ bind (‵ `ℕ) ]⟨ reduction right-step₂ ⟩
  right₃
  —→[ keep ]⟨ reduction right-step₃ ⟩
  right₄
  —→[ keep ]⟨ reduction right-step₄ ⟩
  right₅
  —→[ keep ]⟨ reduction right-step₅ ⟩
  right₆
  —→[ keep ]⟨ reduction right-step₆ ⟩
  right₇
  —→[ keep ]⟨ reduction right-step₇ ⟩
  right₈
  —→[ keep ]⟨ reduction right-step₈ ⟩
  right₉
  —→[ keep ]⟨ reduction right-step₉ ⟩
  right₁₀
  —→[ keep ]⟨ reduction right-step₁₀ ⟩
  right₁₁
  —→[ keep ]⟨ reduction right-step₁₁ ⟩
  right₁₂
  —→[ keep ]⟨ reduction right-step₁₂ ⟩
  right₁₃
  —→[ keep ]⟨ reduction right-step₁₃ ⟩
  right₁₄
  —→[ keep ]⟨ reduction right-step₁₄ ⟩
  right-final ∎[]

------------------------------------------------------------------------
-- Left program: ordinary polymorphic identity instantiated at ℕ
------------------------------------------------------------------------

left₀ : Term 0
left₀ = ((Λ (ƛ (` 0))) ⦂∀ (＇ 0 ⇒ ＇ 0) [ ‵ `ℕ ]) · $ (κℕ 7)

left-store₀ : TyStore 0
left-store₀ = store-empty

-- 1. β-Λ allocates the ℕ representation for the type application.
left-step₀ : OneStep left-store₀ left₀
left-step₀ = from-just-step (step? left-store₀ left₀) refl

left₁ : Term (Δ′ left-step₀)
left₁ =
  ((ƛ (` 0)) ⟨ 0 ♯ (‵ `ℕ) ↦ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩)
    · $ (κℕ 7)

left-store₁ : TyStore (Δ′ left-step₀)
left-store₁ = store-after left-step₀

-- 2. β-⇒ distributes the generated reveal across application.
left-step₁ : OneStep left-store₁ left₁
left-step₁ = from-just-step (step? left-store₁ left₁) refl

left₂ : Term (Δ′ left-step₁)
left₂ =
  ((ƛ (` 0)) ·
    (($ (κℕ 7)) ⟨ _♯_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩))
  ⟨ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩

left-store₂ : TyStore (Δ′ left-step₁)
left-store₂ = store-after left-step₁

-- 3. β substitutes the sealed argument into the identity body.
left-step₂ : OneStep left-store₂ left₂
left-step₂ = from-just-step (step? left-store₂ left₂) refl

left₃ : Term (Δ′ left-step₂)
left₃ =
  (($ (κℕ 7)) ⟨ _♯_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩)
  ⟨ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩

left-store₃ : TyStore (Δ′ left-step₂)
left-store₃ = store-after left-step₂

-- 4. seal-unseal exposes the natural-number value.
left-step₃ : OneStep left-store₃ left₃
left-step₃ = from-just-step (step? left-store₃ left₃) refl

left-final : Term (Δ′ left-step₃)
left-final = $ (κℕ 7)

left-final-is-7 : left-final ≡ $ (κℕ 7)
left-final-is-7 = refl

left-final-value : Value left-final
left-final-value = from-just-value (value? left-final) refl

left-changes : StoreChanges 0 (Δ′ left-step₃)
left-changes =
  bind (‵ `ℕ) ∷ keep ∷ keep ∷ keep ∷ []

example12-left-reduction : example12-left —↠[ left-changes ] left-final
example12-left-reduction =
  ((Λ (ƛ (` 0))) ⦂∀ (＇ 0 ⇒ ＇ 0) [ ‵ `ℕ ]) · $ (κℕ 7)
  —→[ bind (‵ `ℕ) ]⟨ reduction left-step₀ ⟩
  ((ƛ (` 0)) ⟨ 0 ♯ (‵ `ℕ) ↦ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩)
    · $ (κℕ 7)
  —→[ keep ]⟨ reduction left-step₁ ⟩
  ((ƛ (` 0)) · (($ (κℕ 7)) ⟨ _♯_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩))
  ⟨ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩
  —→[ keep ]⟨ reduction left-step₂ ⟩
  (($ (κℕ 7)) ⟨ _♯_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩)
  ⟨ _♭_ {μ = sealᵐ {1}} 0 (‵ `ℕ) ⟩
  —→[ keep ]⟨ reduction left-step₃ ⟩
  $ (κℕ 7) ∎[]
