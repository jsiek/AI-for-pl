module CrossPrograms where

-- File Charter:
--   * The source programs of the cross-precision free theorem for
--     ∀X. ∀Y. X ⇒ Y ⇒ X (`ParametricGraduality.cross-k`), with their
--     typing and precision derivations.
--   * `instK F T U ι` is `F [T] [U] (λx:ι. x) 3`.  The left program is
--     `F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3`; the less precise programs instantiate
--     Y at `★` (`dynK⊢`), X at `ℕ ⇒ ℕ` or `𝔹 ⇒ 𝔹`.
--   * `leftK⊑`: if F ⊑ F′ at ∀X. ∀Y. X ⇒ Y ⇒ X, then the left program is
--     more precise than `F′ [ℕ ⇒ ℕ] [★] (λx:ℕ. x) 3` (Y: ℕ ⊑ ★).
--   * `argᶜ ι`: the compiled first argument, `λx. x` under the cast that
--     compilation puts around an argument of type `ι ⇒ ι`.

open import Data.List using ([])
open import Data.Fin using (zero; suc)

open import Types
open import Primitives using (κℕ)
import Imprecision as I
open import Consistency using (refl∼; ？_; id; _∼_; symᶜ)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
import TermCtx
open import GradualTermImprecision
open import CastTerms using (Term; _⟨_⟩; ƛ_; `_)
open import EagerCast using (eager)

-- ∀X. ∀Y. X ⇒ Y ⇒ X
KAll : Ty 0
KAll = `∀ (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero))

-- its reflexive precision
reflK : I.idᵐ I.⊢ KAll ⊑ KAll
reflK = I.∀⊑∀ (I.∀⊑∀ (I.⇒⊑⇒ I.X⊑X (I.⇒⊑⇒ I.X⊑X I.X⊑X)))

ℕ⇒ℕ 𝔹⇒𝔹 : Ty 0
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ
𝔹⇒𝔹 = ‵ `𝔹 ⇒ ‵ `𝔹

-- λx:ι. x
idι : Base → GTerm 0
idι ι = G.ƛ ‵ ι ⇒ G.` 0

idι-⊢ : (ι : Base) → 0 ∣ [] ⊢ idι ι ⦂ ‵ ι ⇒ ‵ ι
idι-⊢ ι = G.⊢ƛ (G.⊢` TermCtx.Z)

-- F [T] [U] (λx:ι. x) 3
instK : GTerm 0 → Ty 0 → Ty 0 → Base → GTerm 0
instK F T U ι =
  ((F G.`[ T ]) G.`[ U ]) G.·[ 0 ] idι ι G.·[ 0 ] G.$ (κℕ 3)

-- ★ ∼ ℕ: the argument 3 where Y is ★
★∼ℕ : _∼_ {0} ★ (‵ `ℕ)
★∼ℕ = ？ (id (‵ `ℕ))

-- F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3
leftK⊢ : ∀ {F} → 0 ∣ [] ⊢ F ⦂ KAll
  → 0 ∣ [] ⊢ instK F ℕ⇒ℕ (‵ `ℕ) `ℕ ⦂ ℕ⇒ℕ
leftK⊢ F⊢ =
  G.⊢· (G.⊢· (G.⊢• (G.⊢• F⊢)) (idι-⊢ `ℕ) (refl∼ ℕ⇒ℕ))
    (G.⊢$ (κℕ 3)) (refl∼ (‵ `ℕ))

-- F [ι ⇒ ι] [★] (λx:ι. x) 3
dynK⊢ : ∀ {F} (ι : Base) → 0 ∣ [] ⊢ F ⦂ KAll
  → 0 ∣ [] ⊢ instK F (‵ ι ⇒ ‵ ι) ★ ι ⦂ ‵ ι ⇒ ‵ ι
dynK⊢ ι F⊢ =
  G.⊢· (G.⊢· (G.⊢• (G.⊢• F⊢)) (idι-⊢ ι) (refl∼ (‵ ι ⇒ ‵ ι)))
    (G.⊢$ (κℕ 3)) ★∼ℕ

-- the compiled first argument at ι
argᶜ : Base → Term 0
argᶜ ι = (ƛ (` 0)) ⟨ eager (symᶜ (refl∼ (‵ ι ⇒ ‵ ι))) ⟩

-- ℕ ⇒ ℕ ⊑ ℕ ⇒ ℕ, in any context
nn : ∀ {Δ} {μ : I.ImpEnv Δ} → μ I.⊢ ‵ `ℕ ⇒ ‵ `ℕ ⊑ ‵ `ℕ ⇒ ‵ `ℕ
nn = I.⇒⊑⇒ I.ι⊑ι I.ι⊑ι

-- F ⊑ F′ gives F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3 ⊑ F′ [ℕ ⇒ ℕ] [★] (λx:ℕ. x) 3
leftK⊑ : ∀ {F F′}
  → I.idᵐ ∣ [] ⊢ᴳ F ⊑ F′ ⦂ KAll ⊑ KAll ∶ reflK
  → I.idᵐ ∣ [] ⊢ᴳ instK F ℕ⇒ℕ (‵ `ℕ) `ℕ ⊑ instK F′ ℕ⇒ℕ ★ `ℕ
      ⦂ ℕ⇒ℕ ⊑ ℕ⇒ℕ ∶ nn
leftK⊑ F⊑ =
  ·⊑·ᴳ
    (·⊑·ᴳ
      ([]⊑[]ᴳ
        ([]⊑[]ᴳ F⊑ nn (I.∀⊑∀ (I.⇒⊑⇒ nn (I.⇒⊑⇒ I.X⊑X nn))))
        I.ι⊑★ (I.⇒⊑⇒ nn (I.⇒⊑⇒ I.ι⊑★ nn)))
      (ƛ⊑ƛᴳ {pA = I.ι⊑ι} (x⊑xᴳ Zⁱ)) (refl∼ ℕ⇒ℕ) (refl∼ ℕ⇒ℕ))
    (κ⊑κᴳ (κℕ 3)) (refl∼ (‵ `ℕ)) ★∼ℕ
