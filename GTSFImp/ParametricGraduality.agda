{-# OPTIONS --prop #-}

module ParametricGraduality where

-- File Charter:
--   * Graduality and parametricity composed, for closed programs: a
--     more precise program M, a less precise program M′ (the
--     "middle", `μ ∣ [] ⊢ᴳ M ⊑ M′`), and a program N related to M′ by
--     the parametricity relation (`ParamRelation.ℰ` at every stage, at
--     any type C under any closed interpretation ρ, so N may
--     instantiate type variables at other types and relations).
--   * `parametric-graduality-forward`: if M returns, then M′ returns,
--     and N returns a value related to M′'s at every stage.
--   * `parametric-graduality-backward`: if N returns (with N related to
--     M′ the other way round), then M′ returns a value related to N's
--     at every stage, and M returns or blames.
--   * `cross-k`: an instance at ∀X. ∀Y. X ⇒ Y ⇒ X with different type
--     arguments and precisions on the two ends (`CrossPrograms`): if
--     `F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3` returns, then
--     `F′ [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3` returns its first argument (as
--     compiled) up to identity wrappers, for every F ⊑ F′.
--   * Thin wrappers around `proof.Compose.ParametricGraduality`; each
--     takes `Resizing` as a hypothesis.

open import Data.List using ([])
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_)
open import Data.Sum using (_⊎_)

open import Types using (Ty; `𝔹)
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; Value; blame)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Elaborate using (compileᴱ)
open import Resizing using (Resizing; ∥_∥; _∧_; ∃ₚ-syntax)
open import ParamWorld using (World; 0≼; wkTy; wkTm; ∅ʷ)
import ParamRelation as PR
open import CrossPrograms
import proof.Compose.ParametricGraduality as P

------------------------------------------------------------------------
-- The composition
------------------------------------------------------------------------

-- If M ⊑ M′, N is related to M′ by parametricity, and M returns V, then
-- M′ returns some V′, and for every k, N returns a value N′ with V′ and
-- N′ related at stage k + 1.
parametric-graduality-forward : (res : Resizing) {μ : I.ImpEnv 0}
    {M M′ : GTerm 0} {A B : Ty 0} {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A) (M′⊢ : 0 ∣ [] ⊢ M′ ⦂ B)
  → ∀ {Δ} {ρ : PR.Interp res Δ 0 0} {C : Ty Δ} {N : Term 0}
  → (∀ k → PR.ℰ res k ∅ʷ ρ C (compileᴱ M′⊢) N)
  → ∀ {m} {χs : StoreChanges 0 m} {V : Term m}
  → compileᴱ M⊢ —↠[ χs ] V → Value V
  → ∃ₚ[ m′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 m′ ] ∃ₚ[ V′ ∈ Term m′ ]
      (∥ compileᴱ M′⊢ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
       ∧ (∀ k → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs″ ∈ StoreChanges 0 n₁ ]
                ∃ₚ[ N′ ∈ Term n₁ ]
                  (∥ N —↠[ χs″ ] N′ ∥ ∧ ∥ Value N′ ∥
                   ∧ ∃ₚ[ w ∈ World (suc k) m′ n₁ ]
                       PR.𝒱 res (suc k) w
                         (PR.wkᴵ res (0≼ m′) (0≼ n₁) ρ) C V′ N′)))
parametric-graduality-forward res prec M⊢ M′⊢ =
  P.forward res prec M⊢ M′⊢

-- If M ⊑ M′, N is related to M′ (N on the left) by parametricity, and
-- N returns W, then for every k, M′ returns a value related to W at
-- stage k + 1; and M returns a value or blames.
parametric-graduality-backward : (res : Resizing) {μ : I.ImpEnv 0}
    {M M′ : GTerm 0} {A B : Ty 0} {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A) (M′⊢ : 0 ∣ [] ⊢ M′ ⦂ B)
  → ∀ {Δ} {ρ : PR.Interp res Δ 0 0} {C : Ty Δ} {N : Term 0}
  → (∀ k → PR.ℰ res k ∅ʷ ρ C N (compileᴱ M′⊢))
  → ∀ {n} {χs : StoreChanges 0 n} {W : Term n}
  → N —↠[ χs ] W → Value W
  → (∀ k → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ]
             ∃ₚ[ V′ ∈ Term n₁ ]
               (∥ compileᴱ M′⊢ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
                ∧ ∃ₚ[ w ∈ World (suc k) n n₁ ]
                    PR.𝒱 res (suc k) w
                      (PR.wkᴵ res (0≼ n) (0≼ n₁) ρ) C W V′))
    ∧ ∥ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ] ∃[ V ]
           ((compileᴱ M⊢ —↠[ χsᴸ ] V) × Value V))
        ⊎ (∃[ m ] Σ[ χsᴸ ∈ StoreChanges 0 m ]
             (compileᴱ M⊢ —↠[ χsᴸ ] blame)) ∥
parametric-graduality-backward res prec M⊢ M′⊢ =
  P.backward res prec M⊢ M′⊢

------------------------------------------------------------------------
-- ∀X. ∀Y. X ⇒ Y ⇒ X across precisions and type arguments
------------------------------------------------------------------------

-- For every F ⊑ F′ at ∀X. ∀Y. X ⇒ Y ⇒ X: if F [ℕ ⇒ ℕ] [ℕ] (λx:ℕ. x) 3
-- returns, then F′ [𝔹 ⇒ 𝔹] [★] (λx:𝔹. x) 3 returns its compiled first
-- argument, up to identity wrappers at 𝔹 ⇒ 𝔹.
cross-k : (res : Resizing) {F F′ : GTerm 0}
  → I.idᵐ ∣ [] ⊢ᴳ F ⊑ F′ ⦂ KAll ⊑ KAll ∶ reflK
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ KAll) (F′⊢ : 0 ∣ [] ⊢ F′ ⦂ KAll)
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → compileᴱ (leftK⊢ F⊢) —↠[ χs ] W → Value W
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
      (∥ compileᴱ (dynK⊢ `𝔹 F′⊢) —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
       ∧ ∥ PR.IdWrap res (wkTy (0≼ n₁) 𝔹⇒𝔹) (wkTm (0≼ n₁) (argᶜ `𝔹))
             W′ ∥)
cross-k res = P.cross-k res
