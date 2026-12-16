module proof.TypeSafety.Preservation where

-- File Charter:
--   * Type preservation for GTSFNu pure and store-changing reduction.
--   * Proves store validity for the generated reveal/conceal coercions
--     that compilation puts on a binder (`reveal-valid`), and the type
--     equation of the reveal at the binder's name (`replace-zero-open`).
--   * Exposes one-step and store-changing multi-step preservation for closed
--     terms.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List using ([])
open import Data.Nat using (suc)
open import Data.Product using (_,_)
open import Data.Vec using (_∷_)
import Data.Fin as Fin
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality
  using (_≢_; cong; sym; trans)
  renaming (subst to subst≡)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore
open import TermCtx hiding (_∋_⦂_)
open import Consistency
open import Coercion
open import Primitives
open import CastTerms
open import Reduction
open import proof.Coercion using (⌈⌉-valid)
open import proof.LR.EagerCast using (Eager; e-id; e-↦; e-∀)
open import proof.TypeInTermSubst
open import proof.TermInTermSubst

------------------------------------------------------------------------
-- Validity of the generated reveal and conceal
------------------------------------------------------------------------

mutual
  reveal-valid : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {X R}
      (B : Ty Δ) ⦃ m : μ ‼ X ≡ X♯ ⦄
    → Σ ∋ X ⦂ R
    → Σ ⊢♯ 〖_,_↑_〗 {μ = μ} X R B ⦃ m ⦄
  reveal-valid {X = X} (＇ Y) X∈ with X ≟ Y
  reveal-valid {X = X} (＇ .X) X∈ | yes refl = ♯-unseal X∈
  reveal-valid {X = X} (＇ Y) X∈ | no X≠Y = ♯-id
  reveal-valid (‵ ι) X∈ = ♯-id
  reveal-valid ★ X∈ = ♯-id
  reveal-valid {μ = μ} {X = X} (A ⇒ B) ⦃ m ⦄ X∈ =
    ♯-↦ (conceal-valid {μ = flipᵐ μ} A ⦃ flip-X♯ μ X m ⦄ X∈)
      (reveal-valid {μ = μ} B X∈)
  reveal-valid {μ = μ} (`∀ B) ⦃ m ⦄ X∈ =
    ♯-∀ (reveal-valid {μ = extᵐ μ} B ⦃ m ⦄ (S-lift∋ X∈ refl))

  conceal-valid : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {X R}
      (B : Ty Δ) ⦃ m : μ ‼ X ≡ X♯ ⦄
    → Σ ∋ X ⦂ R
    → Σ ⊢♯ makeConceal {μ = μ} X R B ⦃ m ⦄
  conceal-valid {X = X} (＇ Y) X∈ with X ≟ Y
  conceal-valid {X = X} (＇ .X) X∈ | yes refl = ♯-seal X∈
  conceal-valid {X = X} (＇ Y) X∈ | no X≠Y = ♯-id
  conceal-valid (‵ ι) X∈ = ♯-id
  conceal-valid ★ X∈ = ♯-id
  conceal-valid {μ = μ} {X = X} (A ⇒ B) ⦃ m ⦄ X∈ =
    ♯-↦ (reveal-valid {μ = flipᵐ μ} A ⦃ flip-X♯ μ X m ⦄ X∈)
      (conceal-valid {μ = μ} B X∈)
  conceal-valid {μ = μ} (`∀ B) ⦃ m ⦄ X∈ =
    ♯-∀ (conceal-valid {μ = extᵐ μ} B ⦃ m ⦄ (S-lift∋ X∈ refl))

eager-idᵍ : ∀ {Δ} {μ : Env∼ Δ} {G : Ty Δ} (Gᵍ : Ground G)
  → Eager (idᵍ {μ = μ} Gᵍ)
eager-idᵍ ★⇒★ = e-↦ e-id e-id
eager-idᵍ (‵ ι) = e-id
eager-idᵍ (＇ X) = e-id
eager-idᵍ ∀★ = e-∀ e-id

replaceEnv : ∀ {Δ} → TyVar Δ → Ty Δ → Δ ⇒ˢ Δ
replaceEnv X R Y with X ≟ Y
replaceEnv X R .X | yes refl = R
replaceEnv X R Y | no X≠Y = ＇ Y

replaceEnv-ext : ∀ {Δ} (X : TyVar Δ) (R : Ty Δ)
    (Y : TyVar (suc Δ))
  → replaceEnv (Fin.suc X) (⇑ᵗ R) Y ≡ extsᵗ (replaceEnv X R) Y
replaceEnv-ext X R Fin.zero = refl
replaceEnv-ext X R (Fin.suc Y) with X ≟ Y
replaceEnv-ext X R (Fin.suc .X) | yes refl = refl
replaceEnv-ext X R (Fin.suc Y) | no X≠Y = refl

replaceTy-subst : ∀ {Δ} (X : TyVar Δ) (R B : Ty Δ)
  → replaceTy X R B ≡ substᵗ (replaceEnv X R) B
replaceTy-subst X R (＇ Y) with X ≟ Y
replaceTy-subst X R (＇ .X) | yes refl = refl
replaceTy-subst X R (＇ Y) | no X≠Y = refl
replaceTy-subst X R (‵ ι) = refl
replaceTy-subst X R ★ = refl
replaceTy-subst X R (A ⇒ B)
  rewrite replaceTy-subst X R A | replaceTy-subst X R B = refl
replaceTy-subst X R (`∀ B) =
  cong `∀
    (trans (replaceTy-subst (Fin.suc X) (⇑ᵗ R) B)
      (substᵗ-cong B (replaceEnv-ext X R)))

replace-zero-open : ∀ {Δ} (B : Ty (suc Δ)) (C : Ty Δ)
  → replaceTy Fin.zero (⇑ᵗ C) B ≡ ⇑ᵗ (B [ C ]ᵗ)
replace-zero-open B C =
  trans (replaceTy-subst Fin.zero (⇑ᵗ C) B)
    (trans (substᵗ-cong B env-eq)
      (sym (renameᵗ-subst Fin.suc (singleSubᵗ C) B)))
  where
  env-eq : ∀ X
    → replaceEnv Fin.zero (⇑ᵗ C) X ≡
      renameᵗ Fin.suc (singleSubᵗ C X)
  env-eq Fin.zero = refl
  env-eq (Fin.suc X) = refl

------------------------------------------------------------------------
-- Validity of the coercions produced by reduction
------------------------------------------------------------------------

change-valid : ∀ {Δ Δ′} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : μ ⊢ A ⇝ B}
    (chi : StoreChange Δ Δ′)
  → Σ ⊢♯ c
  → chi ▷ˢ Σ ⊢♯ chi ▷ᶜ c
change-valid keep c⊢ = c⊢
change-valid (bind C) c⊢ =
  ⊢♯-rename (λ X → refl) StoreRename-suc-bind c⊢

change-validᵇ : ∀ {Δ Δ′} {Σ : TyStore Δ} {A : Ty Δ}
    {μ : Env∼ (suc Δ)} {C B : Ty (suc Δ)} {c : μ ⊢ C ⇝ B}
    (chi : StoreChange Δ Δ′)
  → store-bind Σ A ⊢♯ c
  → store-bind (chi ▷ˢ Σ) (chi ▷ᵗ A) ⊢♯ applyCoercionᵇ chi c
change-validᵇ keep c⊢ = c⊢
change-validᵇ {μ = v ∷ μ} (bind D) c⊢ =
  ⊢♯-rename {μ′ = v ∷ extᵐ μ} (applyEnvᵇ-eq v μ)
    (StoreRename-ext-bind StoreRename-suc-bind) c⊢

change-shiftᵇ : ∀ {Δ Δ′} (chi : StoreChange Δ Δ′) {D : Ty (suc Δ)}
    {B : Ty Δ}
  → D ≡ ⇑ᵗ B
  → chi ▷ᵇ D ≡ ⇑ᵗ (chi ▷ᵗ B)
change-shiftᵇ keep eq = eq
change-shiftᵇ (bind C) {B = B} refl = renameᵗ-shift Fin.suc B

------------------------------------------------------------------------
-- Pure reduction
------------------------------------------------------------------------

pure-preservation : ∀ {Δ} {Σ : TyStore Δ} {M N : Term Δ} {A}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —→ N
  → ⟨ Δ , Σ , [] ⟩ ⊢ N ⦂ A
pure-preservation (⊢⊕ addℕ (⊢$ (κℕ m)) (⊢$ (κℕ n)))
    (δ-⊕ δ-add) = ⊢$ _
pure-preservation (⊢⊕ and𝔹 (⊢$ (κ𝔹 b)) (⊢$ (κ𝔹 c)))
    (δ-⊕ δ-and) = ⊢$ _
pure-preservation (⊢· (⊢ƛ N⊢) V⊢) (β vV) =
  typing-single-subst N⊢ V⊢
pure-preservation (⊢⟨⟩ V⊢ (id a) c⊢) (β-id vV) = V⊢
pure-preservation
    (⊢· (⊢⟨⟩ V⊢ (c ↦ d) (♯-↦ c⊢ d⊢)) W⊢) (β-⇒ vV vW) =
  ⊢⟨⟩ (⊢· V⊢ (⊢⟨⟩ W⊢ c c⊢)) d d⊢
pure-preservation (⊢⟨⟩ V⊢ (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c) (♯-! c⊢))
    (ground vV A≠G) =
  ⊢⟨⟩ (⊢⟨⟩ V⊢ c c⊢) (⌈ idᵍ Gᵍ ⌉ !)
    (♯-! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ (⌈⌉-valid (idᵍ Gᵍ) (eager-idᵍ Gᵍ)))
pure-preservation (⊢⟨⟩ V⊢ (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c) (♯-？ c⊢))
    (expand vV G≠B) =
  ⊢⟨⟩ (⊢⟨⟩ V⊢ (？ ⌈ idᵍ Gᵍ ⌉)
      (♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ (⌈⌉-valid (idᵍ Gᵍ) (eager-idᵍ Gᵍ))))
    c c⊢
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ inject i⊢) project p⊢)
    (tag-untag vV) = V⊢
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ inject i⊢) project p⊢)
    (tag-untag-bad vV G≠H) = ⊢blame
pure-preservation (⊢⟨⟩ V⊢ bot-intro c⊢)
    (blame-bot-intro vV) = ⊢blame
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ s s⊢) u u⊢) (seal-unseal vV) = V⊢
pure-preservation (⊢· ⊢blame M⊢) blame-·₁ = ⊢blame
pure-preservation (⊢· V⊢ ⊢blame) (blame-·₂ vV) = ⊢blame
pure-preservation (⊢⟨⟩ ⊢blame c c⊢) blame-⟨⟩ = ⊢blame
pure-preservation (⊢⊕ op ⊢blame M⊢) blame-⊕₁ = ⊢blame
pure-preservation (⊢⊕ op V⊢ ⊢blame) (blame-⊕₂ vV) = ⊢blame
pure-preservation (⊢⟨⟩ V⊢ ((ν̅ᶜ c) B≢★) (♯-ν̅ c⊢)) (β-ν̅ vV .B≢★) =
  ⊢ν V⊢ c refl c⊢
pure-preservation (⊢ν ⊢blame c eq c⊢) blame-ν = ⊢blame
pure-preservation (⊢• (⊢Λ vV V⊢) vΛ) β-Λ• = typing-lift-to-bind V⊢
pure-preservation (⊢• (⊢⟨⟩ W⊢ (∀ᶜ c) (♯-∀ c⊢)) vV) (β-∀• vW) =
  ⊢⟨⟩ (⊢• W⊢ vW) c (⊢♯-transport StoreTransport-lift-bind c⊢)
pure-preservation (⊢• (⊢⟨⟩ W⊢ ((νᶜ c) A≢★) (♯-ν safe c⊢)) vV)
    (β-ν• vW .A≢★) =
  ⊢⟨⟩ (typing-shiftᵗ-bind W⊢) c
    (⊢♯-transport StoreTransport-lift-bind c⊢)

------------------------------------------------------------------------
-- Store-changing one-step reduction
------------------------------------------------------------------------

preservation : ∀ {Δ Δ′} {Σ : TyStore Δ} {M : Term Δ}
    {N : Term Δ′} {A} {chi : StoreChange Δ Δ′}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —→[ chi ] N
  → ⟨ Δ′ , chi ▷ˢ Σ , [] ⟩ ⊢ N ⦂ chi ▷ᵗ A
preservation M⊢ (pure-step red) = pure-preservation M⊢ red
preservation (⊢ν V⊢ c refl c⊢) (ν-step vV) = ⊢⟨⟩ (⊢• V⊢ vV) c c⊢
preservation (⊢ν L⊢ c eq c⊢) (ξ-ν {χ = keep} red refl refl) =
  ⊢ν (preservation L⊢ red) c eq c⊢
preservation (⊢ν L⊢ c eq c⊢) (ξ-ν {χ = bind D} red refl refl) =
  ⊢ν (preservation L⊢ red) (applyCoercionᵇ (bind D) c)
    (change-shiftᵇ (bind D) eq) (change-validᵇ (bind D) c⊢)
preservation (⊢· L⊢ M⊢) (ξ-·₁ {χ = keep} red refl) =
  ⊢· (preservation L⊢ red) M⊢
preservation (⊢· L⊢ M⊢) (ξ-·₁ {χ = bind C} red refl) =
  ⊢· (preservation L⊢ red) (typing-shiftᵗ-bind M⊢)
preservation (⊢· V⊢ M⊢) (ξ-·₂ {χ = keep} vV red refl) =
  ⊢· V⊢ (preservation M⊢ red)
preservation (⊢· V⊢ M⊢) (ξ-·₂ {χ = bind C} vV red refl) =
  ⊢· (typing-shiftᵗ-bind V⊢) (preservation M⊢ red)
preservation (⊢⟨⟩ M⊢ c c⊢) (ξ-⟨⟩ {χ = chi} red refl) =
  ⊢⟨⟩ (preservation M⊢ red) (chi ▷ᶜ c) (change-valid chi c⊢)
preservation (⊢⊕ op L⊢ M⊢) (ξ-⊕₁ {χ = keep} red refl) =
  ⊢⊕ op (preservation L⊢ red) M⊢
preservation (⊢⊕ addℕ L⊢ M⊢) (ξ-⊕₁ {χ = bind C} red refl) =
  ⊢⊕ addℕ (preservation L⊢ red) (typing-shiftᵗ-bind M⊢)
preservation (⊢⊕ and𝔹 L⊢ M⊢) (ξ-⊕₁ {χ = bind C} red refl) =
  ⊢⊕ and𝔹 (preservation L⊢ red) (typing-shiftᵗ-bind M⊢)
preservation (⊢⊕ op V⊢ M⊢) (ξ-⊕₂ {χ = keep} vV red refl) =
  ⊢⊕ op V⊢ (preservation M⊢ red)
preservation (⊢⊕ addℕ V⊢ M⊢) (ξ-⊕₂ {χ = bind C} vV red refl) =
  ⊢⊕ addℕ (typing-shiftᵗ-bind V⊢) (preservation M⊢ red)
preservation (⊢⊕ and𝔹 V⊢ M⊢) (ξ-⊕₂ {χ = bind C} vV red refl) =
  ⊢⊕ and𝔹 (typing-shiftᵗ-bind V⊢) (preservation M⊢ red)

------------------------------------------------------------------------
-- Store-changing multi-step reduction
------------------------------------------------------------------------

multi-preservation : ∀ {Δ Δ′} {Σ : TyStore Δ} {M : Term Δ}
    {N : Term Δ′} {A} {chis : StoreChanges Δ Δ′}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —↠[ chis ] N
  → ⟨ Δ′ , chis ▶ˢ Σ , [] ⟩ ⊢ N ⦂ chis ▶ᵗ A
multi-preservation M⊢ ↠-refl = M⊢
multi-preservation M⊢ (↠-step red reds) =
  multi-preservation (preservation M⊢ red) reds
