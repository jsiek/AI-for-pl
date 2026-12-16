module proof.TypeSafety.Preservation where

-- File Charter:
--   * Type preservation for GTSFNu pure and store-changing reduction.
--   * Proves store validity for the generated reveal/conceal coercions
--     of allocation and the type equations needed by allocating steps.
--   * Exposes one-step and store-changing multi-step preservation for closed
--     terms.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List using ([])
open import Data.Nat using (suc)
open import Data.Product using (_,_)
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
open import proof.Coercion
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
  reveal-valid {X = X} (＇ Y) X∈ | no X≠Y = ♯-⌈⌉ (id (＇ Y)) refl
  reveal-valid (‵ ι) X∈ = ♯-⌈⌉ (id (‵ ι)) refl
  reveal-valid ★ X∈ = ♯-⌈⌉ (id ★) refl
  reveal-valid {μ = μ} {X = X} (A ⇒ B) ⦃ m ⦄ X∈ =
    ♯-↦ (conceal-valid {μ = flipᵐ μ} A ⦃ flip-X♯ μ X m ⦄ X∈)
      (reveal-valid {μ = μ} B X∈)
  reveal-valid {μ = μ} (`∀ B) ⦃ m ⦄ X∈ =
    ♯-∀♯ (reveal-valid {μ = extᵐ μ} B ⦃ m ⦄ (S-lift∋ X∈ refl))

  conceal-valid : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {X R}
      (B : Ty Δ) ⦃ m : μ ‼ X ≡ X♯ ⦄
    → Σ ∋ X ⦂ R
    → Σ ⊢♯ makeConceal {μ = μ} X R B ⦃ m ⦄
  conceal-valid {X = X} (＇ Y) X∈ with X ≟ Y
  conceal-valid {X = X} (＇ .X) X∈ | yes refl = ♯-seal X∈
  conceal-valid {X = X} (＇ Y) X∈ | no X≠Y = ♯-⌈⌉ (id (＇ Y)) refl
  conceal-valid (‵ ι) X∈ = ♯-⌈⌉ (id (‵ ι)) refl
  conceal-valid ★ X∈ = ♯-⌈⌉ (id ★) refl
  conceal-valid {μ = μ} {X = X} (A ⇒ B) ⦃ m ⦄ X∈ =
    ♯-↦ (reveal-valid {μ = flipᵐ μ} A ⦃ flip-X♯ μ X m ⦄ X∈)
      (conceal-valid {μ = μ} B X∈)
  conceal-valid {μ = μ} (`∀ B) ⦃ m ⦄ X∈ =
    ♯-∀♯ (conceal-valid {μ = extᵐ μ} B ⦃ m ⦄ (S-lift∋ X∈ refl))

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

reveal-zero-typing : ∀ {Δ} {Σ : TyStore Δ} {M : Term (suc Δ)}
    (B : Ty (suc Δ)) (C : Ty Δ)
  → ⟨ suc Δ , store-bind Σ C , [] ⟩ ⊢ M ⦂ B
  → ⟨ suc Δ , store-bind Σ C , [] ⟩
      ⊢ M ⟨ 〖 Fin.zero , ⇑ᵗ C ↑ B 〗♯ ⟩ ⦂ ⇑ᵗ (B [ C ]ᵗ)
reveal-zero-typing {Δ = Δ} {Σ = Σ} {M = M} B C M⊢ =
  subst≡
    (λ T → ⟨ suc Δ , store-bind Σ C , [] ⟩
      ⊢ M ⟨ 〖 Fin.zero , ⇑ᵗ C ↑ B 〗♯ ⟩ ⦂ T)
    (replace-zero-open B C)
    (⊢⟨⟩ M⊢ 〖 Fin.zero , ⇑ᵗ C ↑ B 〗♯
      (reveal-valid {Σ = store-bind Σ C} {μ = sealᵐ} {X = Fin.zero}
        {R = ⇑ᵗ C} B ⦃ sealᵐ-‼ (Fin.zero {Δ}) ⦄ (Z∋ refl)))

------------------------------------------------------------------------
-- Validity of the coercions produced by reduction
------------------------------------------------------------------------

embedded-valid : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : μ ⊢ A ⇝ B}
  → Embedded c
  → Σ ⊢♯ c
embedded-valid (e , refl) = ♯-⌈⌉ e refl

open-valid : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B : Ty (suc Δ)}
    {c : extᵐ μ ⊢ A ⇝ B}
  → Σ ⊢♯ ∀ᶜ c
  → (C : Ty Δ)
  → Σ ⊢♯ c [ C ]⇝
open-valid c⊢ C with ⊢♯-∀-inv c⊢
open-valid c⊢ C | e , refl = ♯-⌈⌉ (e [ C ]ᶜ) (⌈⌉-[] e C)

inst-valid : ∀ {Δ} {Σ : TyStore Δ} {Σ′ : TyStore (suc Δ)}
    {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : Fin.zero ∈ᵗ A ⦄
    {c : instᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
  → Σ ⊢♯ (inst c) B≢★
  → Σ′ ⊢♯ ↑⇝ (c [ ★/0 ]⇝)
inst-valid c⊢ with ⊢♯-inst-inv c⊢
inst-valid c⊢ | e , refl =
  ♯-⌈⌉ (↑ᶜ (e [ ★/0 ]ᶜ))
    (trans (cong ↑⇝_ (⌈⌉-close-inst e)) (⌈⌉-↑ (e [ ★/0 ]ᶜ)))

change-valid : ∀ {Δ Δ′} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : μ ⊢ A ⇝ B}
    (chi : StoreChange Δ Δ′)
  → Σ ⊢♯ c
  → chi ▷ˢ Σ ⊢♯ chi ▷ᶜ c
change-valid keep c⊢ = c⊢
change-valid (bind C) c⊢ =
  ⊢♯-rename (λ X → refl) StoreRename-suc-bind c⊢

------------------------------------------------------------------------
-- Type equations for allocation
------------------------------------------------------------------------

applyBody-open-zero : ∀ {Δ} (B : Ty (suc Δ))
  → (renameᵗ (extᵗ Fin.suc) B) [ ＇ Fin.zero ]ᵗ ≡ B
applyBody-open-zero B =
  trans (substᵗ-rename (singleSubᵗ (＇ Fin.zero))
      (extᵗ Fin.suc) B)
    (trans (substᵗ-cong B env-eq) (substᵗ-id B))
  where
  env-eq : ∀ X
    → singleSubᵗ (＇ Fin.zero) (extᵗ Fin.suc X) ≡ ＇ X
  env-eq Fin.zero = refl
  env-eq (Fin.suc X) = refl

apply-open : ∀ {Δ Δ′} (chi : StoreChange Δ Δ′)
    (B : Ty (suc Δ)) (A : Ty Δ)
  → chi ▷ᵗ (B [ A ]ᵗ) ≡ (chi ▷ᵇ B) [ chi ▷ᵗ A ]ᵗ
apply-open keep B A = refl
apply-open (bind C) B A = rename-openᵗ Fin.suc B A

change-typing : ∀ {Δ Δ′} {Σ : TyStore Δ} {M A}
    (chi : StoreChange Δ Δ′)
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → ⟨ Δ′ , chi ▷ˢ Σ , [] ⟩ ⊢ chi ▷ᵀ M ⦂ chi ▷ᵗ A
change-typing keep M⊢ = M⊢
change-typing (bind C) M⊢ = typing-shiftᵗ-bind M⊢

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
    (⊢· (⊢⟨⟩ V⊢ (c ↦ d) cd⊢) W⊢) (β-⇒ vV vW)
    with ⊢♯-↦-inv cd⊢
pure-preservation
    (⊢· (⊢⟨⟩ V⊢ (c ↦ d) cd⊢) W⊢) (β-⇒ vV vW)
    | c⊢ , d⊢ =
  ⊢⟨⟩ (⊢· V⊢ (⊢⟨⟩ W⊢ c c⊢)) d d⊢
pure-preservation (⊢• (⊢⟨⟩ V⊢ (∀ᶜ c) c⊢)) (β-∀ vV refl) =
  ⊢⟨⟩ (⊢• V⊢) (c [ _ ]⇝) (open-valid c⊢ _)
pure-preservation (⊢⟨⟩ V⊢ (_! ⦃ Gᵍ ⦄ c) c⊢) (ground vV A≠G) =
  ⊢⟨⟩ (⊢⟨⟩ V⊢ c (embedded-valid (⊢♯-!-inv c⊢)))
    (⌈ idᵍ Gᵍ ⌉ !) (♯-⌈⌉ (idᵍ Gᵍ !) refl)
pure-preservation (⊢⟨⟩ V⊢ (？_ ⦃ Gᵍ ⦄ c) c⊢) (expand vV G≠B) =
  ⊢⟨⟩ (⊢⟨⟩ V⊢ (？ ⌈ idᵍ Gᵍ ⌉) (♯-⌈⌉ (？ (idᵍ Gᵍ)) refl))
    c (embedded-valid (⊢♯-？-inv c⊢))
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ inject i⊢) project p⊢)
    (tag-untag vV) = V⊢
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ inject i⊢) project p⊢)
    (tag-untag-bad vV G≠H) = ⊢blame
pure-preservation (⊢⟨⟩ V⊢ bot-intro c⊢)
    (blame-bot-intro vV) = ⊢blame
pure-preservation (⊢⟨⟩ (⊢⟨⟩ V⊢ s s⊢) u u⊢) (seal-unseal vV) = V⊢
pure-preservation (⊢· ⊢blame M⊢) blame-·₁ = ⊢blame
pure-preservation (⊢· V⊢ ⊢blame) (blame-·₂ vV) = ⊢blame
pure-preservation (⊢• ⊢blame) blame-• = ⊢blame
pure-preservation (⊢⟨⟩ ⊢blame c c⊢) blame-⟨⟩ = ⊢blame
pure-preservation (⊢⊕ op ⊢blame M⊢) blame-⊕₁ = ⊢blame
pure-preservation (⊢⊕ op V⊢ ⊢blame) (blame-⊕₂ vV) = ⊢blame

------------------------------------------------------------------------
-- Store-changing one-step reduction
------------------------------------------------------------------------

preservation : ∀ {Δ Δ′} {Σ : TyStore Δ} {M : Term Δ}
    {N : Term Δ′} {A} {chi : StoreChange Δ Δ′}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → M —→[ chi ] N
  → ⟨ Δ′ , chi ▷ˢ Σ , [] ⟩ ⊢ N ⦂ chi ▷ᵗ A
preservation M⊢ (pure-step red) = pure-preservation M⊢ red
preservation (⊢• (⊢Λ vV V⊢)) (β-Λ vV′) =
  reveal-zero-typing _ _ (typing-lift-to-bind V⊢)
preservation {Δ = Δ} {Σ = Σ} (⊢⟨⟩ V⊢ ((inst c) B≢★) c⊢)
    (β-inst {V = V} {A = A} {B = B} vV .B≢★ refl) =
  subst≡
    (λ T → ⟨ suc Δ , store-bind Σ ★ , [] ⟩
      ⊢ (⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A) [ ＇ Fin.zero ]
          ⟨ 〖 Fin.zero , ★ ↑ A 〗♯ ⟩)
        ⟨ ↑⇝ (c [ ★/0 ]⇝) ⟩ ⦂ T)
    (renameᵗ-wk-eq B)
    (⊢⟨⟩ before-cast⊢ (↑⇝ (c [ ★/0 ]⇝)) (inst-valid c⊢))
  where
  app⊢ = ⊢• (typing-shiftᵗ-bind V⊢)

  app⊢′ =
    subst≡
      (λ T → ⟨ suc Δ , store-bind Σ ★ , [] ⟩
        ⊢ ⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A) [ ＇ Fin.zero ] ⦂ T)
      (applyBody-open-zero A) app⊢

  revealed⊢ = reveal-zero-typing A ★ app⊢′

  before-cast⊢ =
    subst≡
      (λ T → ⟨ suc Δ , store-bind Σ ★ , [] ⟩
        ⊢ (⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A) [ ＇ Fin.zero ])
          ⟨ 〖 Fin.zero , ★ ↑ A 〗♯ ⟩ ⦂ T)
      (sym (renameᵗ-wk-eq (A [ ★ ]ᵗ))) revealed⊢
preservation (⊢• (⊢⟨⟩ V⊢ ((gen c) A≢★) c⊢))
    (β-gen vV .A≢★ safe) =
  reveal-zero-typing _ _
    (⊢⟨⟩ (typing-shiftᵗ-bind V⊢) c (embedded-valid (⊢♯-gen-inv c⊢)))
preservation {Δ = Δ} {Σ = Σ}
    (⊢• (⊢⟨⟩ V⊢ (∀♯ c) c⊢))
    (β-∀♯ {V = V} {A = A} {B = B} {C = C} vV) =
  reveal-zero-typing B A
    (⊢⟨⟩ applied⊢ c
      (⊢♯-transport StoreTransport-lift-bind (⊢♯-∀♯-inv c⊢)))
  where
  applied⊢ =
    subst≡
      (λ T → ⟨ suc Δ , store-bind Σ A , [] ⟩
        ⊢ ⇑ᵗᵐ V ⦂∀ (bind A ▷ᵇ C) [ ＇ Fin.zero ] ⦂ T)
      (applyBody-open-zero C) (⊢• (typing-shiftᵗ-bind V⊢))
preservation (⊢· L⊢ M⊢) (ξ-·₁ {χ = keep} red refl) =
  ⊢· (preservation L⊢ red) M⊢
preservation (⊢· L⊢ M⊢) (ξ-·₁ {χ = bind C} red refl) =
  ⊢· (preservation L⊢ red) (typing-shiftᵗ-bind M⊢)
preservation (⊢· V⊢ M⊢) (ξ-·₂ {χ = keep} vV red refl) =
  ⊢· V⊢ (preservation M⊢ red)
preservation (⊢· V⊢ M⊢) (ξ-·₂ {χ = bind C} vV red refl) =
  ⊢· (typing-shiftᵗ-bind V⊢) (preservation M⊢ red)
preservation (⊢• L⊢) (ξ-• {χ = keep} red refl refl) =
  ⊢• (preservation L⊢ red)
preservation (⊢• {C = C} {A = A} L⊢)
    (ξ-• {χ = bind D} {M′ = M′} red refl refl) =
  subst≡
    (λ T → _ ⊢ M′ ⦂∀ (bind D ▷ᵇ C) [ bind D ▷ᵗ A ] ⦂ T)
    (sym (apply-open (bind D) C A))
    (⊢• (preservation L⊢ red))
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
