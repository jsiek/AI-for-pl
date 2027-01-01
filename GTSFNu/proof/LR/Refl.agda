module proof.LR.Refl where

-- File Charter:
--   * Every compiled program is related to itself by the relation that
--     proves the dynamic gradual guarantee (notes/one-relation.md).
--   * `diag Δ`: every type variable paired with itself; `reflᵖ A`: the
--     reflexive precision derivation of A.
--   * `refl⊑`: the compiled form of a source term is more precise than
--     itself, by induction on its typing derivation.
--   * `Guarantee.reflℰ` reads it in the relation.

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_; map)
open import Data.Nat using (zero; suc)
open import Types
open import Primitives using (κℕ; κ𝔹; addℕ; and𝔹)
open import Consistency using (symᶜ)
open import TermCtx using (TermCtx; _∋_⦂_; Z; S; ⇑ᶜ)
open import Elaborate using (compileᴱ; dynamic-function-cast)
open import GradualTerms
open import proof.CompileTyping using (compileᴱ-value)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.EagerCast using (eager-eager)

private
  variable
    Δ : TyCtx

diag : (Δ : TyCtx) → Corr Δ Δ
diag zero = []
diag (suc Δ) = pair (diag Δ)

diag∋ : (X : TyVar Δ) → diag Δ ∋ X ↔ X
diag∋ {suc Δ} zero = ↔-here
diag∋ {suc Δ} (suc X) = ↔-pair (diag∋ X)

reflᵖ : (A : Ty Δ) → diag Δ ⊢ A ⊑ A
reflᵖ (＇ X) = X⊑Y (diag∋ X)
reflᵖ (‵ ι) = ι⊑ι
reflᵖ ★ = ★⊑★
reflᵖ (A ⇒ B) = ⇒⊑⇒ (reflᵖ A) (reflᵖ B)
reflᵖ (`∀ A) = ∀⊑∀ (reflᵖ A)

reflCtx : TermCtx Δ → PrecCtx (diag Δ)
reflCtx = map (λ A → ⟪ A , A , reflᵖ A ⟫)

refl∋ : ∀ {Γ : TermCtx Δ} {x A}
  → Γ ∋ x ⦂ A → reflCtx Γ ∋ᵖ x ⦂ ⟪ A , A , reflᵖ A ⟫
refl∋ Z = Zᵖ
refl∋ (S x∈) = Sᵖ (refl∋ x∈)

refl-lift : (Γ : TermCtx Δ) → LiftPair (reflCtx Γ) (reflCtx (⇑ᶜ Γ))
refl-lift [] = lp-[]
refl-lift (A ∷ Γ) = lp-∷ (refl-lift Γ)

refl⊑ : ∀ {Γ : TermCtx Δ} {M A} (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → diag Δ ∣ reflCtx Γ ⊢ compileᴱ M⊢ ⊑ compileᴱ M⊢ ⦂ A ⊑ A ∶ reflᵖ A
refl⊑ (⊢` x∈) = x⊑x (refl∋ x∈)
refl⊑ (⊢ƛ M⊢) = ƛ⊑ƛ (refl⊑ M⊢)
refl⊑ (⊢· {A = A} L⊢ M⊢ e) =
  ·⊑· (refl⊑ L⊢) (⟨⟩⊑⟨⟩ (refl⊑ M⊢) _ _ (eager-eager (symᶜ e))
    (eager-eager (symᶜ e)) (reflᵖ A))
refl⊑ (⊢·★ L⊢ M⊢ e) =
  ·⊑· (⟨⟩⊑⟨⟩ (refl⊑ L⊢) _ _ (eager-eager dynamic-function-cast)
        (eager-eager dynamic-function-cast) (⇒⊑⇒ ★⊑★ ★⊑★))
    (⟨⟩⊑⟨⟩ (refl⊑ M⊢) _ _ (eager-eager e) (eager-eager e) ★⊑★)
refl⊑ {Γ = Γ} (⊢Λ v M⊢) =
  Λ⊑Λ (refl-lift Γ) (compileᴱ-value v M⊢) (compileᴱ-value v M⊢) (refl⊑ M⊢)
refl⊑ (⊢• {B = B} {A = A} M⊢) =
  •⊑• (refl⊑ M⊢) (reflᵖ A) (reflᵖ (B [ A ]ᵗ))
refl⊑ (⊢$ (κℕ n)) = κ⊑κ (κℕ n)
refl⊑ (⊢$ (κ𝔹 b)) = κ⊑κ (κ𝔹 b)
refl⊑ (⊢⊕ addℕ L⊢ e M⊢ e′) =
  ⊕⊑⊕ addℕ
    (⟨⟩⊑⟨⟩ (refl⊑ L⊢) _ _ (eager-eager e) (eager-eager e) ι⊑ι)
    (⟨⟩⊑⟨⟩ (refl⊑ M⊢) _ _ (eager-eager e′) (eager-eager e′) ι⊑ι)
refl⊑ (⊢⊕ and𝔹 L⊢ e M⊢ e′) =
  ⊕⊑⊕ and𝔹
    (⟨⟩⊑⟨⟩ (refl⊑ L⊢) _ _ (eager-eager e) (eager-eager e) ι⊑ι)
    (⟨⟩⊑⟨⟩ (refl⊑ M⊢) _ _ (eager-eager e′) (eager-eager e′) ι⊑ι)
