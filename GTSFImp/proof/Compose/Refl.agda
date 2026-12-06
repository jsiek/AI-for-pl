module proof.Compose.Refl where

-- File Charter:
--   * Reflexivity of cast-calculus precision (`proof.LR.CastPrecision`)
--     and hence of the graduality relation (notes/merged-relation.md,
--     Section 11).
--   * `diag Δ`: every type variable paired with itself; `reflᵖ A`: the
--     reflexive two-context precision derivation `diag Δ ⊢ A ⊑ A`;
--     `reflCtx Γ`: a term context related to itself.
--   * `Plain M`: M has no conversion, no `blame`, and only eager casts,
--     the terms precision speaks about (the image of `compileᴱ`,
--     `compileᴱ-plain`).
--   * `refl⊑`: a Plain term typed in a source-shaped context
--     (`liftsᵗ Δ`) is more precise than itself, at `reflᵖ A`;
--     `refl⊨`: hence related to itself by the graduality relation.

open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)

open import Types
open import Primitives using (Const; κℕ; κ𝔹; Prim; addℕ; and𝔹)
open import Consistency using (_⊢_∼_; symᶜ)
open import TermCtx using (TermCtx; Z; S; ⇑ᶜ)
open import CastTerms
open import Elaborate using (compileᴱ; dynamic-function-cast)
open import EagerCast using (eager)
import GradualTerms as G
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.EagerCast using (Eager; eager-eager)
open import proof.LR.Semantic using (_∣_⊨_⊑_⦂_⊑_∶_; liftsᵗ)
open import proof.LR.Fundamental using (fundamental)

------------------------------------------------------------------------
-- Reflexive type precision
------------------------------------------------------------------------

diag : (Δ : TyCtx) → Corr Δ Δ
diag zero = []
diag (suc Δ) = pair (diag Δ)

diag∋ : ∀ {Δ} (X : TyVar Δ) → diag Δ ∋ X ↔ X
diag∋ {suc Δ} zero = ↔-here
diag∋ {suc Δ} (suc X) = ↔-pair (diag∋ X)

reflᵖ : ∀ {Δ} (A : Ty Δ) → diag Δ ⊢ A ⊑ A
reflᵖ (＇ X) = X⊑Y (diag∋ X)
reflᵖ (‵ ι) = ι⊑ι
reflᵖ ★ = ★⊑★
reflᵖ (A ⇒ B) = ⇒⊑⇒ (reflᵖ A) (reflᵖ B)
reflᵖ (`∀ A) = ∀⊑∀ (reflᵖ A)

reflCtx : ∀ {Δ} → TermCtx Δ → PrecCtx (diag Δ)
reflCtx = map (λ A → ⟪ A , A , reflᵖ A ⟫)

refl∋ : ∀ {Δ} {Γ : TermCtx Δ} {x A}
  → Γ TermCtx.∋ x ⦂ A → reflCtx Γ ∋ᵖ x ⦂ ⟪ A , A , reflᵖ A ⟫
refl∋ Z = Zᵖ
refl∋ (S x∈) = Sᵖ (refl∋ x∈)

refl-lift : ∀ {Δ} (Γ : TermCtx Δ) → LiftPair (reflCtx Γ) (reflCtx (⇑ᶜ Γ))
refl-lift [] = lp-[]
refl-lift (A ∷ Γ) = lp-∷ (refl-lift Γ)

------------------------------------------------------------------------
-- The terms precision speaks about
------------------------------------------------------------------------

data Plain {Δ} : Term Δ → Set where
  p-var : ∀ {x} → Plain (` x)
  p-ƛ : ∀ {N} → Plain N → Plain (ƛ N)
  p-· : ∀ {L M} → Plain L → Plain M → Plain (L · M)
  p-Λ : ∀ {V} → Plain V → Plain (Λ V)
  p-• : ∀ {M B T} → Plain M → Plain (M ⦂∀ B [ T ])
  p-$ : ∀ {κ} → Plain ($ κ)
  p-⊕ : ∀ {L M op} → Plain L → Plain M → Plain (L ⊕[ op ] M)
  p-⟨⟩ : ∀ {M} {μ} {A B : Ty Δ} {c : μ ⊢ A ∼ B}
    → Plain M → Eager c → Plain (M ⟨ c ⟩)

compileᴱ-plain : ∀ {Δ} {Γ : TermCtx Δ} {M : G.GTerm Δ} {A : Ty Δ}
  → (M⊢ : Δ G.∣ Γ ⊢ M ⦂ A) → Plain (compileᴱ M⊢)
compileᴱ-plain (G.⊢` x∈) = p-var
compileᴱ-plain (G.⊢ƛ M⊢) = p-ƛ (compileᴱ-plain M⊢)
compileᴱ-plain (G.⊢· L⊢ M⊢ e) =
  p-· (compileᴱ-plain L⊢)
    (p-⟨⟩ (compileᴱ-plain M⊢) (eager-eager (symᶜ e)))
compileᴱ-plain (G.⊢·★ L⊢ M⊢ e) =
  p-· (p-⟨⟩ (compileᴱ-plain L⊢) (eager-eager dynamic-function-cast))
    (p-⟨⟩ (compileᴱ-plain M⊢) (eager-eager e))
compileᴱ-plain (G.⊢Λ v M⊢) = p-Λ (compileᴱ-plain M⊢)
compileᴱ-plain (G.⊢• M⊢) = p-• (compileᴱ-plain M⊢)
compileᴱ-plain (G.⊢$ κ) = p-$
compileᴱ-plain (G.⊢⊕ op L⊢ e L⊢′ e′) =
  p-⊕ (p-⟨⟩ (compileᴱ-plain L⊢) (eager-eager e))
    (p-⟨⟩ (compileᴱ-plain L⊢′) (eager-eager e′))

------------------------------------------------------------------------
-- Reflexivity
------------------------------------------------------------------------

refl⊑ : ∀ {Δ} {Γ : TermCtx Δ} {M : Term Δ} {A : Ty Δ}
  → Plain M → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A
  → diag Δ ∣ reflCtx Γ ⊢ M ⊑ M ⦂ A ⊑ A ∶ reflᵖ A
refl⊑ p-var (⊢` x∈) = x⊑x (refl∋ x∈)
refl⊑ (p-ƛ pN) (⊢ƛ d) = ƛ⊑ƛ (refl⊑ pN d)
refl⊑ (p-· pL pM) (⊢· d e) = ·⊑· (refl⊑ pL d) (refl⊑ pM e)
refl⊑ {Γ = Γ} (p-Λ pV) (⊢Λ v d) =
  Λ⊑Λ (refl-lift Γ) v v (refl⊑ pV d)
refl⊑ (p-• {T = T} pM) (⊢• {C = C} d) =
  •⊑• (refl⊑ pM d) (reflᵖ T) (reflᵖ (C [ T ]ᵗ))
refl⊑ (p-$ {κ = κℕ n}) (⊢$ .(κℕ n)) = κ⊑κ (κℕ n)
refl⊑ (p-$ {κ = κ𝔹 b}) (⊢$ .(κ𝔹 b)) = κ⊑κ (κ𝔹 b)
refl⊑ (p-⊕ {op = addℕ} pL pM) (⊢⊕ .addℕ d e) =
  ⊕⊑⊕ addℕ (refl⊑ pL d) (refl⊑ pM e)
refl⊑ (p-⊕ {op = and𝔹} pL pM) (⊢⊕ .and𝔹 d e) =
  ⊕⊑⊕ and𝔹 (refl⊑ pL d) (refl⊑ pM e)
refl⊑ (p-⟨⟩ {B = B} {c = c} pM e) (⊢⟨⟩ d .c) =
  ⟨⟩⊑⟨⟩ (refl⊑ pM d) c c e e (reflᵖ B)

refl⊨ : ∀ {Δ} {Γ : TermCtx Δ} {M : Term Δ} {A : Ty Δ}
  → Plain M → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A
  → diag Δ ∣ reflCtx Γ ⊨ M ⊑ M ⦂ A ⊑ A ∶ reflᵖ A
refl⊨ p d = fundamental (refl⊑ p d)
