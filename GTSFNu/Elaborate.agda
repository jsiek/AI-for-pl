module Elaborate where

-- File Charter:
--   * The compiler `compileᴱ` from the gradual source language to the
--     cast calculus that the dynamic gradual guarantee
--     (`GradualGuarantee`) is stated for (notes/denotational-dgg.md,
--     Section 7a).
--   * `eager` (`EagerCast`) is applied to every inserted cast, so every
--     cast is in eager normal form.
--   * A type application `M [ A ]` at `∀ B` compiles to c26's
--     `να:=A. N α ⟨ c ⟩`, where `c` reveals `α` in `B` (`tyApp`).
--     The operator cast of an application at `★` is always
--     `dynamic-function-cast = ？(id ★ ↦ id ★)`.
--   * The elaboration relation that `compileᴱ` produces, and its
--     properties, are in `proof.LR.Elaboration`.

open import Types
open import TermCtx using (TermCtx)
open import Consistency
  using (_∼_; id; _↦_; ？_; symᶜ)
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
import CastTerms as C
open C using (ν:=_∙_⟨_⟩)
  renaming (`_ to `ᵀ_; ƛ_ to ƛᵀ_; _·_ to _·ᵀ_; Λ_ to Λᵀ_; $ to $ᵀ;
            _⊕[_]_ to _⊕ᵀ[_]_; _⟨_⟩ to _⟨ᵀ_⟩)
open import Data.Fin using (zero)
open import Data.Nat using (suc)
open import EagerCast using (eager)

------------------------------------------------------------------------
-- The compiler
------------------------------------------------------------------------

-- the cast on the operator of an application at `★`
dynamic-function-cast : ∀ {Δ} → _∼_ {Δ} ★ (★ ⇒ ★)
dynamic-function-cast = ？ (id ★ ↦ id ★)

-- c26's `να:=A. L α ⟨ c ⟩` with `c` revealing `α` in `B`
tyApp : ∀ {Δ} → C.Term Δ → Ty (suc Δ) → Ty Δ → C.Term Δ
tyApp L B A = (ν:= A ∙ L ⟨ 〖 zero , ⇑ᵗ A ↑ B 〗♯ ⟩)

compileᴱ : ∀ {Δ} {Γ : TermCtx Δ} {M : GTerm Δ} {A : Ty Δ}
  → Δ ∣ Γ ⊢ M ⦂ A → C.Term Δ
compileᴱ (G.⊢` {x = x} x∈) = `ᵀ x
compileᴱ (G.⊢ƛ M⊢) = ƛᵀ compileᴱ M⊢
compileᴱ (G.⊢· L⊢ M⊢ A∼D) =
  compileᴱ L⊢ ·ᵀ (compileᴱ M⊢ ⟨ᵀ ⌈ eager (symᶜ A∼D) ⌉ ⟩)
compileᴱ (G.⊢·★ L⊢ M⊢ A∼★) =
  (compileᴱ L⊢ ⟨ᵀ ⌈ dynamic-function-cast ⌉ ⟩)
    ·ᵀ (compileᴱ M⊢ ⟨ᵀ ⌈ eager A∼★ ⌉ ⟩)
compileᴱ (G.⊢Λ vM M⊢) = Λᵀ compileᴱ M⊢
compileᴱ (G.⊢• {B = B} {A = A} M⊢) = tyApp (compileᴱ M⊢) B A
compileᴱ (G.⊢$ κ) = $ᵀ κ
compileᴱ (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg) =
  (compileᴱ L⊢ ⟨ᵀ ⌈ eager A∼arg ⌉ ⟩)
    ⊕ᵀ[ op ] (compileᴱ M⊢ ⟨ᵀ ⌈ eager B∼arg ⌉ ⟩)
