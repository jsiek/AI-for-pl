module Elaborate where

-- File Charter:
--   * The compiler `compileᴱ` from the gradual source language to the
--     cast calculus that the dynamic gradual guarantee
--     (`GradualGuarantee`) is stated for (notes/denotational-dgg.md,
--     Section 7a).
--   * `compileᴱ` is `Compile.compile` with `eager` (`EagerCast`) applied
--     to every inserted cast, so every cast is in eager normal form.
--     The operator cast of an application at `★` is always
--     `dynamic-function-cast = ？(id ★ ↦ id ★)`.
--   * The elaboration relation that `compileᴱ` produces, and its
--     properties, are in `proof.LR.Elaboration`.

open import Types
open import TermCtx using (TermCtx)
open import Consistency
  using (_∼_; id; _↦_; ？_; symᶜ)
open import Coercion using (⌈_⌉)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
import CastTerms as C
open C using ()
  renaming (`_ to `ᵀ_; ƛ_ to ƛᵀ_; _·_ to _·ᵀ_; Λ_ to Λᵀ_;
            _⦂∀_[_] to _⦂∀ᵀ_[_]; $ to $ᵀ;
            _⊕[_]_ to _⊕ᵀ[_]_; _⟨_⟩ to _⟨ᵀ_⟩)
open import EagerCast using (eager)

------------------------------------------------------------------------
-- The compiler
------------------------------------------------------------------------

-- the cast on the operator of an application at `★`
dynamic-function-cast : ∀ {Δ} → _∼_ {Δ} ★ (★ ⇒ ★)
dynamic-function-cast = ？ (id ★ ↦ id ★)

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
compileᴱ (G.⊢• {B = B} {A = A} M⊢) = compileᴱ M⊢ ⦂∀ᵀ B [ A ]
compileᴱ (G.⊢$ κ) = $ᵀ κ
compileᴱ (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg) =
  (compileᴱ L⊢ ⟨ᵀ ⌈ eager A∼arg ⌉ ⟩)
    ⊕ᵀ[ op ] (compileᴱ M⊢ ⟨ᵀ ⌈ eager B∼arg ⌉ ⟩)
