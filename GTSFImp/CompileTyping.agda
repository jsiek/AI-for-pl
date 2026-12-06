module CompileTyping where

-- File Charter:
--   * Public statement that the compiler `compileᴱ` (`Elaborate`)
--     produces well-typed cast-calculus terms, a thin wrapper around
--     `proof.CompileTyping`.
--   * `compileᴱ-⊢`: an open source derivation `Δ ∣ Γ ⊢ M ⦂ A` compiles
--     to a term of type `A` in `⟨ Δ , Σ , Γ ⟩`, for every type store
--     `Σ` (in particular `liftsᵗ Δ`, every variable bound by a `Λ`).
--   * `compileᴱ-⊢-closed`: a closed program compiles to a closed term
--     of the same type in the empty store.

open import Data.List using ([])
open import Data.Nat using (zero)

open import Types using (Ty)
open import TyStore using (TyStore; store-empty)
open import TermCtx using (TermCtx)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import CastTerms using (⟨_,_,_⟩; _⊢_⦂_)
open import Elaborate using (compileᴱ)
import proof.CompileTyping as P

compileᴱ-⊢ : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {M : GTerm Δ}
    {A : Ty Δ}
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → ⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A
compileᴱ-⊢ = P.compileᴱ-typing

compileᴱ-⊢-closed : ∀ {M : GTerm zero} {A : Ty zero}
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A)
  → ⟨ zero , store-empty , [] ⟩ ⊢ compileᴱ M⊢ ⦂ A
compileᴱ-⊢-closed = P.compileᴱ-typing
