module proof.CompileTyping where

-- File Charter:
--   * `compileᴱ` (`Elaborate`) preserves typing: a source derivation
--     `Δ ∣ Γ ⊢ M ⦂ A` compiles to a cast-calculus term of type `A` in
--     `⟨ Δ , Σ , Γ ⟩`, for every type store `Σ` (`compileᴱ-typing`).
--   * The induction follows `Compile.compile`; an inserted cast
--     `eager c` has the judgement of `c` (`eager` keeps the indices),
--     so `Compile.cast` types its embedding as it types `c`.  `Λ` needs the compiled body to
--     be a value (`proof.LR.Elaboration.compileᴱ-value`).

open import Types
open import TyStore using (TyStore; store-lift)
open import TermCtx using (TermCtx)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
open import CastTerms using (⟨_,_,_⟩; _⊢_⦂_; ⊢`; ⊢ƛ; ⊢·; ⊢Λ; ⊢•; ⊢$;
  ⊢⊕)
open import Compile using (cast)
open import Consistency using (symᶜ)
open import EagerCast using (eager)
open import Elaborate using (compileᴱ; dynamic-function-cast)
open import proof.LR.Elaboration using (compileᴱ-value)

compileᴱ-typing : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {M : GTerm Δ}
    {A : Ty Δ}
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → ⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A
compileᴱ-typing (G.⊢` x∈) = ⊢` x∈
compileᴱ-typing (G.⊢ƛ M⊢) = ⊢ƛ (compileᴱ-typing M⊢)
compileᴱ-typing (G.⊢· L⊢ M⊢ A∼D) =
  ⊢· (compileᴱ-typing L⊢)
    (cast (compileᴱ-typing M⊢) (eager (symᶜ A∼D)))
compileᴱ-typing (G.⊢·★ L⊢ M⊢ A∼★) =
  ⊢· (cast (compileᴱ-typing L⊢) dynamic-function-cast)
    (cast (compileᴱ-typing M⊢) (eager A∼★))
compileᴱ-typing {Σ = Σ} (G.⊢Λ vM M⊢) =
  ⊢Λ (compileᴱ-value vM M⊢) (compileᴱ-typing {Σ = store-lift Σ} M⊢)
compileᴱ-typing (G.⊢• M⊢) = ⊢• (compileᴱ-typing M⊢)
compileᴱ-typing (G.⊢$ κ) = ⊢$ κ
compileᴱ-typing (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg) =
  ⊢⊕ op (cast (compileᴱ-typing L⊢) (eager A∼arg))
    (cast (compileᴱ-typing M⊢) (eager B∼arg))
