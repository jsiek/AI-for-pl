module proof.CompileTyping where

-- File Charter:
--   * `compileᴱ` (`Elaborate`) preserves typing: a source derivation
--     `Δ ∣ Γ ⊢ M ⦂ A` compiles to a cast-calculus term of type `A` in
--     `⟨ Δ , Σ , Γ ⟩`, for every type store `Σ` (`compileᴱ-typing`).
--   * An inserted cast `⌈ eager c ⌉` is valid in every store
--     (`⊢cast`); a type application's reveal is valid in the store
--     that binds its name (`⊢tyApp`).  `Λ` needs the compiled body to
--     be a value (`compileᴱ-value`).

open import Data.Fin using (zero)
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import TyStore using (TyStore; store-lift; _∋_⦂_; Z∋)
open import TermCtx using (TermCtx)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
open import Consistency using (Env∼; _⊢_∼_; symᶜ)
open import Coercion using (⌈_⌉)
open import CastTerms
open import EagerCast using (eager)
open import Elaborate using (compileᴱ; dynamic-function-cast; tyApp)
open import proof.Coercion using (⌈⌉-valid)
open import proof.LR.EagerCast using (Eager; e-id; e-↦; e-？; eager-eager)
open import proof.TypeSafety.Preservation
  using (reveal-valid; replace-zero-open)

-- a cast by embedded eager evidence, valid in every store
⊢cast : ∀ {Γ : Ctx} {M A B} {μ : Env∼ (Δᵉ Γ)}
  → Γ ⊢ M ⦂ A
  → (c : μ ⊢ A ∼ B)
  → Γ ⊢ M ⟨ ⌈ eager c ⌉ ⟩ ⦂ B
⊢cast M⊢ c = ⊢⟨⟩ M⊢ ⌈ eager c ⌉ (⌈⌉-valid (eager c) (eager-eager c))

dynamic-function-cast-eager : ∀ {Δ} → Eager (dynamic-function-cast {Δ})
dynamic-function-cast-eager = e-？ (e-↦ e-id e-id)

⊢tyApp : ∀ {Γ : Ctx} {L B A}
  → Γ ⊢ L ⦂ `∀ B
  → Γ ⊢ tyApp L B A ⦂ B [ A ]ᵗ
⊢tyApp {B = B} {A = A} L⊢ =
  ⊢ν L⊢ _ (replace-zero-open B A) (reveal-valid B (Z∋ refl))

compileᴱ-value : ∀ {Δ} {Γ : TermCtx Δ} {M : GTerm Δ} {A : Ty Δ}
  → G.Value M → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A) → Value (compileᴱ M⊢)
compileᴱ-value (G.ƛ A ⇒ N) (G.⊢ƛ M⊢) = ƛ compileᴱ M⊢
compileᴱ-value (G.$ κ) (G.⊢$ .κ) = $ κ
compileᴱ-value (G.Λ N) (G.⊢Λ vN M⊢) = Λ (compileᴱ-value vN M⊢)

compileᴱ-typing : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {M : GTerm Δ}
    {A : Ty Δ}
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → ⟨ Δ , Σ , Γ ⟩ ⊢ compileᴱ M⊢ ⦂ A
compileᴱ-typing (G.⊢` x∈) = ⊢` x∈
compileᴱ-typing (G.⊢ƛ M⊢) = ⊢ƛ (compileᴱ-typing M⊢)
compileᴱ-typing (G.⊢· L⊢ M⊢ A∼D) =
  ⊢· (compileᴱ-typing L⊢) (⊢cast (compileᴱ-typing M⊢) (symᶜ A∼D))
compileᴱ-typing (G.⊢·★ L⊢ M⊢ A∼★) =
  ⊢· (⊢⟨⟩ (compileᴱ-typing L⊢) ⌈ dynamic-function-cast ⌉
       (⌈⌉-valid dynamic-function-cast dynamic-function-cast-eager))
    (⊢cast (compileᴱ-typing M⊢) A∼★)
compileᴱ-typing {Σ = Σ} (G.⊢Λ vM M⊢) =
  ⊢Λ (compileᴱ-value vM M⊢) (compileᴱ-typing {Σ = store-lift Σ} M⊢)
compileᴱ-typing (G.⊢• M⊢) = ⊢tyApp (compileᴱ-typing M⊢)
compileᴱ-typing (G.⊢$ κ) = ⊢$ κ
compileᴱ-typing (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg) =
  ⊢⊕ op (⊢cast (compileᴱ-typing L⊢) A∼arg)
    (⊢cast (compileᴱ-typing M⊢) B∼arg)
