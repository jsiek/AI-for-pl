module Parametricity where

-- File Charter:
--   * Relational parametricity of compiled source programs, stated with
--     the logical relation of the dynamic gradual guarantee
--     (`proof.LR.Relation`; notes/one-relation.md).  There is no other
--     relation, and no hypothesis.  Thin wrappers around `proof/`.
--   * `parametricity`: a compiled program is related to itself, at every
--     stage and in both directions, in the empty world.  In the relation
--     at `∀X. A`, the new name may hold any relation between the values
--     of any two types; `FreeTheorems.agda` has consequences that do not
--     mention the relation.
--   * `parametricity-open`: the same under any type and term variables.
--   * `related-≲`, `related-≃`: terms the relation relates approximate
--     each other up to blame in every compiled context; terms related
--     both ways are contextually equivalent (`ContextualEquivalence`).
--   * `precision-≲`: closed source programs of one type related by
--     precision approximate each other, under any binders.

open import Data.List using ([])
open import Data.Nat using (ℕ)

open import Types using (TyCtx; Ty)
open import TermCtx using (TermCtx)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
import Imprecision as I
open import CastTerms using (Term)
open import Elaborate using (compileᴱ)
open import ContextualEquivalence using (_⊢_≲_⦂_; _⊢_≃_⦂_; _≲ᶜ_⦂_)
open import proof.LR.Relation using (Dir; ℰ)
open import proof.LR.RuntimeImprecision using (closedI)
import proof.LR.Guarantee as Guarantee
open Guarantee using (w₀)
open import proof.LR.Refl using (reflᵖ)
import proof.Contextual.Approximation as Approx
open Approx using (_⊨_⊑_⦂_)

parametricity : ∀ {M : GTerm 0} {A : Ty 0}
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A) (d : Dir) (n : ℕ)
  → ℰ d n (reflᵖ A) w₀ closedI (compileᴱ M⊢) (compileᴱ M⊢)
parametricity = Guarantee.reflℰ

parametricity-open : ∀ {Δ : TyCtx} {Γ : TermCtx Δ} {M : GTerm Δ} {A : Ty Δ}
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → Γ ⊨ compileᴱ M⊢ ⊑ compileᴱ M⊢ ⦂ A
parametricity-open = Approx.refl⊨

related-≲ : ∀ {Δ : TyCtx} {Γ : TermCtx Δ} {M M′ : Term Δ} {A : Ty Δ}
  → Γ ⊨ M ⊑ M′ ⦂ A
  → Γ ⊢ M ≲ M′ ⦂ A
related-≲ = Approx.⊨-≲

related-≃ : ∀ {Δ : TyCtx} {Γ : TermCtx Δ} {M M′ : Term Δ} {A : Ty Δ}
  → Γ ⊨ M ⊑ M′ ⦂ A → Γ ⊨ M′ ⊑ M ⦂ A
  → Γ ⊢ M ≃ M′ ⦂ A
related-≃ = Approx.⊨-≃

precision-≲ : ∀ {μ : I.ImpEnv 0} {M M′ : GTerm 0} {A} {p : μ I.⊢ A ⊑ A}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ A ∶ p
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A) (M′⊢ : 0 ∣ [] ⊢ M′ ⦂ A)
  → compileᴱ M⊢ ≲ᶜ compileᴱ M′⊢ ⦂ A
precision-≲ = Approx.⊑ᴳ-≲
