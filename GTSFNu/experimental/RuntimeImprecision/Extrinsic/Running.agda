module experimental.RuntimeImprecision.Extrinsic.Running where

-- File Charter:
--   * `proof.Contextual.Running` over runtime imprecision: closed programs
--     are related whenever what they run to is (`⇝-⊨`), so a program that
--     runs to a compiled program is contextually equivalent to it
--     (`⇝-≃`).

open import Data.List using ([])
open import Data.Nat.Properties using (m≤n+m)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong;
  subst₂)

open import Types
open import Consistency using (_↪ᵗ_; ε↪ᵗ)
open import CastTerms using (Term; Subst; renameᵗᵐ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import Elaborate using (compileᴱ)
open import ContextualEquivalence
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Steps
open import proof.LR.Semantic using (close)
open import proof.LR.Guarantee using (↠→^)
open import proof.LR.FreeTheorems using (∅⊢_⦂_)
open import proof.LR.Refl using (reflᵖ)
open import proof.Contextual.RenameRun using (upχs)
open import proof.Contextual.Approximation using (close-closed)
open import proof.Contextual.Running using (_⇝_; ⇝-refl; in-store; along;
  along-old; compiled⊢)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import proof.LR.WorldProps using (steps)
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-anti-≺; ℰ-anti-≻; ℰ-down)
open import experimental.RuntimeImprecision.Extrinsic.Approximation

private
  variable
    Δ Δ′ : TyCtx

-- a tag for a name that no value mentions
unused : TyVar Δ → Entry Δ Δ′
unused X = sealᴸ X (‵ `ℕ) (clo (ι⊑ι {Φ = []} {ι = `ℕ}) closedI)

-- what a run arrives at, in the world with the run's names
module _ {A} {N N′ : Term 0} (h : [] ⊨ N ⊑ N′ ⦂ A) where

  back : ∀ d n w (δ : Interp 0 0 (ΔL w) (ΔR w)) {M M′ : Term 0}
    → M ⇝ N → M′ ⇝ N′
    → ℰ d n (reflᵖ A) w δ (renameᵗᵐ ε↪ᵗ M) (renameᵗᵐ ε↪ᵗ M′)
  back d n w δ (_ , _ , r) (_ , χs′ , r′) with ↠→^ r | ↠→^ r′
      | steps (pre w) (upχs (storeR w) χs′)
  back ≺ n w δ (_ , χs , r) (_ , χs′ , r′) | j , s | k , s′
      | _ , _ , ρ , st =
    ℰ-down ≺ (m≤n+m n j) (reflᵖ A) w
      (ℰ-anti-≺ (reflᵖ A) (in-store (ΔL w) s)
        (steps→↠ (in-store (storeR w) s′)) st
        (along (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (along-old (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (at-world h ≺ n _ _))
    where
    old = λ X → renE (embedᶜˢ (upχs (ΔL w) χs)) ρ (tag w X)
  back ≻ n w δ (_ , χs , r) (_ , χs′ , r′) | j , s | k , s′
      | _ , _ , ρ , st =
    ℰ-down ≻ (m≤n+m n k) (reflᵖ A) w
      (ℰ-anti-≻ (reflᵖ A) (steps→↠ (in-store (ΔL w) s))
        (in-store (storeR w) s′) st
        (along (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (along-old (embedᶜˢ (upχs (ΔL w) χs)) old unused)
        (at-world h ≻ n _ _))
    where
    old = λ X → renE (embedᶜˢ (upχs (ΔL w) χs)) ρ (tag w X)

  ⇝-⊨ : ∀ {M M′} → ∅⊢ M ⦂ A → ∅⊢ M′ ⦂ A → M ⇝ N → M′ ⇝ N′
    → [] ⊨ M ⊑ M′ ⦂ A
  typedR (⇝-⊨ t t′ r r′) = t′
  run (⇝-⊨ t t′ r r′) d n w ηL ηR δ f σL σR G =
    subst₂ (ℰ d n (reflᵖ A) w δ) (sym (close₀ ηL σL t))
      (sym (close₀ ηR σR t′)) (back d n w δ r r′)
    where
    close₀ : ∀ {Θ N B} (η : 0 ↪ᵗ Θ) (σ : Subst Θ) → ∅⊢ N ⦂ B
      → close η σ N ≡ renameᵗᵐ ε↪ᵗ N
    close₀ {N = N} η σ t =
      trans (cong (close η σ) (sym (renameᵗᵐ-id N))) (close-closed η σ t)

-- a program that runs to a compiled one is equivalent to it
⇝-≃ : ∀ {M : Term 0} {N : G.GTerm 0} {A : Ty 0}
    (N⊢ : 0 ∣ᴳ [] ⊢ N ⦂ A) → ∅⊢ M ⦂ A → M ⇝ compileᴱ N⊢
  → M ≃ᶜ compileᴱ N⊢ ⦂ A
⇝-≃ N⊢ t r Γ =
  ⊨-≃ (closed-⊨ (⇝-⊨ (refl⊨ N⊢) t tN r ⇝-refl) t tN Γ)
    (closed-⊨ (⇝-⊨ (refl⊨ N⊢) tN t ⇝-refl r) tN t Γ)
  where
  tN = compiled⊢ N⊢
