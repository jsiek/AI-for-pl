module experimental.RuntimeImprecision.Extrinsic.Fundamental where

-- File Charter:
--   * The fundamental lemma over runtime imprecision: term precision of
--     the cast calculus (`proof.LR.CastPrecision`) implies the semantic
--     judgment (`Semantic`).  By induction on the derivation, one
--     compatibility lemma per rule.

open import Types
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.CastInduction using (
  castLemma)
open import experimental.RuntimeImprecision.Extrinsic.CompatTerm using (
  compat-x; compat-κ; compat-ƛ; compat-·; compat-⊕)
open import experimental.RuntimeImprecision.Extrinsic.CompatCast using (
  compat-⟨⟩; compat-⊑⟨⟩)
open import experimental.RuntimeImprecision.Extrinsic.CompatLam using (
  compat-Λ⊑Λ)
open import experimental.RuntimeImprecision.Extrinsic.CompatLamOnly using (
  compat-Λ⊑)
open import experimental.RuntimeImprecision.Extrinsic.CompatTyApp using (
  compat-•⊑•; compat-•⊑)

fundamental : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
    {M M′ A B p}
  → Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p
fundamental (x⊑x x∈) = compat-x x∈
fundamental (ƛ⊑ƛ N⊑) = compat-ƛ (fundamental N⊑)
fundamental (·⊑· L⊑ M⊑) =
  compat-· (fundamental L⊑) (fundamental M⊑)
fundamental (Λ⊑Λ lp v v′ V⊑) =
  compat-Λ⊑Λ lp v v′ (fundamental V⊑)
fundamental (Λ⊑ Anv z lo v V⊑) =
  compat-Λ⊑ Anv z lo v (fundamental V⊑)
fundamental (•⊑• M⊑ q r) = compat-•⊑• (fundamental M⊑) q r
fundamental (•⊑ M⊑ q r) = compat-•⊑ (fundamental M⊑) q r
fundamental (κ⊑κ κ) = compat-κ κ
fundamental (⊕⊑⊕ op L⊑ M⊑) =
  compat-⊕ op (fundamental L⊑) (fundamental M⊑)
fundamental (⟨⟩⊑⟨⟩ M⊑ c c′ e e′ r) =
  compat-⟨⟩ (castLemma) (fundamental M⊑) c c′ e e′ r
fundamental (⊑⟨⟩ M⊑ r) = compat-⊑⟨⟩ (fundamental M⊑) r
