module proof.LR.Fundamental where

-- File Charter:
--   * The fundamental lemma of the logical relation (notes/logrel-dgg.md,
--     Section 6.8): term precision of the cast calculus
--     (`proof.LR.CastPrecision`) implies the semantic judgment
--     (`proof.LR.Semantic`).  By induction on the derivation, one
--     compatibility lemma per rule (`proof.LR.Compat*`).
--   * The cast rule uses the cast lemma (`proof.LR.CastInduction`,
--     `castLemma`), which takes option Q's two open link rows
--     (`proof.LR.F3Rows`, notes/step2-design.md) as a premise; so does
--     `fundamental`.

open import Types
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Semantic
open import proof.LR.F3Rows using (F3Rows)
open import proof.LR.CastInduction using (castLemma)
open import proof.LR.CompatTerm using (compat-x; compat-κ; compat-ƛ;
  compat-·; compat-⊕)
open import proof.LR.CompatCast using (compat-⟨⟩; compat-⊑⟨⟩)
open import proof.LR.CompatLam using (compat-Λ⊑Λ)
open import proof.LR.CompatLamOnly using (compat-Λ⊑)
open import proof.LR.CompatTyApp using (compat-•⊑•; compat-•⊑)

fundamental : F3Rows → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
    {M M′ A B p}
  → Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ B ∶ p
fundamental f3 (x⊑x x∈) = compat-x x∈
fundamental f3 (ƛ⊑ƛ N⊑) = compat-ƛ (fundamental f3 N⊑)
fundamental f3 (·⊑· L⊑ M⊑) =
  compat-· (fundamental f3 L⊑) (fundamental f3 M⊑)
fundamental f3 (Λ⊑Λ lp v v′ V⊑) =
  compat-Λ⊑Λ lp v v′ (fundamental f3 V⊑)
fundamental f3 (Λ⊑ Anv z lo v V⊑) =
  compat-Λ⊑ Anv z lo v (fundamental f3 V⊑)
fundamental f3 (•⊑• M⊑ q r) = compat-•⊑• (fundamental f3 M⊑) q r
fundamental f3 (•⊑ M⊑ q r) = compat-•⊑ (fundamental f3 M⊑) q r
fundamental f3 (κ⊑κ κ) = compat-κ κ
fundamental f3 (⊕⊑⊕ op L⊑ M⊑) =
  compat-⊕ op (fundamental f3 L⊑) (fundamental f3 M⊑)
fundamental f3 (⟨⟩⊑⟨⟩ M⊑ c c′ e e′ r) =
  compat-⟨⟩ (castLemma f3) (fundamental f3 M⊑) c c′ e e′ r
fundamental f3 (⊑⟨⟩ M⊑ r) = compat-⊑⟨⟩ (fundamental f3 M⊑) r
