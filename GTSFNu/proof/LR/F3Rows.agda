module proof.LR.F3Rows where

-- File Charter:
--   * The shapes of the cast induction's obligations
--     (`proof.LR.CastInduction`): `Below k`, the cast lemma at every
--     pair of eager casts whose sizes sum below k (the induction
--     hypothesis); `CaseAt c c′ p r`, the lemma at given casts and
--     given derivations.
--   * `F3Rows`: the two rows of the cast induction that have no Step 2
--     proof (notes/step2-design.md, Finding F3, open).  They are
--     premises of `castLemma`, of the fundamental lemma and of the
--     dynamic gradual guarantee, not postulates.  In both rows the
--     right's run is
--     `Vr ⟨ν̅β. c₁′⟩ —→ νβ:=★. Vr β ⟨c₁′⟩ —→[β₁:=★] (Vr β₁) ⟨c₁′⟩ —↠ U`
--     and the goal is the target's pair clause of the left value
--     against U; Step 1a's route related the left value to
--     `Vr ⟨c₁′[★/0]⟩`, a term Step 2's reduction never forms.
--       - `∀instOnly`: left `∀ᶜ c₁` against right `inst c₁′`, from a
--         source `∀⊑` (X left-only) to a target `∀⊑∀`;
--       - `genInstPair`: left `gen c` against right `inst c₁′`, into a
--         target `∀⊑∀`.
--     Each row is stated with the induction hypothesis below the two
--     casts' sizes, as the induction would use it.

open import Data.Fin using (zero)
open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Types
open import Consistency
open import CastTerms using (Value)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager)
open import proof.Consistency using (castSize)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; eL; eR;
  σR; srcI; castˢ)

-- the lemma at every pair of eager casts whose sizes sum below k
Below : ℕ → Set₁
Below k = ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c → Eager c′ → castSize c + castSize c′ < k → CastCase c c′

-- the lemma at two given casts and two given derivations
CaseAt : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′
  → {Φs Φt : Corr Δ Δ′} → Φs ⊢ C ⊑ C′ → Φt ⊢ A ⊑ A′ → Set₁
CaseAt {Δ} {Δ′} {ν} {ν′} {C} {A} {C′} {A′} c c′ {Φs} {Φt} p r =
  ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′) Vr)

-- Finding F3's two open rows
record F3Rows : Set₁ where
  field
    ∀instOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
        {C₁′ B″ : Ty (suc Δ′)} (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
        ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
        (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
      → Eager (∀ᶜ c₁) → Eager ((inst c₁′) B≢★)
      → Below (castSize (∀ᶜ c₁) + castSize ((inst c₁′) B≢★))
      → ∀ {Φs Φt : Corr Δ Δ′} (Cnv : NonVar C₁) (z : zero ∈ᵗ C₁)
          (q : only Φs ⊢ C₁ ⊑ `∀ C₁′) (r₁ : pair Φt ⊢ A₁ ⊑ B″)
      → CaseAt (∀ᶜ c₁) ((inst c₁′) B≢★) (∀⊑ Cnv z q) (∀⊑∀ r₁)
    genInstPair : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
        {B : Ty (suc Δ)} {C₁′ B″ : Ty (suc Δ′)} ⦃ Bnv : NonVar B ⦄
        ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
        ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
        (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
      → Eager ((gen c) A≢★) → Eager ((inst c₁′) B≢★)
      → Below (castSize ((gen c) A≢★) + castSize ((inst c₁′) B≢★))
      → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′)
          (r₁ : pair Φt ⊢ B ⊑ B″)
      → CaseAt ((gen c) A≢★) ((inst c₁′) B≢★) p (∀⊑∀ r₁)
