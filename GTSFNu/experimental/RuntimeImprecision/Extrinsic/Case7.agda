module experimental.RuntimeImprecision.Extrinsic.Case7 where

-- File Charter:
--   * `proof.LR.Case7` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Fin using (zero)
open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Types
open import Consistency
open import CastTerms using (Value)
open import proof.LR.Precision
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastHyp; eL; eR; sL; sR; srcI; σR)
open import experimental.RuntimeImprecision.Extrinsic.CastCases2 using (ValidR)
open import proof.LR.Case7Body using (genValue)
open import experimental.RuntimeImprecision.Extrinsic.Case7Body using (
  module MainO)
open import experimental.RuntimeImprecision.Extrinsic.Case7Gen using (
  module MainG)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

-- case 7 with X left-only in the target, from the induction hypothesis
-- at the left's body against the whole right cast
case7o : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → ValidR ((gen c′) C≢★) → CastCase c ((gen c′) C≢★)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ `∀ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) C′ → PreB w (rights δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((gen c′) C≢★)) Vr)
case7o c c′ C≢★ vc ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c ((gen c′) C≢★) C≢★ (λ ()) ih d n Anv z p₁ Bnv zB r₁ w h
    pC pA vl vr hyp (genValue c′ C≢★ Anv p₁ (sR h) (eR h) (vc h) vr)

-- case 7 with X paired in the target, from the induction hypothesis at
-- the two bodies
case7 : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → ValidR ((gen c′) C≢★) → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (r₁ : pair Φt ⊢ B ⊑ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) C′ → PreB w (rights δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((gen c′) C≢★)) Vr)
case7 c c′ C≢★ vc ih Anv z p₁ r₁ d n w h pC pA vl vr hyp =
  MainG.goal c c′ C≢★ ih d n Anv z p₁ r₁ w h pC pA vl vr hyp
    (genValue c′ C≢★ Anv p₁ (sR h) (eR h) (vc h) vr)
