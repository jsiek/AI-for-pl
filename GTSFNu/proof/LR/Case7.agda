module proof.LR.Case7 where

-- File Charter:
--   * Case 7 of the cast lemma (notes/logrel-dgg.md, "The cast lemma:
--     the case table"): a left `∀ᶜ c` against a right `gen c′`,
--     embedded as `νᶜ`, X left-only in the source (`∀⊑`).  Example:
--     left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`, right
--     `gen (id ★ ↦ ？X)` from `★→★` to `∀X.★→X`.
--   * Into `∀⊑` (`case7o`): only the left instantiates; the induction
--     hypothesis relates the left's body cast against the whole `gen`
--     (`proof.LR.Case7Body`, `MainO`).  The right's cast term is a
--     value when the cast is valid in the right store (`ValidR`, as for
--     `case↦↦`): validity carries `GenSafe` at `ν` (`genValue`).
--   * Into `∀⊑∀` (`case7`): both sides instantiate, the left by
--     `β-∀•` and the right by `β-ν•`; the induction hypothesis relates
--     the two bodies, from the source `gonly Φs` (X left-only, the
--     right's new variable an orphan) to the target `pair Φt`
--     (`proof.LR.Case7Gen`, `MainG`).  The right's cast term is a value
--     by validity, as for `case7o`.

open import Data.Fin using (zero)
open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Types
open import Consistency
open import CastTerms using (Value)
open import proof.LR.Precision
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (castˢ; CastCase; CastHyp; eL; eR; sL; sR;
  srcI; σR)
open import proof.LR.CastCases2 using (ValidR)
open import proof.LR.Case7Body using (genValue; module MainO)
open import proof.LR.Case7Gen using (module MainG)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation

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
