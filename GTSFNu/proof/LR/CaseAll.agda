module proof.LR.CaseAll where

-- File Charter:
--   * The cast lemma's rows with a left `∀ᶜ` against a right `∀ᶜ` or
--     `↦`, X left-only in the source and the target (notes/logrel-dgg.md,
--     "Left `∀ᶜ` against right `∀ᶜ`"): only the left instantiates;
--     case 7's `MainO` (`proof.LR.Case7Body`) with the whole right cast,
--     a value cast, as its right cast.
--   * `caseAllOnly`: against `∀ᶜ`.  Example: left `∀ᶜ (id X ↦ id ★)` from
--     `∀X.X→★`, right `∀ᶜ (id ★ ↦ id ★)` from `∀Y.★→★`, at
--     `∀X.X→★ ⊑ ∀Y.★→★` on both sides (X left-only).
--   * `caseAllFun`: against `↦`.  Example: left `∀ᶜ (id X ↦ id ★)` from
--     `∀X.X→★`, right `id ★ ↦ id ★`, at `∀X.X→★ ⊑ ★→★` on both sides.
--   * `caseAllPair`: `∀⊑∀` to `∀⊑∀`, both sides instantiate at the
--     clause's new names (`proof.LR.Case7Pair`, `MainP`).  Across
--     `∀⊑∀`/`∀⊑` the rows are impossible (`proof.LR.Positions`).

open import Data.Fin using (zero)
open import Data.Nat using (suc)
open import Types
open import Consistency
open import CastTerms using (Value; _《_》; all; fun)
open import proof.LR.Precision
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (castˢ; CastCase; CastHyp; eL; eR; sL; sR;
  srcI; σR)
open import proof.LR.Case7Body using (module MainO)
open import proof.LR.Case7Pair using (module MainP)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation

caseAllPair : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B) (c′ : extᵐ ν′ ⊢ C ∼ D)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ D)
      d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) (`∀ C) → PreB w (rights δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      (castˢ (eR h) (subst∼ (sR h) (∀ᶜ c′)) Vr)
caseAllPair c c′ ih p₁ r₁ d n w h pC pA vl vr hyp =
  MainP.goal c c′ ih d n p₁ r₁ w h pC pA vl vr hyp

caseAllOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B) (c′ : extᵐ ν′ ⊢ C ∼ D)
  → CastCase c (∀ᶜ c′)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ `∀ C) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ `∀ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) (`∀ C) → PreB w (rights δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      (castˢ (eR h) (subst∼ (sR h) (∀ᶜ c′)) Vr)
caseAllOnly c c′ ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c (∀ᶜ c′) (λ ()) (λ ()) ih d n Anv z p₁ Bnv zB r₁ w h
    pC pA vl vr hyp (vr 《 all 》)

caseAllFun : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C₁ C₂ D₁ D₂ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B)
    (c₁′ : flipᵐ ν′ ⊢ D₁ ∼ C₁) (c₂′ : ν′ ⊢ C₂ ∼ D₂)
  → CastCase c (c₁′ ↦ c₂′)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C₁ ⇒ C₂) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ D₁ ⇒ D₂) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) (C₁ ⇒ C₂) → PreB w (rights δ) (σR h) (D₁ ⇒ D₂)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      (castˢ (eR h) (subst∼ (sR h) (c₁′ ↦ c₂′)) Vr)
caseAllFun c c₁′ c₂′ ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c (c₁′ ↦ c₂′) (λ ()) (λ ()) ih d n Anv z p₁ Bnv zB r₁ w h
    pC pA vl vr hyp (vr 《 fun 》)
