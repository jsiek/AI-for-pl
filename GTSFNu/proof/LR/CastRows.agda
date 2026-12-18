module proof.LR.CastRows where

-- File Charter:
--   * The shapes of the cast induction's obligations
--     (`proof.LR.CastInduction`): `Below k`, the cast lemma at every
--     pair of eager casts whose sizes sum below k (the induction
--     hypothesis); `CaseAt c c′ p r`, the lemma at given casts and
--     given derivations; `IsLink p`, a derivation whose head is `∀⊑ᴸ`
--     (option Q's link rows, `proof.LR.LinkRows`).

open import Data.Fin using (zero)
open import Data.Nat using (ℕ; _+_; _<_)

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

-- a derivation whose head is `∀⊑ᴸ`
data IsLink {Δ Δ′} {Φ : Corr Δ Δ′} : ∀ {A B} → Φ ⊢ A ⊑ B → Set where
  isLink : ∀ {A B Y} {y : Φ ∋ Y rv} {a : NonVar A} {z : zero ∈ᵗ A}
    {p : link Y Φ ⊢ A ⊑ B} → IsLink (∀⊑ᴸ y a z p)
