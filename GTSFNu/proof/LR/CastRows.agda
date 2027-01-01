module proof.LR.CastRows where

-- File Charter:
--   * The shapes of the cast induction's obligations
--     (`proof.LR.CastInduction`): `Below k`, the cast lemma at every
--     pair of eager casts whose sizes sum below k (the induction
--     hypothesis); `CaseAt c c′ p r`, the lemma at given casts and
--     given derivations; `IsLink p`, a derivation whose head is `∀⊑ᴸ`
--     (option Q's link rows, `proof.LR.LinkRows`); `Step c c′`, the
--     lemma at c, c′ from the hypothesis below their sizes; the
--     measures at bodies (`lt-bodies`, `lt!`, `lt？`); two empty
--     shapes (`noZero★`, `pairNotOnly`).

open import Data.Nat using (_+_; _<_; ℕ; suc; s≤s)
open import Types
open import Consistency
open import CastTerms using (Value)
open import proof.Consistency using (castSize)
open import Data.Empty using (⊥)
open import Data.Fin using (zero)
open import Data.Nat.Properties using (+-monoʳ-≤; +-monoʳ-<; n≤1+n; n<1+n)
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (castˢ; CastCase; CastHyp; eL; eR; sL; sR;
  srcI; σR)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation

-- a derivation whose head is `∀⊑ᴸ`
data IsLink {Δ Δ′} {Φ : Corr Δ Δ′} : ∀ {A B} → Φ ⊢ A ⊑ B → Set where
  isLink : ∀ {A B Y} {y : Φ ∋ Y rv} {a : NonVar A} {z : zero ∈ᵗ A}
    {p : link Y Φ ⊢ A ⊑ B} → IsLink (∀⊑ᴸ y a z p)

-- the hypothesis at two binders' bodies is at a smaller pair of casts
lt-bodies : ∀ a a′ → a + a′ < suc a + suc a′
lt-bodies a a′ = s≤s (+-monoʳ-≤ a (n≤1+n a′))

-- the measure at a right injection's cast
lt! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ G′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
    ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
  → castSize c + castSize c′ < castSize c + castSize (c′ !)
lt! c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

-- the measure at a right projection's cast
lt？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {G′ D′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
    ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → castSize c + castSize c′ < castSize c + castSize (？ c′)
lt？ c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

-- a `gen`'s target body has its variable, so it is not `★`
noZero★ : ∀ {Δ} → zero ∈ᵗ (★ {suc Δ}) → ⊥
noZero★ ()

-- a paired variable is not left-only
pairNotOnly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → pair Φ ∋ zero only → ⊥
pairNotOnly ()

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
  → PreB w (rights δ) (σR h) C′ → PreB w (rights δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′) Vr)

-- the lemma at two given casts, from the hypothesis below their sizes
Step : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′ → Set₁
Step c c′ =
  Eager c → Eager c′ → Below (castSize c + castSize c′) → CastCase c c′
