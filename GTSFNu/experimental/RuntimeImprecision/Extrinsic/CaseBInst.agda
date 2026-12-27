module experimental.RuntimeImprecision.Extrinsic.CaseBInst where

-- File Charter:
--   * `proof.LR.CaseBInst` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Level using (lift)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc; zero)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Value; _⟨_⟩; _《_》; inj)
open import Reduction using (ground)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (other; same; to-ground)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂; ℰ-stepR; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  preB)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastCaseL; CastHyp; eL; eR; sL; sR; srcI; starFreeR; σR)
open import proof.LR.CastCases3 using (collapse!ι; collapse!∀)
open import proof.LR.CaseBInst using (injCι; injC∀; instShape; sbOf; shape-sb)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- Shapes
------------------------------------------------------------------------

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The right's injections
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  injRι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {ι} {Ql Qr}
    → 𝒱 d k (ι⊑ι {Φ = Φ} {ι = ι}) w δ Ql Qr
    → 𝒱 d k (ι⊑★ {Φ = Φ} {ι = ι}) w δ Ql
        (Qr ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ′} (‵ ι))
                ⦃ Ans = nonstar-ι ⦄ ⌉ ⟩)
  injRι ≺ k w (lift (κ , refl , refl)) = lift (refl , refl)
  injRι ≻ zero w a = tt
  injRι ≻ (suc k) w (lift (κ , refl , refl)) =
    lift (refl , refl)

  injBot : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {Ql Qr}
    → 𝒱 d k (bot-elim {Φ = Φ}) w δ Ql Qr
    → 𝒱 d k (bot⊑★ {Φ = Φ}) w δ Ql
        (Qr ⟨ ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ′} ∀★)
                ⦃ Ans = nonstar-∀ ⦄ ⌉ ⟩)
  injBot ≺ k w ()
  injBot ≻ k w ()

------------------------------------------------------------------------
-- A left cast against a right `c′ !` at `ι`
------------------------------------------------------------------------

-- the right's injection, after a relation at r′
injAfterι : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {B} {ι : Base} (r′ : Φ ⊢ B ⊑ ‵ ι)
    (r : Φ ⊢ B ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ′ : Env∼ (storeR w)}
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 d k r′ w₁ δ₁ Ql Qr
     → 𝒱 d k r w₁ δ₁ Ql (Qr ⟨ ⌈ injCι μ₁ ι ⌉ ⟩))
  → ∀ {Ml Mr} → ℰ d n r′ w δ Ml Mr → ℰ d n r w δ Ml (Mr ⟨ ⌈ injCι μ′ ι ⌉ ⟩)
injAfterι d n {ι = ι} r′ r w {μ′ = μ′} f R =
  ℰ-bind₂ d n r′ r w nothing (just (cast ⌈ injCι μ′ ι ⌉)) R
    (λ e k≤ ql qr a → ℰ-value d _ r _ ql (qr 《 inj 》) (f a))

bangι : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} {ι : Base} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ ‵ ι)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r′ : Φt ⊢ B ⊑ ‵ ι)
      (r : Φt ⊢ B ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql (Qr ⟨ ⌈ injCι μ₁ ι ⌉ ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = (‵ ι) ⦄ ⦃ G∼★ = ι∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bangι cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    with to-ground (‵ _) c′
bangι cl .(id _) ih L dr n p r′ r f w h pC vl vr hyp | same =
  injAfterι dr n r′ r w f (L dr n p r′ w h pC vl vr hyp)
bangι {C′ = C′} {ι = ι} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty ‵ ι
bangι {C′ = C′} {ι = ι} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!ι (starFreeR h) c′ C≢ eq)
bangι {C′ = C′} {ι = ι} cl c′ ih L ≺ n p r′ r f w h pC vl vr hyp
    | other C≢ | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≺ n r′ r w f
      (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bangι {C′ = C′} {ι = ι} cl c′ ih L ≻ zero p r′ r f w h pC vl vr hyp
    | other C≢ | no ne = ℰ-zero ≻ r w
bangι {C′ = C′} {ι = ι} cl c′ ih L ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w a)))

------------------------------------------------------------------------
-- A left cast against a right `c′ !` at `∀★`
------------------------------------------------------------------------

-- the right's injection, after a relation at r′
injAfter∀ : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {B} (r′ : Φ ⊢ B ⊑ `∀ ★)
    (r : Φ ⊢ B ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ′ : Env∼ (storeR w)}
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 d k r′ w₁ δ₁ Ql Qr
     → 𝒱 d k r w₁ δ₁ Ql (Qr ⟨ ⌈ injC∀ μ₁ ⌉ ⟩))
  → ∀ {Ml Mr} → ℰ d n r′ w δ Ml Mr → ℰ d n r w δ Ml (Mr ⟨ ⌈ injC∀ μ′ ⌉ ⟩)
injAfter∀ d n r′ r w {μ′ = μ′} f R =
  ℰ-bind₂ d n r′ r w nothing (just (cast ⌈ injC∀ μ′ ⌉)) R
    (λ e k≤ ql qr a → ℰ-value d _ r _ ql (qr 《 inj 》) (f a))

bang∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r′ : Φt ⊢ B ⊑ `∀ ★)
      (r : Φt ⊢ B ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql (Qr ⟨ ⌈ injC∀ μ₁ ⌉ ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bang∀ cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    with to-ground ∀★ c′
bang∀ cl .(∀ᶜ (id ★)) ih L dr n p r′ r f w h pC vl vr hyp | same =
  injAfter∀ dr n r′ r w f (L dr n p r′ w h pC vl vr hyp)
bang∀ {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty `∀ ★
bang∀ {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!∀ (starFreeR h) c′ C≢ eq)
bang∀ {C′ = C′} cl c′ ih L ≺ n p r′ r f w h pC vl vr hyp
    | other C≢ | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≺ n r′ r w f
      (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bang∀ {C′ = C′} cl c′ ih L ≻ zero p r′ r f w h pC vl vr hyp
    | other C≢ | no ne = ℰ-zero ≻ r w
bang∀ {C′ = C′} cl c′ ih L ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w a)))

-- at `ι`: the target is `ι ⊑ ★`
instι! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {B : Ty Δ}
    {C′ : Ty Δ′} {ι} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ ‵ ι)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase ((inst c) B≢★) c′ → CastCaseL ((inst c) B≢★)
  → CastCase ((inst c) B≢★)
      (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
instι! {B = B} c B≢★ c′ ⦃ Cns = a′ ⦄ ih L d n p r
    with shape-sb B (sbOf (instShape c B≢★ (‵ _) c′ a′ p))
instι! c B≢★ c′ ⦃ Cns = a′ ⦄ ih L d n p ι⊑★ | refl =
  λ w h pC pA vl vr hyp →
  bangι ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄ ih L d n p ι⊑ι ι⊑★
    (λ {k} {w₁} → injRι d k w₁) w h pC vl vr hyp
