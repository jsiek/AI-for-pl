module experimental.RuntimeImprecision.Extrinsic.CaseBProj where

-- File Charter:
--   * `proof.LR.CaseBProj` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Level using (lift)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc; zero)
open import Data.Product using (_,_; map₂; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉; ⌈_⌉ˢ; ♯-id; ♯-↦; ♯-∀; ♯-？)
open import CastTerms using ($; Value; _⟨_⟩; _《_》; inj)
open import Reduction using (expand; tag-untag)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (from-ground; other; same)
open import proof.LR.CastLemma using (castˢ; fromW)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastCaseL; CastHyp; CastHyp-↑; VarI; eL; eR; sL; sR; srcI;
  starFree; starFreeR; varW; σL; σR)
open import proof.LR.Relation using (baseInj; ≤′-trans; ≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  ℰᵍ-map; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂ᵀ; ℰ-stepL; ℰ-stepR; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB-↑;
  preB)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.GroundAgree using (ShapeRel; shape-cast; shape-prec;
  shapeOf)
open import proof.LR.CastCases using (untag)
open import experimental.RuntimeImprecision.Extrinsic.CastCases using (
  ℰ-blameStep)
open import proof.LR.CastCases2 using (castRen)
open import experimental.RuntimeImprecision.Extrinsic.CastCases2 using (
  typedCast)
open import proof.LR.CastCases3 using (collapse？ι; collapse？⇒; collapse？∀)
open import experimental.RuntimeImprecision.Extrinsic.CastCases3 using (
  StarView; funOfStar; starView; tagged; untagBad; ★≤-at)
open import proof.LR.CastCases4 using (aboveι; above⇒; above∀)
open import experimental.RuntimeImprecision.Extrinsic.CastCases4 using (gpair;
  pv; pι; p⇒; p∀; ℰ-step2)
open import experimental.RuntimeImprecision.Extrinsic.CaseBFun using (projR⇒)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

-- `★`'s `∀★` payload, the dead clause at `★ ⊑ ★`, is the pair clause
-- there
dead★→pair : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Wr}
  → allDead d k (★⊑★ {Φ = dead []}) w closedI W Wr
  → allPair d k (★⊑★ {Φ = pair Φ}) w δ W Wr
dead★→pair d k w f e le np =
  map₂ (ℰᵍ-map d _ _ (λ le′ w″ e′ V V′ → ★≤-at d (≤′-trans le′ le) w″))
    (f e le np)

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- `ι`
  untagBι′ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)} {ι}
      {ns : NonStar {ΔL w} (‵ ι)}
      {bl : NonStar {ΔL w} (‵ ι)}
      {br : NonStar {storeR w} (‵ ι)}
      {W Vr}
    → Value Vr → Value W → baseInj ι W Vr
    → ℰ d (suc k) (ι⊑ι {Φ = Φ} {ι = ι}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ} (‵ ι))
               ⦃ Ans = ns ⦄ ⌉ ⟩
          ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ′} (‵ ι))
              ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = ν′} (‵ ι))
                ⦃ Bns = br ⦄ ⌉ ⟩)
  untagBι′ ≺ k w {ns = ns} {bl} {br}
      (_《_》 v (inj ⦃ Gᵍ = ‵ ι″ ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Gns = ns₀ ⦄)) ($ κ)
      (refl , refl) =
    ℰ-stepL ≺ k ι⊑ι w (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns bl ($ κ))
      (ℰ-stepR ≺ k ι⊑ι w (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ br ($ κ))
        (ℰ-value ≺ k ι⊑ι w ($ κ) ($ κ) (lift (κ , refl , refl))))
  untagBι′ ≻ k w {ns = ns} {bl} {br}
      (_《_》 v (inj ⦃ Gᵍ = ‵ ι″ ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Gns = ns₀ ⦄)) ($ κ)
      (refl , refl) =
    ℰ-stepR ≻ k ι⊑ι w (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ br ($ κ))
      (ℰ-stepL ≻ k ι⊑ι w (untag ⦃ g = ι∼★ ⦄ ⦃ g′ = ★∼ι ⦄ ns bl ($ κ))
        (ℰ-value ≻ k ι⊑ι w ($ κ) ($ κ) (lift (κ , refl , refl))))

  untagBι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)} {ι}
      {bl : NonStar {ΔL w} (‵ ι)}
      {br : NonStar {storeR w} (‵ ι)} {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (ι⊑ι {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ′} (‵ ι))
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = ν′} (‵ ι))
                ⦃ Bns = br ⦄ ⌉ ⟩)
  untagBι d k w {ι = ι} vr (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} wv a)
      with ι′ ≟Base ι
  untagBι d k w {ι = ι} vr (tagged {Hᵍ = ‵ .ι} {H∼★ = ι∼★} wv (lift a))
      | yes refl = untagBι′ d k w vr wv a
  untagBι d k w {ι = ι} vr (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} wv a)
      | no ne =
    ℰ-blameStep d (suc k) ι⊑ι w (untagBad wv (λ { refl → ne refl }))
  untagBι d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) ι⊑ι w (untagBad wv (λ ()))
  untagBι d k w vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc k) ι⊑ι w (untagBad wv (λ ()))
  untagBι d k w vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc k) ι⊑ι w (untagBad wv (λ ()))

  projBι : ∀ d n w {Δ₁ Δ₁′} {Φ₁ : Corr Δ₁ Δ₁′}
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)} {ι}
      {bl : NonStar {ΔL w} (‵ ι)}
      {br : NonStar {storeR w} (‵ ι)} {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ₁}) w δ₁ Vl Vr
    → ℰ d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ′} (‵ ι))
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = ν′} (‵ ι))
                ⦃ Bns = br ⦄ ⌉ ⟩)
  projBι d zero w vl vr a = ℰ-zero d ι⊑ι w
  projBι ≺ (suc k) w vl vr a = untagBι ≺ k w vr (starView ≺ (suc k) w vl a)
  projBι ≻ (suc k) w vl vr a = untagBι ≻ k w vr (starView ≻ (suc k) w vl a)

  -- `★ ⇒ ★`: the left untags, the right by `projR⇒`
  untagB⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)}
      {bl : NonStar {ΔL w} (★ ⇒ ★)}
      {br : NonStar {storeR w} (★ ⇒ ★)} {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (⇒⊑⇒ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ′} ★⇒★)
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = ν′} ★⇒★)
                ⦃ Bns = br ⦄ ⌉ ⟩)
  untagB⇒ ≺ k w {bl = nonstar-⇒} vr
      (tagged {Hᵍ = ★⇒★} {H∼★ = ⇒∼★} {Hns = nonstar-⇒} wv a) =
    ℰ-stepL ≺ k (⇒⊑⇒ ★⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wv)
      (projR⇒ ≺ k w wv vr (funOfStar ≺ k w vr a))
  untagB⇒ ≻ k w {bl = nonstar-⇒} vr
      (tagged {Hᵍ = ★⇒★} {H∼★ = ⇒∼★} {Hns = nonstar-⇒} wv a) =
    ℰ-stepL ≻ (suc k) (⇒⊑⇒ ★⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wv)
      (projR⇒ ≻ (suc k) w wv vr (funOfStar ≻ k w vr a))
  untagB⇒ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑⇒ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untagB⇒ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑⇒ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untagB⇒ d k w vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑⇒ ★⊑★ ★⊑★) w (untagBad wv (λ ()))

  projB⇒ : ∀ d n w {Δ₁ Δ₁′} {Φ₁ : Corr Δ₁ Δ₁′}
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)}
      {bl : NonStar {ΔL w} (★ ⇒ ★)}
      {br : NonStar {storeR w} (★ ⇒ ★)} {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ₁}) w δ₁ Vl Vr
    → ℰ d n (⇒⊑⇒ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ′} ★⇒★)
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = ν′} ★⇒★)
                ⦃ Bns = br ⦄ ⌉ ⟩)
  projB⇒ d zero w vl vr a = ℰ-zero d (⇒⊑⇒ ★⊑★ ★⊑★) w
  projB⇒ ≺ (suc k) w vl vr a = untagB⇒ ≺ k w vr (starView ≺ (suc k) w vl a)
  projB⇒ ≻ (suc k) w vl vr a = untagB⇒ ≻ k w vr (starView ≻ (suc k) w vl a)

  -- `∀★`: both untag; the payload is the pair clause at `★ ⊑ ★`
  untagB∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)}
      {bl : NonStar {ΔL w} (`∀ ★)}
      {br : NonStar {storeR w} (`∀ ★)} {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (∀⊑∀ (★⊑★ {Φ = pair Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ′} ∀★)
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = ν′} ∀★)
                ⦃ Bns = br ⦄ ⌉ ⟩)
  untagB∀ ≺ k w {δ} {bl = nonstar-∀} {br = nonstar-∀}
      (_《_》 {μ = μr} wr (inj ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄
        ⦃ Gns = nonstar-∀ ⦄))
      (tagged {Hᵍ = ∀★} {H∼★ = ∀∼★} {Hns = nonstar-∀} wv a) =
    ℰ-stepL ≺ k (∀⊑∀ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
        ⦃ Gns = nonstar-∀ ⦄ wv)
      (ℰ-stepR ≺ k (∀⊑∀ ★⊑★) w
        (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
          ⦃ Gns = nonstar-∀ ⦄ wr)
        (ℰ-value ≺ k (∀⊑∀ ★⊑★) w wv wr
          (dead★→pair ≺ k w {δ = δ} (proj₂ a))))
  untagB∀ ≻ k w {δ} {bl = nonstar-∀} {br = nonstar-∀}
      (_《_》 {μ = μr} wr (inj ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄
        ⦃ Gns = nonstar-∀ ⦄))
      (tagged {Hᵍ = ∀★} {H∼★ = ∀∼★} {Hns = nonstar-∀} wv a) =
    ℰ-stepR ≻ k (∀⊑∀ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
        ⦃ Gns = nonstar-∀ ⦄ wr)
      (ℰ-stepL ≻ k (∀⊑∀ ★⊑★) w
        (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
          ⦃ Gns = nonstar-∀ ⦄ wv)
        (ℰ-value ≻ k (∀⊑∀ ★⊑★) w wv wr
          (dead★→pair ≻ k w {δ = δ} (proj₂ a))))
  untagB∀ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) (∀⊑∀ ★⊑★) w (untagBad wv (λ ()))
  untagB∀ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc k) (∀⊑∀ ★⊑★) w (untagBad wv (λ ()))
  untagB∀ d k w vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc k) (∀⊑∀ ★⊑★) w (untagBad wv (λ ()))

  projB∀ : ∀ d n w {Δ₁ Δ₁′} {Φ₁ : Corr Δ₁ Δ₁′}
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)}
      {bl : NonStar {ΔL w} (`∀ ★)}
      {br : NonStar {storeR w} (`∀ ★)} {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ₁}) w δ₁ Vl Vr
    → ℰ d n (∀⊑∀ (★⊑★ {Φ = pair Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ′} ∀★)
                ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = ν′} ∀★)
                ⦃ Bns = br ⦄ ⌉ ⟩)
  projB∀ d zero w vl vr a = ℰ-zero d (∀⊑∀ ★⊑★) w
  projB∀ ≺ (suc k) w vl vr a = untagB∀ ≺ k w vr (starView ≺ (suc k) w vl a)
  projB∀ ≻ (suc k) w vl vr a = untagB∀ ≻ k w vr (starView ≻ (suc k) w vl a)

------------------------------------------------------------------------
-- A left `？ c` against a right `？ c′` at a closed ground
------------------------------------------------------------------------

case？？ι : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι : Base} {B : Ty Δ}
    {D′ : Ty Δ′} ⦃ ★∼G : ν ⊢★∼ (‵ ι) ⦄ (c : ν ⊢ (‵ ι) ∼ B) ⦃ Bns : NonStar B ⦄
    ⦃ ★∼H : ν′ ⊢★∼ (‵ ι) ⦄ (c′ : ν′ ⊢ (‵ ι) ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼G ⦄ c ⦃ Bns = Bns ⦄)
      (？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
case？？ι {ι = ι} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r w h pC pA
    vl vr hyp
    with from-ground (‵ ι) c | from-ground (‵ ι) c′
case？？ι {ι = ι} ⦃ ★∼G = ★∼ι ⦄ .(id _) ⦃ ★∼H = ★∼ι ⦄ .(id _)
    ih L d n ★⊑★ r w {δ} h pC pA vl vr (t , a) | same | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique ι⊑ι r)
    (projBι d n w vl vr a)
case？？ι {ι = ι} ⦃ ★∼G = ★∼ι ⦄ .(id _) ⦃ ★∼H = ★∼ι ⦄ c′ ⦃ Dns = b′ ⦄ ih L d n
    ★⊑★ r w h pC pA vl vr hyp | same | other D≢ =
  ⊥-elim (D≢ (aboveι r (nonStar≢★ b′)))
case？？ι {ι = ι} {B = B} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ .(id _) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same
    with substᵗ (σL h) B ≟Ty (‵ ι)
case？？ι {ι = ι} {B = B} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ .(id _) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？ι (starFree h) c B≢ (sym eq))
case？？ι {ι = ι} {B = B} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ .(id _) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s ι⊑ι r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h)))) nothing
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = (‵ ι)}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ (id _) ⦃ Bns = nonstar-ι ⦄ ⌉
        (♯-？ ♯-id))
      (projBι d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql)) refl
          (L d k ι⊑ι r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？ι {ι = ι} {B = B} {D′} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (σL h) B ≟Ty (‵ ι) | substᵗ (σR h) D′ ≟Ty (‵ ι)
case？？ι {ι = ι} {B = B} {D′} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | yes eq | e′ =
  ⊥-elim (collapse？ι (starFree h) c B≢ (sym eq))
case？？ι {ι = ι} {B = B} {D′} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | no ne | yes eq′ =
  ⊥-elim (collapse？ι (starFreeR h) c′ D≢ (sym eq′))
case？？ι {ι = ι} {B = B} {D′} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr (t , a) | other B≢ | other D≢ | no ne | no ne′ =
  ℰ-step2 d n r w
    (expand ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl
      (λ eq → ne (sym eq)))
    (expand ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr
      (λ eq → ne′ (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s ι⊑ι r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h))))
      (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = (‵ ι)}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ (id _) ⦃ Bns = nonstar-ι ⦄ ⌉
        (♯-？ ♯-id))
      (projBι d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql))
          (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
          (ih d k ι⊑ι r _ (CastHyp-↑ h e) (preB refl) (PreB-↑ pA e)
            ql qr (tq , a′))))

case？？⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {B : Ty Δ}
    {D′ : Ty Δ′} ⦃ ★∼G : ν ⊢★∼ ★ ⇒ ★ ⦄ (c : ν ⊢ ★ ⇒ ★ ∼ B) ⦃ Bns : NonStar B ⦄
    ⦃ ★∼H : ν′ ⊢★∼ ★ ⇒ ★ ⦄ (c′ : ν′ ⊢ ★ ⇒ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼G ⦄ c ⦃ Bns = Bns ⦄)
      (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
case？？⇒ ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r w h pC pA
    vl vr hyp
    with from-ground ★⇒★ c | from-ground ★⇒★ c′
case？？⇒ ⦃ ★∼G = ★∼⇒ ⦄ .(id ★ ↦ id ★) ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★)
    ih L d n ★⊑★ r w {δ} h pC pA vl vr (t , a) | same | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (⇒⊑⇒ ★⊑★ ★⊑★) r)
    (projB⇒ d n w vl vr a)
case？？⇒ ⦃ ★∼G = ★∼⇒ ⦄ .(id ★ ↦ id ★) ⦃ ★∼H = ★∼⇒ ⦄ c′ ⦃ Dns = b′ ⦄ ih L d n
    ★⊑★ r w h pC pA vl vr hyp | same | other D≢ =
  ⊥-elim (D≢ (above⇒ r (nonStar≢★ b′)))
case？？⇒ {B = B} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same
    with substᵗ (σL h) B ≟Ty ★ ⇒ ★
case？？⇒ {B = B} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？⇒ (starFree h) c B≢ (sym eq))
case？？⇒ {B = B} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (⇒⊑⇒ ★⊑★ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h)))) nothing
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄ ⌉
        (♯-？ (♯-↦ ♯-id ♯-id)))
      (projB⇒ d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql)) refl
          (L d k (⇒⊑⇒ ★⊑★ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？⇒ {B = B} {D′} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (σL h) B ≟Ty ★ ⇒ ★ | substᵗ (σR h) D′ ≟Ty ★ ⇒ ★
case？？⇒ {B = B} {D′} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | yes eq | e′ =
  ⊥-elim (collapse？⇒ (starFree h) c B≢ (sym eq))
case？？⇒ {B = B} {D′} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | no ne | yes eq′ =
  ⊥-elim (collapse？⇒ (starFreeR h) c′ D≢ (sym eq′))
case？？⇒ {B = B} {D′} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr (t , a) | other B≢ | other D≢ | no ne | no ne′ =
  ℰ-step2 d n r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl
      (λ eq → ne (sym eq)))
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vr
      (λ eq → ne′ (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (⇒⊑⇒ ★⊑★ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h))))
      (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄ ⌉
        (♯-？ (♯-↦ ♯-id ♯-id)))
      (projB⇒ d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql))
          (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
          (ih d k (⇒⊑⇒ ★⊑★ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) (PreB-↑ pA e)
            ql qr (tq , a′))))

case？？∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {B : Ty Δ}
    {D′ : Ty Δ′} ⦃ ★∼G : ν ⊢★∼ `∀ ★ ⦄ (c : ν ⊢ `∀ ★ ∼ B) ⦃ Bns : NonStar B ⦄
    ⦃ ★∼H : ν′ ⊢★∼ `∀ ★ ⦄ (c′ : ν′ ⊢ `∀ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼G ⦄ c ⦃ Bns = Bns ⦄)
      (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
case？？∀ ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r w h pC pA
    vl vr hyp
    with from-ground ∀★ c | from-ground ∀★ c′
case？？∀ ⦃ ★∼G = ★∼∀ ⦄ .(∀ᶜ (id ★)) ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★))
    ih L d n ★⊑★ r w {δ} h pC pA vl vr (t , a) | same | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (∀⊑∀ ★⊑★) r)
    (projB∀ d n w vl vr a)
case？？∀ ⦃ ★∼G = ★∼∀ ⦄ .(∀ᶜ (id ★)) ⦃ ★∼H = ★∼∀ ⦄ c′ ⦃ Dns = b′ ⦄ ih L d n
    ★⊑★ r w h pC pA vl vr hyp | same | other D≢ =
  ⊥-elim (D≢ (above∀ r (nonStar≢★ b′)))
case？？∀ {B = B} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same
    with substᵗ (σL h) B ≟Ty `∀ ★
case？？∀ {B = B} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？∀ (starFree h) c B≢ (sym eq))
case？？∀ {B = B} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (∀⊑∀ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h)))) nothing
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄ ⌉
        (♯-？ (♯-∀ ♯-id)))
      (projB∀ d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql)) refl
          (L d k (∀⊑∀ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？∀ {B = B} {D′} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (σL h) B ≟Ty `∀ ★ | substᵗ (σR h) D′ ≟Ty `∀ ★
case？？∀ {B = B} {D′} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | yes eq | e′ =
  ⊥-elim (collapse？∀ (starFree h) c B≢ (sym eq))
case？？∀ {B = B} {D′} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢ | no ne | yes eq′ =
  ⊥-elim (collapse？∀ (starFreeR h) c′ D≢ (sym eq′))
case？？∀ {B = B} {D′} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr (t , a) | other B≢ | other D≢ | no ne | no ne′ =
  ℰ-step2 d n r w
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl
      (λ eq → ne (sym eq)))
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr
      (λ eq → ne′ (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (∀⊑∀ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h))))
      (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t
        ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄ ⌉
        (♯-？ (♯-∀ ♯-id)))
      (projB∀ d s w vl vr (𝒱-down d s≤ ★⊑★ w a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql))
          (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
          (ih d k (∀⊑∀ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) (PreB-↑ pA e)
            ql qr (tq , a′))))

------------------------------------------------------------------------
-- Ground variables, and the row
------------------------------------------------------------------------

-- the shapes of the two grounds are related
projAgree : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {G B : Ty Δ} {G′ D′ : Ty Δ′} → Ground G → Ground G′
  → ν ⊢ G ∼ B → NonStar B → ν′ ⊢ G′ ∼ D′ → NonStar D′
  → Φ ⊢ B ⊑ D′ → ShapeRel Φ (shapeOf G) (shapeOf G′)
projAgree g g′ c b c′ b′ r =
  subst (λ s → ShapeRel _ s _)
    (sym (shape-cast c (ground≢★ g) (nonStar≢★ b)))
    (subst (ShapeRel _ _)
      (sym (shape-cast c′ (ground≢★ g′) (nonStar≢★ b′)))
      (shape-prec r (nonStar≢★ b′)))

-- `？X` against `？Y`: the base case
varProj : ∀ d n {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φs Φt : Corr Δ Δ′}
    {X Y} (x : Φt ∋ X ↔ Y) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) {v v′} (eq : ν ‼ X ≡ v)
    (t : ★ToVar v) (eq′ : ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′) {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φs}) w (srcI h) Vl Vr
  → ℰ d n (X⊑Y x) w δ (castˢ (eL h) (fromW (sL h) X eq t) Vl)
      (castˢ (eR h) (fromW (sR h) Y eq′ t′) Vr)
varProj d n x w h eq t eq′ t′ vl vr a =
  VarI.fromP (varW h) x eq t eq′ t′ n vl vr a

caseV？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {B : Ty Δ} {D′ : Ty Δ′}
    {X Y} ⦃ ★∼G : ν ⊢★∼ ＇ X ⦄ (c : ν ⊢ ＇ X ∼ B) ⦃ Bns : NonStar B ⦄
    ⦃ ★∼H : ν′ ⊢★∼ ＇ Y ⦄ (c′ : ν′ ⊢ ＇ Y ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼G ⦄ c ⦃ Bns = Bns ⦄)
      (？_ ⦃ Gᵍ = ＇ Y ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
caseV？ (_! c) ⦃ Bns = () ⦄
caseV？ c@((gen c₀) A≢★) ⦃ Bns = b ⦄ c′ =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all b)
caseV？ (id (＇ _)) (_! c′) ⦃ Dns = () ⦄
caseV？ (id (＇ _)) c′@((gen c₀′) A≢★) ⦃ Dns = b′ ⦄ =
  ⊥-elim (var-to-nonstar-nonvar-impossible c′ nonvar-all b′)
caseV？ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ⦃ ★∼H = ★∼Xᵍ eq′ ⦄ (id (＇ _))
    d n ★⊑★ (X⊑Y x) w h pC pA vl vr (t , a) =
  varProj d n x w h eq from★-dynamic eq′ from★-dynamic vl vr a
caseV？ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ⦃ ★∼H = ★∼Xᶜ eq′ ⦄ (id (＇ _))
    d n ★⊑★ (X⊑Y x) w h pC pA vl vr (t , a) =
  varProj d n x w h eq from★-dynamic eq′ from★-cross vl vr a
caseV？ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ⦃ ★∼H = ★∼Xᵍ eq′ ⦄ (id (＇ _))
    d n ★⊑★ (X⊑Y x) w h pC pA vl vr (t , a) =
  varProj d n x w h eq from★-cross eq′ from★-dynamic vl vr a
caseV？ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ⦃ ★∼H = ★∼Xᶜ eq′ ⦄ (id (＇ _))
    d n ★⊑★ (X⊑Y x) w h pC pA vl vr (t , a) =
  varProj d n x w h eq from★-cross eq′ from★-cross vl vr a

-- the row: by the grounds, which are related (`projAgree`)
case？？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {G B : Ty Δ}
    {G′ D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄
    (c : ν ⊢ G ∼ B) ⦃ Bns : NonStar B ⦄ (Hᵍ : Ground G′)
    ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (？_ ⦃ Gᵍ = Gᵍ ⦄ ⦃ ★∼G = ★∼G ⦄ c ⦃ Bns = Bns ⦄)
      (？_ ⦃ Gᵍ = Hᵍ ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
case？？ ⦃ Gᵍ = g ⦄ c ⦃ Bns = b ⦄ g′ c′ ⦃ Dns = b′ ⦄ ih L d n p r w h pC pA
    vl vr hyp
    with gpair g g′ (projAgree g g′ c b c′ b′ r)
case？？ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ (＇ Y) ⦃ ★∼H = s′ ⦄ c′
    ⦃ Dns = b′ ⦄ ih L d n p r w h pC pA vl vr hyp | pv x =
  caseV？ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ⦃ ★∼H = s′ ⦄ c′ ⦃ Dns = b′ ⦄
    d n p r w h pC pA vl vr hyp
case？？ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ (‵ ι) ⦃ ★∼H = s′ ⦄ c′
    ⦃ Dns = b′ ⦄ ih L d n p r w h pC pA vl vr hyp | pι =
  case？？ι ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ⦃ ★∼H = s′ ⦄ c′ ⦃ Dns = b′ ⦄ ih L
    d n p r w h pC pA vl vr hyp
case？？ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ★⇒★ ⦃ ★∼H = s′ ⦄ c′
    ⦃ Dns = b′ ⦄ ih L d n p r w h pC pA vl vr hyp | p⇒ =
  case？？⇒ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ⦃ ★∼H = s′ ⦄ c′ ⦃ Dns = b′ ⦄ ih L
    d n p r w h pC pA vl vr hyp
case？？ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ∀★ ⦃ ★∼H = s′ ⦄ c′
    ⦃ Dns = b′ ⦄ ih L d n p r w h pC pA vl vr hyp | p∀ =
  case？？∀ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ ⦃ ★∼H = s′ ⦄ c′ ⦃ Dns = b′ ⦄ ih L
    d n p r w h pC pA vl vr hyp
