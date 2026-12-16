module proof.LR.CaseBProj where

-- File Charter:
--   * The row of a left `？ c` against a right `？ c′`
--     (`proof.LR.CastLemma`, `CastCase`; notes/logrel-dgg.md, "The cast
--     lemma: the case table").  The source is `★ ⊑ ★`; the two grounds
--     are related, by ground agreement on the casts out of them
--     (`projAgree`: `shape-cast` on both casts, `shape-prec` on the
--     target).
--       - Ground variables: c and c′ are identities, the base case
--         `VarI.fromP` (`varProj`).
--       - A closed ground H (`ι`, `★ ⇒ ★`, `∀★`), as `case!!`'s mirror:
--         if both casts are the identity at H, both sides project
--         (`projBι`, `projB⇒`, `projB∀`; a left tag other than H blames,
--         and the right's tag is the left's by `★`'s clause); if only
--         the right is, the left expands, both project, and the left
--         cast alone follows (`CastCaseL c`; the hypothesis at c against
--         `idᵍ H` would relate the left to an identity proxy the right
--         does not run, `proof.LR.DropId`); if neither is, both expand,
--         both project, and the hypothesis at c against c′ follows.
--         Only the left the identity contradicts precision (`aboveι`,
--         `above⇒`, `above∀`); a collapse is refuted by `starFree` or
--         `starFreeR`.
--   * Plumbing: `dead★→pair` (`★`'s `∀★` payload, the dead clause at
--     `★ ⊑ ★`, is the pair clause there; the converse of `pair→dead★`).

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n; ≤-refl)
open import Data.Product using (_,_; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj; $)
open import Reduction using (_—→_; expand; tag-untag)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeSafety.Progress using (from-ground; same; other)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰᵍ-map)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-stepR;
  ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; preB; PreB-↑)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.WorldProps using (⊒-refl)
open import proof.LR.GroundAgree using (ShapeRel; shapeOf; shape-cast;
  shape-prec)
open import proof.LR.CastLemma using (CastCase; CastCaseL; CastHyp; sL;
  sR; σR; νL; νR; goodS; CastHyp-↑; starFree; starFreeR; srcI; varR;
  varAt; ren-refl; fromW; VarI)
open import proof.LR.CastCases using (ℰ-blameStep; untag)
open import proof.LR.CastCases2 using (castRen; typedCast)
open import proof.LR.CastCases3 using (★-at; ★≤-at; StarView; tagged; starView;
  funOfStar; untagBad; collapse？ι; collapse？⇒; collapse？∀)
open import proof.LR.CastCases4 using (ℰ-step2; GPair; gpair; pv; pι;
  p⇒; p∀; aboveι; above⇒; above∀)
open import proof.LR.CaseBFun using (projR⇒)

------------------------------------------------------------------------
-- Both sides project at a closed ground
------------------------------------------------------------------------

-- the injection at `∀★`
injA : ∀ {Θ} (μ : Env∼ Θ) → μ ⊢ `∀ ★ ∼ ★
injA μ = _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ} ∀★) ⦃ Ans = nonstar-∀ ⦄

-- `★`'s `∀★` payload, the dead clause at `★ ⊑ ★`, is the pair clause
-- there
dead★→pair : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Wr}
  → allDead d k (★⊑★ {Φ = dead []}) w closedI W Wr
  → allPair d k (★⊑★ {Φ = pair Φ}) w δ W Wr
dead★→pair d k w f e le c₀ wf T₀ eqT ★ refl =
  ℰᵍ-map d _ _ (λ le′ w″ e′ V V′ → ★≤-at d (≤′-trans le′ le) w″)
    (f e le c₀ wf T₀ eqT)

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- `ι`
  untagBι′ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {μ μ′ : Env∼ (ΔL w)} {ν′ : Env∼ (storeR w)} {ι}
      {g : μ ⊢ ‵ ι ∼★} {ns : NonStar {ΔL w} (‵ ι)}
      {bl : NonStar {ΔL w} (‵ ι)}
      {br : NonStar {storeR w} (‵ ι)}
      {W Vr}
    → Value Vr → Value W → baseInj ι W Vr
    → ℰ d (suc k) (ι⊑ι {Φ = Φ} {ι = ι}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g ⦄ (idᵍ (‵ ι)) ⦃ Ans = ns ⦄ ⌉ ⟩
          ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ′} (‵ ι))
              ⦃ Bns = bl ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = ν′} (‵ ι))
                ⦃ Bns = br ⦄ ⌉ ⟩)
  untagBι′ ≺ k w {g = g} {ns} {bl} {br}
      (_《_》 v (inj ⦃ Gᵍ = ‵ ι″ ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄)) ($ κ)
      (refl , refl) =
    ℰ-stepL ≺ k ι⊑ι w (untag ⦃ g = g ⦄ ⦃ g′ = ★∼ι ⦄ ns bl ($ κ))
      (ℰ-stepR ≺ k ι⊑ι w (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ br ($ κ))
        (ℰ-value ≺ k ι⊑ι w ($ κ) ($ κ) (κ , refl , refl)))
  untagBι′ ≻ k w {g = g} {ns} {bl} {br}
      (_《_》 v (inj ⦃ Gᵍ = ‵ ι″ ⦄ ⦃ G∼★ = g₀ ⦄ ⦃ Gns = ns₀ ⦄)) ($ κ)
      (refl , refl) =
    ℰ-stepR ≻ k ι⊑ι w (untag ⦃ g = g₀ ⦄ ⦃ g′ = ★∼ι ⦄ ns₀ br ($ κ))
      (ℰ-stepL ≻ k ι⊑ι w (untag ⦃ g = g ⦄ ⦃ g′ = ★∼ι ⦄ ns bl ($ κ))
        (ℰ-value ≻ k ι⊑ι w ($ κ) ($ κ) (κ , refl , refl)))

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
  untagBι d k w {ι = ι} vr (tagged {Hᵍ = ‵ .ι} {H∼★ = ι∼★} wv a)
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
    with substᵗ (δl δ) B ≟Ty (‵ ι)
case？？ι {ι = ι} {B = B} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ .(id _) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？ι (starFree h) c B≢ (sym eq))
case？？ι {ι = ι} {B = B} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ .(id _) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s ι⊑ι r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast ⌈ subst∼ (sL h) c ⌉)) nothing
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = (‵ ι)}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ (id _) ⦃ Bns = nonstar-ι ⦄))
      (projBι d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql)) refl
          (L d k ι⊑ι r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？ι {ι = ι} {B = B} {D′} ⦃ ★∼G = ★∼ι ⦄ c ⦃ ★∼H = ★∼ι ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (δl δ) B ≟Ty (‵ ι) | substᵗ (σR h) D′ ≟Ty (‵ ι)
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
      (just (cast ⌈ subst∼ (sL h) c ⌉)) (just (cast ⌈ subst∼ (sR h) c′ ⌉))
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = (‵ ι)}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = (‵ ι) ⦄ ⦃ ★∼G = ★∼ι ⦄ (id _) ⦃ Bns = nonstar-ι ⦄))
      (projBι d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql))
          (sym (castRen (ρS e) (sR h) c′ Qr))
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
    with substᵗ (δl δ) B ≟Ty ★ ⇒ ★
case？？⇒ {B = B} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？⇒ (starFree h) c B≢ (sym eq))
case？？⇒ {B = B} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (⇒⊑⇒ ★⊑★ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast ⌈ subst∼ (sL h) c ⌉)) nothing
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄))
      (projB⇒ d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql)) refl
          (L d k (⇒⊑⇒ ★⊑★ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？⇒ {B = B} {D′} ⦃ ★∼G = ★∼⇒ ⦄ c ⦃ ★∼H = ★∼⇒ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (δl δ) B ≟Ty ★ ⇒ ★ | substᵗ (σR h) D′ ≟Ty ★ ⇒ ★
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
      (just (cast ⌈ subst∼ (sL h) c ⌉)) (just (cast ⌈ subst∼ (sR h) c′ ⌉))
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄))
      (projB⇒ d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql))
          (sym (castRen (ρS e) (sR h) c′ Qr))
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
    with substᵗ (δl δ) B ≟Ty `∀ ★
case？？∀ {B = B} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr hyp | other B≢ | same | yes eq =
  ⊥-elim (collapse？∀ (starFree h) c B≢ (sym eq))
case？？∀ {B = B} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih L d n ★⊑★ r w
    {δ} h pC pA vl vr (t , a) | other B≢ | same | no ne =
  ℰ-stepL≤ d n r w
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl
      (λ eq → ne (sym eq)))
    (λ {s} s≤ → ℰ-bind₂ᵀ d s (∀⊑∀ ★⊑★) r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast ⌈ subst∼ (sL h) c ⌉)) nothing
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄))
      (projB∀ d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql)) refl
          (L d k (∀⊑∀ ★⊑★) r _ (CastHyp-↑ h e) (preB refl) ql qr
            (tq , a′))))
case？？∀ {B = B} {D′} ⦃ ★∼G = ★∼∀ ⦄ c ⦃ ★∼H = ★∼∀ ⦄ c′ ih L d n ★⊑★ r
    w {δ} h pC pA vl vr hyp | other B≢ | other D≢
    with substᵗ (δl δ) B ≟Ty `∀ ★ | substᵗ (σR h) D′ ≟Ty `∀ ★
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
      (just (cast ⌈ subst∼ (sL h) c ⌉)) (just (cast ⌈ subst∼ (sR h) c′ ⌉))
      (typedCast {ρ = δr δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t
        (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄))
      (projB∀ d s w vl vr (𝒱-down d s≤ ★⊑★ w (goodS h) a))
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) c Ql))
          (sym (castRen (ρS e) (sR h) c′ Qr))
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
  → ℰ d n (X⊑Y x) w δ (Vl ⟨ ⌈ fromW (sL h) X eq t ⌉ ⟩)
      (Vr ⟨ ⌈ fromW (sR h) Y eq′ t′ ⌉ ⟩)
varProj d n {X = X} {Y} x w h eq from★-dynamic eq′ from★-dynamic vl vr a =
  varAt h ★⊑★ (X⊑Y x)
    (ren-refl {μ = νL h} (fromW (sL h) X eq from★-dynamic))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq′ from★-dynamic))
    (VarI.fromP (varR h (⊒-refl w)) x eq from★-dynamic eq′ from★-dynamic n)
    vl vr a
varProj d n {X = X} {Y} x w h eq from★-dynamic eq′ from★-cross vl vr a =
  varAt h ★⊑★ (X⊑Y x)
    (ren-refl {μ = νL h} (fromW (sL h) X eq from★-dynamic))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq′ from★-cross))
    (VarI.fromP (varR h (⊒-refl w)) x eq from★-dynamic eq′ from★-cross n)
    vl vr a
varProj d n {X = X} {Y} x w h eq from★-cross eq′ from★-dynamic vl vr a =
  varAt h ★⊑★ (X⊑Y x)
    (ren-refl {μ = νL h} (fromW (sL h) X eq from★-cross))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq′ from★-dynamic))
    (VarI.fromP (varR h (⊒-refl w)) x eq from★-cross eq′ from★-dynamic n)
    vl vr a
varProj d n {X = X} {Y} x w h eq from★-cross eq′ from★-cross vl vr a =
  varAt h ★⊑★ (X⊑Y x)
    (ren-refl {μ = νL h} (fromW (sL h) X eq from★-cross))
    (ren-refl {μ = νR h} (fromW (sR h) Y eq′ from★-cross))
    (VarI.fromP (varR h (⊒-refl w)) x eq from★-cross eq′ from★-cross n)
    vl vr a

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
