module experimental.RuntimeImprecision.Extrinsic.CaseBFun where

-- File Charter:
--   * `proof.LR.CaseBFun` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (n≤1+n; ≤-refl)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; sym)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉; ⌈_⌉ˢ; ♯-id; ♯-↦; ♯-？)
import Coercion as C
open import CastTerms using ($; Value; _⟨_⟩; _《_》; all; fun; inj; seal; ƛ_; Λ_;
  νᵥ)
open import Reduction using (expand; ground; tag-untag)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (from-ground; other; same;
  to-ground)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-stepR; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑; preB)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastCaseL; CastHyp; CastHyp-↑; eL; eR; sL; sR; srcI; starFreeR;
  νCR; σR)
open import proof.LR.CastCases2 using (castRen)
open import experimental.RuntimeImprecision.Extrinsic.CastCases2 using (
  typedCast)
open import proof.LR.CastCases3 using (collapse!⇒; collapse？⇒)
open import experimental.RuntimeImprecision.Extrinsic.CastCases4 using (injR⇒)
open import proof.LR.CaseBFun using (projC)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- The right alone injects or projects at `★ ⇒ ★`
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- the right's injection after a relation at `⇒⊑⇒`
  injAfter⇒ : ∀ d n {A B} (q₁ : Φ ⊢ A ⊑ ★) (q₂ : Φ ⊢ B ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)} {Ml Mr}
    → ℰ d n (⇒⊑⇒ q₁ q₂) w δ Ml Mr
    → ℰ d n (⇒⊑★ q₁ q₂) w δ Ml
        (Mr ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ′} ★⇒★)
                ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩)
  injAfter⇒ d n q₁ q₂ w {μ′ = μ′} r =
    ℰ-bind₂ d n (⇒⊑⇒ q₁ q₂) (⇒⊑★ q₁ q₂) w nothing
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ′} ★⇒★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      r
      (λ e k≤ ql qr a →
        ℰ-value d _ (⇒⊑★ q₁ q₂) _ ql (qr 《 inj 》) (injR⇒ d _ _ a))

  -- the right's `ground` step at `★ ⇒ ★`, then its injection
  groundR⇒ : ∀ d n {A B} (q₁ : Φ ⊢ A ⊑ ★) (q₂ : Φ ⊢ B ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)} {C}
      {c′ : μ′ ⊢ C ⇝ ★ ⇒ ★} {Cns : NonStar C} {Ml Vr}
    → Value Vr → C ≢ ★ ⇒ ★
    → (∀ {s} → s ≤ n → ℰ d s (⇒⊑⇒ q₁ q₂) w δ Ml (Vr ⟨ c′ ⟩))
    → ℰ d n (⇒⊑★ q₁ q₂) w δ Ml
        (Vr ⟨ C._! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c′ ⦃ Ans = Cns ⦄ ⟩)
  groundR⇒ ≺ n q₁ q₂ w vr ne k =
    ℰ-stepR ≺ n (⇒⊑★ q₁ q₂) w
      (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
        vr ne)
      (injAfter⇒ ≺ n q₁ q₂ w (k ≤-refl))
  groundR⇒ ≻ zero q₁ q₂ w vr ne k = ℰ-zero ≻ (⇒⊑★ q₁ q₂) w
  groundR⇒ ≻ (suc m) q₁ q₂ w vr ne k =
    ℰ-stepR ≻ m (⇒⊑★ q₁ q₂) w
      (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
        vr ne)
      (injAfter⇒ ≻ m q₁ q₂ w (k (n≤1+n m)))

  -- the right's projection of a value related at `⇒⊑★`: it untags
  projR⇒ : ∀ d n {A B} {q₁ : Φ ⊢ A ⊑ ★} {q₂ : Φ ⊢ B ⊑ ★} w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {bns : NonStar (★ ⇒ ★)} {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (⇒⊑★ q₁ q₂) w δ Vl Vr
    → ℰ d n (⇒⊑⇒ q₁ q₂) w δ Vl
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ′} ★⇒★)
                ⦃ Bns = bns ⦄ ⌉ ⟩)
  projR⇒ ≺ n w {bns = nonstar-⇒} vl
      (wr 《 inj ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Gns = nonstar-⇒ ⦄ 》)
      (tt , f) =
    ℰ-stepR ≺ n (⇒⊑⇒ _ _) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wr)
      (ℰ-value ≺ n (⇒⊑⇒ _ _) w vl wr f)
  projR⇒ ≺ n w vl (wr 《 inj ⦃ Gᵍ = ＇ X ⦄ 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 inj ⦃ Gᵍ = ∀★ ⦄ 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 fun 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 all 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 νᵥ A≢★ gs 》) (() , f)
  projR⇒ ≺ n w vl (wr 《 seal 》) ()
  projR⇒ ≺ n w vl (ƛ N) ()
  projR⇒ ≺ n w vl (Λ v) ()
  projR⇒ ≺ n w vl ($ κ) ()
  projR⇒ ≻ zero w vl vr a = ℰ-zero ≻ (⇒⊑⇒ _ _) w
  projR⇒ ≻ (suc k) w {bns = nonstar-⇒} vl
      (wr 《 inj ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Gns = nonstar-⇒ ⦄ 》)
      (tt , f) =
    ℰ-stepR ≻ k (⇒⊑⇒ _ _) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wr)
      (ℰ-value ≻ k (⇒⊑⇒ _ _) w vl wr f)
  projR⇒ ≻ (suc k) w vl (wr 《 inj ⦃ Gᵍ = ＇ X ⦄ 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 inj ⦃ Gᵍ = ∀★ ⦄ 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 fun 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 all 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 νᵥ A≢★ gs 》) (() , f)
  projR⇒ ≻ (suc k) w vl (wr 《 seal 》) ()
  projR⇒ ≻ (suc k) w vl (ƛ N) ()
  projR⇒ ≻ (suc k) w vl (Λ v) ()
  projR⇒ ≻ (suc k) w vl ($ κ) ()

------------------------------------------------------------------------
-- Any left cast into a function type against a right `c′ !` at `★ ⇒ ★`
------------------------------------------------------------------------

-- if c′ is the identity, the left cast alone and the right's
-- injection; otherwise the right's `ground` step, the hypothesis at
-- `⇒⊑⇒`, the injection
bang⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B₁ B₂ : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B₁ ⇒ B₂)
    (c′ : ν′ ⊢ C′ ∼ ★ ⇒ ★) ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′)
      (r₁ : Φt ⊢ B₁ ⊑ ★) (r₂ : Φt ⊢ B₂ ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑★ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bang⇒ cl c′ ih L dr n p r₁ r₂ w h pC vl vr hyp
    with to-ground ★⇒★ c′
bang⇒ cl .(id ★ ↦ id ★) ih L dr n p r₁ r₂ w h pC vl vr hyp
    | same =
  injAfter⇒ dr n r₁ r₂ w (L dr n p (⇒⊑⇒ r₁ r₂) w h pC vl vr hyp)
bang⇒ {C′ = C′} cl c′ ih L dr n p r₁ r₂ w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty ★ ⇒ ★
bang⇒ {C′ = C′} cl c′ ih L dr n p r₁ r₂ w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!⇒ (starFreeR h) c′ C≢ eq)
bang⇒ {C′ = C′} cl c′ ih L dr n p r₁ r₂ w h pC vl vr (t , a)
    | other C≢ | no ne =
  groundR⇒ dr n r₁ r₂ w vr ne (λ s≤ →
    ih dr _ p (⇒⊑⇒ r₁ r₂) w h pC (preB refl) vl vr
      (t , 𝒱-down dr s≤ p w a))

------------------------------------------------------------------------
-- A left `↦` against a right `c′ !`
------------------------------------------------------------------------

-- by precision the ground is `★ ⇒ ★`
case↦! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C′ G′ : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (Hᵍ : Ground G′) ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase (c ↦ d) c′ → CastCaseL (c ↦ d)
  → CastCase (c ↦ d) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case↦! c d g c′ ⦃ Cns = () ⦄ ih L dr n (⇒⊑★ p₁ p₂) r
case↦! c d ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a ⦄ ih L dr n p@(⇒⊑⇒ p₁ p₂)
    (⇒⊑★ r₁ r₂) w h pC pA vl vr hyp =
  bang⇒ (c ↦ d) c′ ⦃ Cns = a ⦄ ih L dr n p r₁ r₂ w h pC vl vr hyp
case↦! c d (＇ Y) () ih L dr n (⇒⊑⇒ p₁ p₂) r
case↦! c d (‵ ι) () ih L dr n (⇒⊑⇒ p₁ p₂) r
case↦! c d ∀★ (gen_ ⦃ z∈B = () ⦄ c₀ n′) ih L dr n (⇒⊑⇒ p₁ p₂) r

-- after the right's `expand`: its projection, then the hypothesis at
-- the left against c′ in the projection's future
projThen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {D′ : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (c′ : ν′ ⊢ ★ ⇒ ★ ∼ D′)
  → CastCase (c ↦ d) c′
  → ∀ dr s {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ ★) (p₂ : Φs ⊢ B ⊑ ★)
      (r : Φt ⊢ A′ ⇒ B′ ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr → Typedᴿ w ★ Vr
  → 𝒱 dr s (⇒⊑★ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr s r w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′)
        (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = νCR h} ★⇒★)
                ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩))
projThen c d c′ ih dr s p₁ p₂ r w {δ} h pA vl vr t a =
  ℰ-bind₂ᵀ dr s (⇒⊑⇒ p₁ p₂) r w {δ₁ = srcI h} {δ₂ = δ}
    (just (cast (⌈ subst∼ (sL h) (c ↦ d) ⌉ˢ (eL h))))
    (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
    (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
      (preB refl) (preB refl) t projC (♯-？ (♯-↦ ♯-id ♯-id)))
    (projR⇒ dr s w vl vr a)
    (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
      ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) (c ↦ d) Ql))
        (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
        (ih dr k (⇒⊑⇒ p₁ p₂) r _ (CastHyp-↑ h e) (preB refl)
          (PreB-↑ pA e) ql qr (tq , a′)))

case↦？⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {D′ : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (c′ : ν′ ⊢ ★ ⇒ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → CastCase (c ↦ d) c′ → CastCaseL (c ↦ d)
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ ★) (p₂ : Φs ⊢ B ⊑ ★)
      (r : Φt ⊢ A′ ⇒ B′ ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑★ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c′ ⦃ Bns = Dns ⦄))
        Vr)
case↦？⇒ c d c′ ih L dr n p₁ p₂ r w h pA vl vr hyp
    with from-ground ★⇒★ c′
case↦？⇒ c d .(id ★ ↦ id ★) ih L dr n p₁ p₂ r w {δ} h pA {Vl} {Vr}
    vl vr (t , a) | same =
  ℰ-bind₂ᵀ dr n (⇒⊑⇒ p₁ p₂) r w {δ₁ = srcI h} {δ₂ = δ}
    (just (cast (⌈ subst∼ (sL h) (c ↦ d) ⌉ˢ (eL h)))) nothing
    (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
      (preB refl) (preB refl) t projC (♯-？ (♯-↦ ♯-id ♯-id)))
    (projR⇒ dr n w vl vr a)
    (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
      ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) (c ↦ d) Ql)) refl
        (L dr k (⇒⊑⇒ p₁ p₂) r _ (CastHyp-↑ h e) (preB refl) ql qr
          (tq , a′)))
case↦？⇒ {D′ = D′} c d c′ ih L dr n p₁ p₂ r w h pA vl vr hyp
    | other D≢ with substᵗ (σR h) D′ ≟Ty ★ ⇒ ★
case↦？⇒ {D′ = D′} c d c′ ih L dr n p₁ p₂ r w h pA vl vr hyp
    | other D≢ | yes eq =
  ⊥-elim (collapse？⇒ (starFreeR h) c′ D≢ (sym eq))
case↦？⇒ {D′ = D′} c d c′ ih L ≺ n p₁ p₂ r w h pA vl vr (t , a)
    | other D≢ | no ne =
  ℰ-stepR ≺ n r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr (λ eq → ne (sym eq)))
    (projThen c d c′ ih ≺ n p₁ p₂ r w h pA vl vr t a)
case↦？⇒ {D′ = D′} c d c′ ih L ≻ zero p₁ p₂ r w h pA vl vr hyp
    | other D≢ | no ne = ℰ-zero ≻ r w
case↦？⇒ {D′ = D′} c d c′ ih L ≻ (suc m) p₁ p₂ r w h pA vl vr (t , a)
    | other D≢ | no ne =
  ℰ-stepR ≻ m r w
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr (λ eq → ne (sym eq)))
    (projThen c d c′ ih ≻ m p₁ p₂ r w h pA vl vr t
      (𝒱-down ≻ (n≤1+n m) (⇒⊑★ p₁ p₂) w a))

-- by precision the ground is `★ ⇒ ★`
case↦？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {G′ D′ : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (Hᵍ : Ground G′) ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′)
    ⦃ Dns : NonStar D′ ⦄
  → CastCase (c ↦ d) c′ → CastCaseL (c ↦ d)
  → CastCase (c ↦ d) (？_ ⦃ Gᵍ = Hᵍ ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
case↦？ c d g c′ ⦃ Dns = () ⦄ ih L dr n (⇒⊑★ p₁ p₂) (⇒⊑★ r₁ r₂)
case↦？ c d ★⇒★ ⦃ ★∼H = ★∼⇒ ⦄ c′ ⦃ Dns = b ⦄ ih L dr n (⇒⊑★ p₁ p₂)
    r@(⇒⊑⇒ r₁ r₂) w h pC pA vl vr hyp =
  case↦？⇒ c d c′ ⦃ Dns = b ⦄ ih L dr n p₁ p₂ r w h pA vl vr hyp
case↦？ c d (＇ Y) () ih L dr n (⇒⊑★ p₁ p₂) (⇒⊑⇒ r₁ r₂)
case↦？ c d (‵ ι) () ih L dr n (⇒⊑★ p₁ p₂) (⇒⊑⇒ r₁ r₂)
case↦？ c d ∀★ (inst_ ⦃ z∈A = () ⦄ c₀ n′) ih L dr n (⇒⊑★ p₁ p₂)
    (⇒⊑⇒ r₁ r₂)
