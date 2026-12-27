module experimental.RuntimeImprecision.Extrinsic.DropId where

-- File Charter:
--   * `proof.LR.DropId` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; suc; zero; ≤′-refl)
open import Data.Nat.Properties using (≤-trans; ≤′⇒≤)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (cong; refl; sym)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝; ⌈_⌉ˢ)
open import CastTerms
open import Reduction
open import proof.LR.Precision
open import proof.LR.Steps
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (IsInj⇒; ≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (
  funRel-down; funRel-mono; 𝒱-down; 𝒱≤-cast)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (app-core)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑; pre-typed; preB; pre≡)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  fromℰ; ℰ-stepL≤)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCaseL; CastHyp; CastHyp-↑; eL; flipHyp; sL; srcI; σR)
open import proof.LR.CastCases2 using (castRen)
open import experimental.RuntimeImprecision.Extrinsic.CastCases2 using (
  PreB-cod; PreB-dom; from⇒; to⇒)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- The left cast alone at a function cast: no stage is lost (the left's
-- `β-⇒` is counted in `≺` only, and the right applies its function to
-- the argument itself)
------------------------------------------------------------------------

-- the wrapped left function against the same right function
funL : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → Typedᴿ w (substᵗ (δr δ) (C ⇒ D)) Vr
  → funRel dr n p₁ p₂ w (srcI h) Vl Vr
  → funRel dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
funL {C = C} {D} c d ihc ihd dr n p₁ p₂ r₁ r₂ w {δ} h pC {Vl} {Vr}
    vl vr t f′ {w′} e {n′} le Wl Wr wl wr a tW =
  ℰᵍ-≡ (sym (cong (_· Wl) (castRen (ρL e) (sL h) (eL h) (c ↦ d) Vl′))) refl
    (fromℰ dr le r₂ w′
      (ℰ-stepL≤ dr n′ r₂ w′ (β-⇒ vl′ wl) (λ {s} s≤ →
        ℰ-bind₂ᵀ dr s p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′}
          (just (cast (⌈ dL ⌉ˢ (eL h′)))) nothing tApp
          (app-core dr s p₁ p₂ w′ vl′ vr′ nothing nothing tW
            (inner s≤) (funAt s≤)
            (λ e″ k≤ ql qr r → ℰ-value dr _ p₂ _ ql qr r))
          (Kd s))))
  where
  δ′ = δ ↑ᴵ e
  δ′s = srcI h ↑ᴵ e
  h′ = CastHyp-↑ h e
  Vl′ = renameᵗᵐ (ρL e) Vl
  Vr′ = renameᵗᵐ (ρS e) Vr
  vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
  vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
  cL = subst∼ (sL (flipHyp h′)) c
  dL = subst∼ (sL h′) d

  pC′ = PreB-↑ pC e
  pCdom = PreB-dom pC′
  pCcod = PreB-cod pC′

  tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
  tF = Typedᴿ-≡ (ren-rights (ρR e) (rights δ) (C ⇒ D))
    (Typedᴿ-mono e t)

  tApp : Typedᴿ w′ (substᵗ (δr δ′) D) (Vr′ · Wr)
  tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
    (⊢· (pre-typed pC′ tF) (pre-typed pCdom tW))

  inner : ∀ {s} → s ≤ n′
    → ℰ dr s p₁ w′ δ′s (castˢ (eL (flipHyp h′)) cL Wl) Wr
  inner {s} s≤ =
    ihc dr s r₁ p₁ w′ (flipHyp h′) pCdom wl wr
      (tW , 𝒱-down dr s≤ r₁ w′ (𝒱≤-cast dr le ≤′-refl r₁ w′ a))

  funAt : ∀ {s} → s ≤ n′ → funRel dr s p₁ p₂ w′ δ′s Vl′ Vr′
  funAt s≤ = funRel-down dr (≤-trans s≤ (≤′⇒≤ le)) p₁ p₂ w′
    (funRel-mono dr n p₁ p₂ e f′)

  Kd : ∀ s {w″} (e″ : w″ ⊒ w′) {k} → k ≤ s → ∀ {Ql Qr}
    → Value Ql → Value Qr → 𝒱 dr k p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
    → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
    → ℰ dr k r₂ w″ (δ′ ↑ᴵ e″)
        (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ dL ⌉ˢ (eL h′)) ⟩) Qr
  Kd s e″ {k} k≤ {Ql} {Qr} ql qr r tq =
    ℰᵍ-≡ (sym (castRen (ρL e″) (sL h′) (eL h′) d Ql)) refl
      (ihd dr k p₂ r₂ _ (CastHyp-↑ h′ e″) (PreB-↑ pCcod e″) ql qr
        (tq , r))

-- into `⇒⊑⇒`
caseL↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑⇒ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑⇒ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w (vl 《 fun 》) vr
    (to⇒ dr (funL c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr t
      (from⇒ dr f)))

-- a right value injected at `★ ⇒ ★` holds a function of type `★ ⇒ ★`
typed⇒ : ∀ {w : World} {Wr : Term (storeR w)} {μ} {A B}
    {cr : μ ⊢ A ⇝ B} → Inert cr → IsInj⇒ cr
  → Typedᴿ w ★ (Wr ⟨ cr ⟩) → Typedᴿ w (★ ⇒ ★) Wr
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ ★ refl (⊢⟨⟩ tw _ _)) =
  typedᴿ (★ ⇒ ★) refl tw
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (＇ X) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (‵ ι) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (A ⇒ B) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (`∀ A) () tr)
typed⇒ (inj ⦃ Gᵍ = ＇ X ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ‵ ι ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ∀★ ⦄) () t

-- into `⇒⊑★`: the right's function behind its injection at `★ ⇒ ★`,
-- read one stage down in `≻` on both sides (R1)
caseL↦★ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ ★) (p₂ : Φs ⊢ B ⊑ ★)
      (r₁ : Φt ⊢ A′ ⊑ ★) (r₂ : Φt ⊢ B′ ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑★ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑★ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl vr@(wv 《 i 》)
    (t , ij , f) =
  ℰ-value ≺ n (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr
    (ij , funL c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h (preB refl) vl wv
      (typed⇒ i ij t) f)
caseL↦★ c d ihc ihd ≻ zero p₁ p₂ r₁ r₂ w h vl vr hyp =
  ℰ-value ≻ zero (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr tt
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl vr@(wv 《 i 》)
    (t , ij , f) =
  ℰ-value ≻ (suc k) (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr
    (ij , funL c d ihc ihd ≻ k p₁ p₂ r₁ r₂ w h (preB refl) vl wv
      (typed⇒ i ij t) f)
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl (ƛ N) (t , ())
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl (Λ v) (t , ())
caseL↦★ c d ihc ihd ≺ n p₁ p₂ r₁ r₂ w h vl ($ κ) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl (ƛ N) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl (Λ v) (t , ())
caseL↦★ c d ihc ihd ≻ (suc k) p₁ p₂ r₁ r₂ w h vl ($ κ) (t , ())
