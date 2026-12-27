module experimental.RuntimeImprecision.Extrinsic.CastCases2 where

-- File Charter:
--   * `proof.LR.CastCases2` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Maybe using (just; nothing)
open import proof.LR.SubstLemma using (from; to)
open import Data.Nat using (s≤s; _<_; _≤_; suc; zero)
open import Data.Nat.Properties using (<⇒≤; ≤-refl; ≤-trans)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym)
open import Data.Vec using (Vec; lookup)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; renameᵐ⇝; _⊢♯_)
import Coercion as C
open import CastTerms using (Value; _·_; _⟨_⟩; _《_》; fun; renameᵗᵐ; ⊢·; ⊢⟨⟩)
open import Reduction using (_—→_; β-⇒)
open import proof.LR.Precision
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  Typedᴿ-≡; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (
  funRel-down; funRel-mono; 𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-stepL; ℰ-stepR; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (app-core)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑; pre-typed; preB; pre≡)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastHyp; CastHyp-↑; eL; eR; flipHyp; sL; sR; srcI; σR)
open import proof.LR.CastCases2 using (castRen)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Clauses

------------------------------------------------------------------------
-- Plumbing
------------------------------------------------------------------------

-- both sides take a step
ℰ-both : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′
  → (∀ {s} → s < n → ℰ d s p w δ Ml′ Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-both d zero p w sl sr k = ℰ-zero d p w
ℰ-both ≺ (suc m) p w sl sr k =
  ℰ-stepL ≺ m p w sl (ℰ-stepR ≺ m p w sr (k ≤-refl))
ℰ-both ≻ (suc m) p w sl sr k =
  ℰ-stepR ≻ m p w sr (ℰ-stepL ≻ m p w sl (k ≤-refl))

private
  ⇒-inj : ∀ {Δ} {A B A′ B′ : Ty Δ} → A ⇒ B ≡ A′ ⇒ B′
    → (A ≡ A′) × (B ≡ B′)
  ⇒-inj refl = refl , refl

PreB-dom : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B}
  → PreB w Bs σ (A ⇒ B) → PreB w Bs σ A
PreB-dom pb = preB (proj₁ (⇒-inj (pre≡ pb)))

PreB-cod : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B}
  → PreB w Bs σ (A ⇒ B) → PreB w Bs σ B
PreB-cod pb = preB (proj₂ (⇒-inj (pre≡ pb)))

-- a right value cast between preimages by a valid coercion, typed
typedCast : ∀ {Δ′} {w : World} {Bs : Vec (Ty (ΔR w)) Δ′} {σ A B} {V}
    {μ : Env∼ (storeR w)}
  → PreB w Bs σ A → PreB w Bs σ B → Typedᴿ w (substᵗ (lookup Bs) A) V
  → (c : μ ⊢ substᵗ σ A ⇝ substᵗ σ B) → ΣR w ⊢♯ c
  → Typedᴿ w (substᵗ (lookup Bs) B) (V ⟨ c ⟩)
typedCast {σ = σ} {B = B} pa pb t c ok =
  typedᴿ (substᵗ σ B) (pre≡ pb) (⊢⟨⟩ (pre-typed pa t) c ok)

-- the right cast c′, read at any hypotheses, is valid in the right
-- store
ValidR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} → ν′ ⊢ C′ ∼ A′ → Set₁
ValidR {ν′ = ν′} c′ =
  ∀ {Δ} {ν : Env∼ Δ} {Φs Φt : Corr Δ _} {d w}
    {δ : Interp Δ _ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ΣR w ⊢♯ ⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)

------------------------------------------------------------------------
-- A left `↦` against a right `↦`
------------------------------------------------------------------------

case↦↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C C′ D D′ : Ty Δ′}
    (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
    (c′ : flipᵐ ν′ ⊢ C′ ∼ C) (d′ : ν′ ⊢ D ∼ D′)
  → ValidR c′ → CastCase c c′ → CastCase d d′
  → CastCase (c ↦ d) (c′ ↦ d′)
case↦↦ {C = C} {C′} {D} c d c′ d′ vc ihc ihd dr n (⇒⊑⇒ p₁ p₂)
    (⇒⊑⇒ r₁ r₂) w {δ} h pC pA {Vl} {Vr} vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w (vl 《 fun 》) (vr 《 fun 》)
    (from (fun⇔ dr n r₁ r₂ w) g)
  where
  g : Fun dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl)
        (castˢ (eR h) (subst∼ (sR h) (c′ ↦ d′)) Vr)
  g {w′} e {k₀} lt Wl Wr wl wr a tW =
    ℰᵍ-≡ (sym (cong (_· Wl) (castRen (ρL e) (sL h) (eL h) (c ↦ d) Vl′)))
      (sym (cong (_· Wr) (castRen (ρS e) (sR h) (eR h) (c′ ↦ d′) Vr′)))
      (ℰ-both dr (suc k₀) r₂ w′ (β-⇒ vl′ wl) (β-⇒ vr′ wr) (λ {s} s< →
          ℰ-bind₂ᵀ dr s p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′}
            (just (cast (⌈ dL ⌉ˢ (eL h′)))) (just (cast (⌈ dR ⌉ˢ (eR h′))))
            tApp
            (app-core dr s p₁ p₂ w′ vl′ vr′ nothing nothing tU
              (inner s<) (funAt s<)
              (λ e″ k≤ ql qr r → ℰ-value dr _ p₂ _ ql qr r))
            (Kd s)))
    where
    δ′ = δ ↑ᴵ e
    δ′s = srcI h ↑ᴵ e
    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    cL = subst∼ (sL (flipHyp h′)) c
    cR = subst∼ (sR (flipHyp h′)) c′
    dL = subst∼ (sL h′) d
    dR = subst∼ (sR h′) d′

    pC′ = PreB-↑ pC e
    pA′ = PreB-↑ pA e
    pCdom = PreB-dom pC′
    pCcod = PreB-cod pC′
    pAdom = PreB-dom pA′
    pAcod = PreB-cod pA′

    tU : Typedᴿ w′ (substᵗ (δr δ′) C) (castˢ (eR (flipHyp h′)) cR Wr)
    tU = typedCast pAdom pCdom tW (⌈ cR ⌉ˢ (eR (flipHyp h′)))
      (vc (flipHyp h′))

    tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
    tF = Typedᴿ-≡ (ren-rights (ρR e) (rights δ) (C ⇒ D))
      (Typedᴿ-mono e t)

    tApp : Typedᴿ w′ (substᵗ (δr δ′) D)
      (Vr′ · castˢ (eR (flipHyp h′)) cR Wr)
    tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
      (⊢· (pre-typed pC′ tF) (pre-typed pCdom tU))

    inner : ∀ {s} → s < suc k₀
      → ℰ dr s p₁ w′ δ′s (castˢ (eL (flipHyp h′)) cL Wl)
          (castˢ (eR (flipHyp h′)) cR Wr)
    inner {s} (s≤s s≤) =
      ihc dr s r₁ p₁ w′ (flipHyp h′) pAdom pCdom wl wr
        (tW , 𝒱-down dr s≤ r₁ w′ a)

    funAt : ∀ {s} → s < suc k₀ → Fun dr s p₁ p₂ w′ δ′s Vl′ Vr′
    funAt {s} s< = to (fun⇔ dr s p₁ p₂ w′)
      (funRel-down dr (<⇒≤ (≤-trans s< lt)) p₁ p₂ w′
        (funRel-mono dr n p₁ p₂ e f))

    Kd : ∀ s {w″} (e″ : w″ ⊒ w′) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 dr k p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
      → ℰ dr k r₂ w″ (δ′ ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ dL ⌉ˢ (eL h′)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ dR ⌉ˢ (eR h′)) ⟩)
    Kd s e″ {k} k≤ {Ql} {Qr} ql qr r tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h′) (eL h′) d Ql))
        (sym (castRen (ρS e″) (sR h′) (eR h′) d′ Qr))
        (ihd dr k p₂ r₂ _ (CastHyp-↑ h′ e″) (PreB-↑ pCcod e″)
          (PreB-↑ pAcod e″) ql qr (tq , r))
