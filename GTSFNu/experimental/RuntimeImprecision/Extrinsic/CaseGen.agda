module experimental.RuntimeImprecision.Extrinsic.CaseGen where

-- File Charter:
--   * `proof.LR.CaseGen` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Fin using (suc; zero)
open import Data.Nat using (_≤_; _≤′_; suc; zero)
open import Data.Nat.Properties using (≤-trans; ≤′⇒≤)
open import Data.Product using (_,_; Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≢_; cong; refl;
  subst; sym)
open import Types
open import Consistency
open import Coercion using (SealEnv)
open import CastTerms using (Term; Value; _•; renameᵗᵐ; ⇑ᵗᵐ)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗ-id; renameᵗᵐ-preserves-Value)
open import proof.LR.Precision
open import experimental.RuntimeImprecision.Extrinsic.Case7Body using (
  PreB-only; Typedᴿ-only; δS; δT)
open import proof.LR.EagerCast using (Eager; NotInst)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ)
open import proof.LR.Relation using (Dir; ≤′-trans)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  Typedᴿ-≡; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down;
  𝒱-mono)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  Typedᴿ-mono; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  fromℰ; ℰ-stepL≤)
open import proof.LR.SubstLemma using (to)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (RenI;
  rleaf; rr≡; 𝒱-ren; 𝒱-substR)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastHyp; CastHyp-↑; eL; eR; only→𝒱; sL; sR; srcI; σR)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CaseLGen using (genValueL; stepG)
open import experimental.RuntimeImprecision.Extrinsic.CaseLGen using (hypGen;
  tG)
open import proof.LR.GroundAgree using (ShapeRel; shape-cast; shape-prec;
  shapeOf)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

-- a right projection from a ground: the ground has the shape of the
-- target's left type (for a left `gen`, that of its source, `shapeG`)
projShape : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′} {E : Ty Δ}
    {G D′ : Ty Δ′} (g : Ground G) (c′ : ν′ ⊢ G ∼ D′) (Dns : NonStar D′)
  → Φ ⊢ E ⊑ D′ → ShapeRel Φ (shapeOf E) (shapeOf G)
projShape g c′ Dns r =
  subst (ShapeRel _ _) (sym (shape-cast c′ (ground≢★ g) (nonStar≢★ Dns)))
    (shape-prec r (nonStar≢★ Dns))

------------------------------------------------------------------------
-- Case 5 against a right value cast
------------------------------------------------------------------------

module MainGV {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ T′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (g : ν′ ⊢ C′ ∼ T′)
    (ih : CastCase c g) (d : Dir) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′)
    (r₁ : only Φt ⊢ B ⊑ T′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) cG) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) g) Vr

  module Clause {n} (a : 𝒱 d n p w (srcI h) Vl Vr) {w′} (e : w′ ⊒ w)
      {n′} (le : n′ ≤′ n) (nw : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    t = tG w′ nw
    W₀ = leftW w′ t
    h₂ = hypGen h′ nw

    RI : RenI (wk-onlyᴿ {Ψ = Φs}) (srcI h′ ↑ᴼ nw) (δS h′ nw t)
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the source, weakened past the new name
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (wk-onlyᵖ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) Vr′
    src {s} s≤ =
      (to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) W₀)
          (to (𝒱-ren d s wk-onlyᴿ p W₀ RI)
            (subst (𝒱 d s p W₀ (srcI h′ ↑ᴼ nw) (⇑ᵗᵐ Vl′))
              (renameᵗᵐ-id Vr′)
              (𝒱-mono d s p (leftW⊒ w′ t)
                (𝒱-mono d s p e
                  (𝒱-down d (≤-trans s≤ (≤′⇒≤ le)) p w a))))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ nw t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tyR))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δT h′ nw t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′))
          (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    K {s} s≤ =
      ih d s (wk-onlyᵖ p) r₁ W₀ h₂
        (PreB-only h′ nw t (PreB-↑ preC e))
        (PreB-only h′ nw t (PreB-↑ preA e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′) vr′ (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δT h′ nw t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (λ s≤ → (K s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (entryᴼ nw) ((δ ↑ᴵ e) ↑ᴼ nw) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) g Vr′))
      (fromℰ d le r₁ W₀ body)

-- case 5 against a right value cast (`↦`, `∀ᶜ`, `gen`): the induction
-- hypothesis at the body against the whole right cast
caseGenVal : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → ∀ {C′ T′ : Ty Δ′} (g : ν′ ⊢ C′ ∼ T′) → T′ ≢ ★ → CastCase c g
  → (∀ {Θ} {νR νC : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
       (e : SealEnv νR νC) {V : Term Θ}
       → Value V → Value (castˢ e (subst∼ s g) V))
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (b : NonVar B)
      (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) C′ → PreB w (rights δ) (σR h) T′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) g) Vr)
caseGenVal c A≢★ ec ni g T≢★ ih gv d n p b z r₁ w h pC pA vl vr
    (ty , a) =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl)
    (gv (sR h) (eR h) vr)
    (only→𝒱 d n b z r₁ T≢★ w (λ e le nw →
      MainGV.Clause.out c A≢★ g ih d p r₁ w h pC pA vl vr ty a e le nw))
