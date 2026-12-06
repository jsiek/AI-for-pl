module proof.LR.CompatCastR where

-- File Charter:
--   * The general right cast alone (`proof.LR.CastInductionR`,
--     `castLemmaR`) at the fundamental lemma's interpretations
--     (`castAtR`), the mirror of `proof.LR.CompatCast`'s `castAt` without
--     the left cast.
--   * Its hypotheses (`hypR`) are `hypF`'s right half: Φs = Φt = Φ,
--     `ls = leaf δ`, the right cast read through the store embedding
--     (`renAfter … idE`), store-entry leaves (`storeFreshP`,
--     `storeFreshO`, `storeFreshR`), every type a store variable
--     (`starFreeR`).  The base cases (`varFundR`): `selfR` is the
--     right's identity step at a store variable; `genToR`, `genFromR`
--     ask for Z paired and left-only in one Φ, which is impossible;
--     `selfOR` is the leaf itself.
--   * Example: left `Λ ƛ x`, right `(Λ ƛ y) ⟨gen c ↦ id ℕ⟩`-style upcasts
--     of a value related to itself at `reflᵖ A`, as the composite's copy
--     (`proof.Compose.FactorDyn`) needs.

open import Data.Empty using (⊥-elim)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩)
open import Reduction using (β-id)
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Semantic
open import proof.LR.InterpProps using (≈ᴵ-sym; 𝒱-resp; ℰ-resp;
  Typedᴿ-resp; ℰᵍ-≡)
open import proof.LR.ConvBase using (↔-only-⊥; ℰ-steps?; stay; step)
open import proof.LR.ConvLemma using (storeFreshP; storeFreshO; both)
open import proof.LR.ConvRight using (storeFreshR)
open import proof.LR.ConvLambda using (preI)
open import proof.LR.CastSubst using (_≅ᶜ_; ≅ᶜ-⟨⟩; renAfter; idE;
  subst-ren)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CompatCast using (storeI; storeI≈; storeF; storeSv;
  VarFacts; factsF; VarFacts-↑; Shape; shapeRen; shapeFlip; CastRel-≡;
  module Shape; module VarFacts)
open import proof.LR.CaseRStatement using (VarIR; CastHypR; CastCaseR)
open import proof.LR.CastInductionR using (castLemmaR)
open import proof.LR.CompatBase using (goodF)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The base cases at the variables
------------------------------------------------------------------------

module _ (d : Dir) {Φ : Corr Δ Δ′} (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {βL βR}
    (vf : VarFacts Φ w δ βL βR)
    {ν′ : Env∼ Δ′} {νR : Env∼ (storeR w)} {σR : Δ′ ⇒ˢ storeR w}
    {sR : SubstEnv∼ ν′ νR σR} (hR : Shape sR βR) where

  varFundR : VarIR Φ Φ d w δ δ sR
  VarIR.selfR varFundR {Z} {Y′} x x′ k =
    CastRel-≡ d k (λ V → refl) (λ V → sym (≅ᶜ-⟨⟩ V (Shape.shSelf hR Y′)))
      (λ vl vr a →
        ℰ-steps? d k (X⊑Y x′) w (VarFacts.goodV vf) stay (step (β-id vr)) vl vr
          (to (𝒱-XY d k x′ w) (from (𝒱-XY d k x w) a)))
  VarIR.genToR varFundR x o eq′ t′ k = ⊥-elim (↔-only-⊥ x o)
  VarIR.genFromR varFundR o x eq′ t′ k = ⊥-elim (↔-only-⊥ x o)
  VarIR.selfOR varFundR o o′ k a =
    to (𝒱-X★ d k o′ w) (from (𝒱-X★ d k o w) a)

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

module _ (d : Dir) {Φ : Corr Δ Δ′} {w : World} {ηL ηR} {ls}
    (f : FundI Φ w ηL ηR (storeI w ηL ηR ls)) where

  private
    g = goodF f

  hypR : ∀ {ν′} → CastHypR Φ Φ d w (storeI w ηL ηR ls) ν′
  CastHypR.νR (hypR {ν′}) = renameEnv∼ ηR ν′
  CastHypR.σR (hypR {ν′}) Y = ＇ toRenameᵗ ηR Y
  CastHypR.sR (hypR {ν′}) =
    renAfter {ν′ = renameEnv∼ ηR ν′} (toRenameᵗ ηR)
      (renameEnv∼-preserves ηR ν′) idE
  CastHypR.ls (hypR {ν′}) = ls
  CastHypR.good (hypR {ν′}) = g
  CastHypR.goodS (hypR {ν′}) = g
  CastHypR.freshP (hypR {ν′}) {Z} x =
    storeFreshP {d = d} {N = 0} {w = w} (g Z) {rk = both}
  CastHypR.freshO (hypR {ν′}) {Z} o = storeFreshO {d = d} {w = w} (g Z)
  CastHypR.freshR (hypR {ν′}) {Z} x =
    storeFreshR {d = d} {N = 0} {w = w} (g Z)
  CastHypR.freshPS (hypR {ν′}) {Z} x =
    storeFreshP {d = d} {N = 0} {w = w} (g Z) {rk = both}
  CastHypR.freshOS (hypR {ν′}) {Z} o = storeFreshO {d = d} {w = w} (g Z)
  CastHypR.freshRS (hypR {ν′}) {Z} x =
    storeFreshR {d = d} {N = 0} {w = w} (g Z)
  CastHypR.starFreeR (hypR {ν′}) Y ne ()
  CastHypR.varR (hypR {ν′}) e″ {νR′} eν =
    varFundR d _ (VarFacts-↑ (factsF f) e″)
      (shapeRen {ν₀ = renameEnv∼ ηR ν′} {ν = νR′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) eν)
  CastHypR.varRF (hypR {ν′}) e″ {νR′} eν =
    varFundR d _ (VarFacts-↑ (factsF f) e″)
      (shapeFlip {ν₀ = renameEnv∼ ηR ν′} {ν = νR′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) eν)

------------------------------------------------------------------------
-- The right cast alone at the fundamental lemma's interpretations
------------------------------------------------------------------------

castAtR : ∀ d n {Φ : Corr Δ Δ′} {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {C′ A′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ A′) → Eager c′
  → (p : Φ ⊢ A ⊑ C′) (r : Φ ⊢ A ⊑ A′)
  → FundI Φ w ηL ηR δ → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → Typedᴿ w (substᵗ (δr δ) C′) Vr
  → ℰ d n r w δ Vl (Vr ⟨ renameᵐᶜ ηR c′ ⟩)
castAtR d n {w = w} {ηL} {ηR} {δ} {ν′} {C′ = C′} {A′ = A′} c′ ec′ p r f
    {Vl} {Vr} vl vr a t =
  ℰ-resp d n r w (≈ᴵ-sym (storeI≈ f))
    (ℰᵍ-≡ refl
      (≅ᶜ-⟨⟩ Vr (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR ν′) c′))
      (castLemmaR c′ ec′ d n p r w (hypR d f⁰)
        (preI (storeSv d f⁰) C′) (preI (storeSv d f⁰) A′) vl vr
        (Typedᴿ-resp C′ (storeI≈ f) t , 𝒱-resp d n p w (storeI≈ f) a)))
  where
  f⁰ = storeF f
