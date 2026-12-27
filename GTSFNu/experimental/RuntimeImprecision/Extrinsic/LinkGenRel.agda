module experimental.RuntimeImprecision.Extrinsic.LinkGenRel where

-- File Charter:
--   * `proof.LR.LinkGenRel` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Fin using (_≟_; suc; zero)
open import Data.Nat using (suc; zero)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
import Coercion as C
open import Coercion using (SealEnv; Sealed; kept; projVar; sealed⁺; sealed⁻;
  tagVar)
open import CastTerms using (Value; _⟨_⟩; _《_》; inj)
open import Reduction using (tag-untag)
open import proof.LR.Precision
open import proof.LR.World using (stay)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  entry-≡)
open import proof.LR.ConvBase using (stay; step)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-steps?;
  ℰ-zero)
open import proof.LR.SubstLemma using (from; to)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (𝒱-XY)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (CastRel)
open import experimental.RuntimeImprecision.Extrinsic.CastCases using (
  ℰ-blameStep)
open import experimental.RuntimeImprecision.Extrinsic.CastCases3 using (
  StarView; starView; tagged; untagBad)
open import experimental.RuntimeImprecision.Extrinsic.CaseLGen using (star★;
  tagStar)
open import proof.LR.CaseLInst using (seal-value)
open import experimental.RuntimeImprecision.Extrinsic.Case6Var using (linkE;
  sealE; unsealE)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- `α!` against `β ♭`
------------------------------------------------------------------------

-- `toP` at the new name: the left's tag against the right's unseal
toKeptLink : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀)
    {α β} E
  → tag w α ≡ E → leaf δs X₀ ≡ linkE β E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★ → ∀ {Ans}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ X∼★) (νY : ν′ ‼ Y ≡ v′) → v′ ≡ X♯
  → ∀ {Ans′}
  → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s xs eq νX (id (＇ α)) Ans ⟩)
      (λ V → V ⟨ tagVar {X = Y} s′ xr eq′ νY (id (＇ Y)) Ans′ ⟩)
toKeptLink d k w x {α} E eqT lq eY s kept refl νX vX {nonstar-X} s′ xr eq′
    νY vY vl vr a
    with unsealE d k w E eY vr (entry-≡ d k w lq (from (𝒱-XY d k x w) a))
           s′ xr eq′ νY vY
toKeptLink d k w x {α} E eqT lq eY s kept refl νX vX {nonstar-X} s′ xr eq′
    νY vY vl vr a
    | W , vW , st , r =
  ℰ-steps? d k ★⊑★ w stay (step st)
    (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = X∼★ᵍ (trans νX refl) ⦄
      ⦃ Gns = nonstar-X ⦄ 》) vW
    (tagStar d k w (entry-≡ d k w (sym eqT) r))
toKeptLink d k w x E eqT lq eY s sealed⁺ refl νX () s′ xr eq′ νY vY vl vr a
toKeptLink d k w x E eqT lq eY s sealed⁻ () νX vX s′ xr eq′ νY vY vl vr a

------------------------------------------------------------------------
-- `？α` against `β ♯`
------------------------------------------------------------------------

private
  -- the left's untag at α, or blame at another ground; the right's
  -- sealed value is read by f
  untagLink : ∀ d j w {Δ Δ′} {Φt : Corr Δ Δ′}
      {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀) {α}
    → ∀ {μ : Env∼ (ΔL w)} {g : μ ⊢★∼ ＇ α} {Vl Vr Vr′}
    → Value Vr′
    → (∀ {U} → ℰnt d (suc j) w (tag w α) U Vr
         → ℰnt d (suc j) w (leaf δt X₀) U Vr′)
    → StarView d (suc j) w Vl Vr
    → ℰ d (suc j) (X⊑Y x) w δt
        (Vl ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩) Vr′
  untagLink d j w x {α} vr′ f
      (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a)
      with γ ≟ α
  untagLink d j w x {α} vr′ f
      (tagged {Hᵍ = ＇ γ} {H∼★ = g′} {Hns = nonstar-X} wv a) | no ne =
    ℰ-blameStep d (suc j) (X⊑Y x) w
      (untagBad wv (λ { refl → ne refl }))
  untagLink d j w x {α} {g = g} vr′ f
      (tagged {Hᵍ = ＇ .α} {H∼★ = g′} {Hns = nonstar-X} wv a)
      | yes refl =
    ℰ-steps? d (suc j) (X⊑Y x) w
      (step (tag-untag ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g′ ⦄ ⦃ ★∼G = g ⦄
        ⦃ Gns = nonstar-X ⦄ wv))
      stay wv vr′ (to (𝒱-XY d (suc j) x w) (f a))
  untagLink d j w x vr′ f (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
  untagLink d j w x vr′ f (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))
  untagLink d j w x vr′ f (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y x) w (untagBad wv (λ ()))

-- `fromP` at the new name: the left's untag against the right's seal
fromKeptLink : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀)
    {α β} E
  → tag w α ≡ E → leaf δt X₀ ≡ linkE β E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (xs : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X → ∀ {Bns}
  → ∀ {μ′ ν′ : Env∼ (storeR w)} (s′ : SealEnv μ′ ν′) {u′ v′}
    (xr : Sealed u′ v′) (eq′ : u′ ≡ ★∼X) (νY : ν′ ‼ Y ≡ v′) → v′ ≡ X♯
  → ∀ {Bns′}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
      (λ V → V ⟨ projVar {X = α} s xs eq νX (id (＇ α)) Bns ⟩)
      (λ V → V ⟨ projVar {X = Y} s′ xr eq′ νY (id (＇ Y)) Bns′ ⟩)
fromKeptLink d zero w x E eqT lt eY s xs eq νX vX s′ xr eq′ νY vY vl vr a =
  ℰ-zero d (X⊑Y x) w
fromKeptLink d (suc j) w x E eqT lt eY s kept refl νX vX {nonstar-X} s′ xr
    eq′ νY vY vl vr a =
  untagLink d j w x (seal-value s′ xr eq′ νY vY vr)
    (λ r → entry-≡ d (suc j) w (sym lt)
      (sealE d (suc j) w E eY s′ xr eq′ νY vY
        (entry-≡ d (suc j) w eqT r)))
    (starView d (suc j) w vl (star★ d j w a))
fromKeptLink d (suc j) w x E eqT lt eY s sealed⁻ refl νX () s′ xr eq′ νY vY
  vl vr a
fromKeptLink d (suc j) w x E eqT lt eY s sealed⁺ () νX vX s′ xr eq′ νY vY
  vl vr a
