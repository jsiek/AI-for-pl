module experimental.RuntimeImprecision.Extrinsic.RevealSubst where

-- File Charter:
--   * `proof.LR.RevealSubst` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Nat using (_<_; _≤′_; suc; s≤s; zero; z≤n; ≤′-refl)
open import Data.Product using (map₂)
open import Types
open import Coercion
import CastTerms as CT
open import proof.LR.Precision
open import proof.LR.PrecisionSubst hiding (ρl; ρr)
open import proof.LR.ConvSyntax
open import proof.LR.Relation using (≤′-trans; ≻)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (Gᵇ→Gᵇ≤;
  Gᵇ≤→Gᵇ; 𝒱≤-cast)
open import proof.LR.SubstLemma using (_⇔_; from; iff; to; ⇔-id)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (
  ℰᵍ-map⁺)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ Δ₂ Δ₂′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- The guarded clause, read by `𝒱`
------------------------------------------------------------------------

-- at a positive stage, `Gᵇ` is `𝒱` at a body: not a variable, and with
-- a variable occurring in it
Gᵇ⇔𝒱 : ∀ k {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) {X} → X ∈ᵗ A → NonVar A
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ ≻ (suc k) p w δ Vl Vr ⇔ 𝒱 ≻ (suc k) p w δ Vl Vr
Gᵇ⇔𝒱 k ★⊑★ () nv w
Gᵇ⇔𝒱 k ι⊑★ () nv w
Gᵇ⇔𝒱 k (X⊑★ x) i () w
Gᵇ⇔𝒱 k (⇒⊑★ p q) i nv w = ⇔-id
Gᵇ⇔𝒱 k (∀⊑ a z p) i nv w = ⇔-id
Gᵇ⇔𝒱 k (∀⊑ᴸ y a z p) i nv w = ⊥-elim (∀⊑ᴸ★⊥ z p)
Gᵇ⇔𝒱 k (∀⊑★ p) i nv w = ⇔-id
Gᵇ⇔𝒱 k bot⊑★ i nv w = iff (λ ()) (λ ())

-- the guarded clause is the left-only clause, at positive stages
module _ {Φ : Corr Δ Δ′} {A} (a : NonVar A) (z : zero ∈ᵗ A)
    (p : only Φ ⊢ A ⊑ ★) where

  private
    toV : ∀ {m n} (le : m ≤′ n) → 0 < m → ∀ w
      {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {V V′}
      → Gᵇ≤ ≻ le p w δ V V′ → 𝒱≤ ≻ le p w δ V V′
    toV {suc j} le (s≤s z≤n) w r =
      𝒱≤-cast ≻ ≤′-refl le p w
        (to (Gᵇ⇔𝒱 j p z a w) (Gᵇ≤→Gᵇ ≻ le p w r))

    fromV : ∀ {m n} (le : m ≤′ n) → 0 < m → ∀ w
      {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {V V′}
      → 𝒱≤ ≻ le p w δ V V′ → Gᵇ≤ ≻ le p w δ V V′
    fromV {suc j} le (s≤s z≤n) w r =
      Gᵇ→Gᵇ≤ ≻ le p w
        (from (Gᵇ⇔𝒱 j p z a w) (𝒱≤-cast ≻ le ≤′-refl p w r))

  G→allOnly : ∀ k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → allOnlyG ≻ (suc k) p w δ Vl Vr → allOnly ≻ (suc k) p w δ Vl Vr
  G→allOnly k w {δ} f e le ow =
    map₂ (ℰᵍ-map⁺ ≻ _ _
      (λ le′ pos w″ e′ V V′ r →
        toV (≤′-trans le′ le) pos w″
          {δ = extOnlyI (entryᴼ ow) ((δ ↑ᴵ e) ↑ᴼ ow) ↑ᴵ e′}
          {V = V} {V′} r)
      ) (f e le ow)

  allOnly→G : ∀ k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → allOnly ≻ (suc k) p w δ Vl Vr → allOnlyG ≻ (suc k) p w δ Vl Vr
  allOnly→G k w {δ} f e le ow =
    map₂ (ℰᵍ-map⁺ ≻ _ _
      (λ le′ pos w″ e′ V V′ r →
        fromV (≤′-trans le′ le) pos w″
          {δ = extOnlyI (entryᴼ ow) ((δ ↑ᴵ e) ↑ᴼ ow) ↑ᴵ e′}
          {V = V} {V′} r)
      ) (f e le ow)
