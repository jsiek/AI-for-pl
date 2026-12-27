module experimental.RuntimeImprecision.Extrinsic.CastLemmaR where

-- File Charter:
--   * `proof.LR.CastLemmaR` over runtime imprecision: the cast lemma with
--     the right cast alone, the compiler's `？(id ★ ↦ id ★)` on the operator
--     of an application at `★`.  The left type is below `★ ⇒ ★`, so the
--     source derivation lifts to the ground, and the right untags.

open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst)

open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Value; _⟨_⟩)
open import proof.LR.Precision
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.GroundAgree using (shape-prec)
open import proof.LR.CaseBInst using (sfOf)
open import proof.LR.CaseBInj using (lift⇒)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.CaseBRows using (projRF)

castLemmaR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) (r : Φ ⊢ A ⊑ ★ ⇒ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
    {bns : NonStar {storeR w} (★ ⇒ ★)} {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n p w δ Vl Vr
  → ℰ d n r w δ Vl
      (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ′} ★⇒★)
              ⦃ Bns = bns ⦄ ⌉ ⟩)
castLemmaR d n p r w {δ} {Vl = Vl} {Vr} vl vr a =
  subst (λ q → ℰ d n q w δ Vl _) (⊑-unique (proj₁ L) r)
    (projRF (proj₂ L) d n w vl vr a)
  where
  L = lift⇒ p (sfOf (shape-prec r (λ ())))
