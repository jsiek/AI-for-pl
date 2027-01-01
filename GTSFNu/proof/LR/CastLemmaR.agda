module proof.LR.CastLemmaR where

-- File Charter:
--   * The cast lemma with the right cast alone (the rule `⊑⟨⟩` of
--     `proof.LR.CastPrecision`; notes/logrel-dgg.md, "The right cast alone").
--     The rule allows one cast only, the compiler's
--     `dynamic-function-cast = ？(id ★ ↦ id ★)` on the operator of an
--     application at `★` (`case-·★` of `proof.LR.Elaboration`), so the
--     lemma is stated at that cast, in any right environment μ′.
--   * Example: left `f 3` with `f : ℕ → ℕ`, right `g 3` with `g : ★`.
--     They elaborate to `f · (3⟨c⟩)` and
--     `(g ⟨？(id ★ ↦ id ★)⟩) · (3⟨d⟩)`; the operators are related at
--     `ℕ → ℕ ⊑ ★` before the right cast and at `ℕ → ℕ ⊑ ★ → ★` after.
--   * Proof: the left type is below `★ ⇒ ★`, so the source derivation
--     lifts to the ground (`Lift`, `lift⇒`), and the right untags
--     (`projRF`); the lifted derivation is the target's (`⊑-unique`).
--     The cast is the identity at its ground, so there is no recursion.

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
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.CaseBRows using (projRF)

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
