module experimental.RuntimeImprecision.Extrinsic.TagSwap where

-- File Charter:
--   * `proof.LR.TagSwap` over runtime imprecision: the definitions there
--     that depend on worlds or interpretations.  The others are imported.

open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans)
open import Types
open import proof.LR.Precision
open import proof.LR.Relation using (≺; ≻)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

-- the world w with other tags
swapW : (w : World) → (TyVar (ΔL w) → Entry (ΔL w) (ΔR w)) → World
swapW w tg = mkWorld (ΔL w) (ΔR w) tg (storeR w) (pre w) (ΣR w)

ℰ-swap : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) (w : World)
    {tg : TyVar (ΔL w) → Entry (ΔL w) (ΔR w)}
  → (∀ X → tag w X ≡ tg X)
  → ∀ {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → ℰ d n p w δ Ml Mr → ℰ d n p (swapW w tg) δ Ml Mr
ℰ-swap ≺ n p w eq (inj₁ r) = inj₁ r
ℰ-swap ≺ n p w eq (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰ-swap ≺ n p w eq (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR ,
    Vr , e , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , e , sl , sr ,
    vl , vr , Δ₁ , p₁ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renE _ ρ) (eq X))) , v))
ℰ-swap ≻ n p w eq (inj₁ r) = inj₁ r
ℰ-swap ≻ n p w eq (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰ-swap ≻ n p w eq (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR ,
    Vr , e , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , e , sl , sr ,
    vl , vr , Δ₁ , p₁ , ρ , st , tags ,
    (λ X → trans (ok X) (cong (renE _ ρ) (eq X))) , v))
