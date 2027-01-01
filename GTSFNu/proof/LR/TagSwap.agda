module proof.LR.TagSwap where

-- File Charter:
--   * Two worlds that agree in every field except the tags, whose tags
--     agree pointwise (`swapW w tg`, with `∀ X → tag w X ≡ tg X`),
--     relate the same expressions (`ℰ-swap`).  Example: case 7's
--     hypothesis world `leftW w₁ t` (w₁ is w′ with the right name β
--     added) and its goal world `pairW w′ np t` have the same stores,
--     scopes and the same tag t at the new left name; an old name X is
--     tagged `renE wk↪ᵗ id↪ᵗ (renE id↪ᵗ (ρᴺ np) (tag w′ X))` in the first
--     and `renE wk↪ᵗ (ρᴺ np) (tag w′ X)` in the second, equal by the
--     composition of renamings and the unit laws of `_∘↪_`.
--   * The expression relation reads the world's tags only in the
--     arrival's tag condition (`Arrive`'s `ok`); the arrival world
--     itself carries the run's chosen tags, so the value relation there
--     is unchanged.

open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans)
open import Types
open import proof.LR.Precision
open import proof.LR.Relation
open import proof.LR.RuntimeImprecision
open import proof.LR.World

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
