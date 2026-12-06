module proof.Compose.ValInv where

-- File Charter:
--   * Value inversion for the graduality relation
--     (notes/merged-relation.md, Section 12): two values related by
--     `proof/LR/`'s `ℰ` at stage k + 1 are related by `𝒱` at stage
--     k + 1 in the GIVEN world (`valInv`), and at every stage if `ℰ`
--     holds at every stage (`valInv∀`).
--   * Both programs are values, so both runs are empty: the arrival
--     world has the given stores, the right run's steps are `done`, and
--     its tags agree with the given world's up to identity renamings
--     (the extension condition).  The given world is then a future of
--     the arrival world (`back`), and monotonicity (`𝒱-mono`) moves the
--     relation back; the interpretation comes back up to `≈ᴵ`.

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  trans; cong; subst₂)

open import Types
open import Consistency using (id↪ᵗ; toRenameᵗ)
open import CastTerms using (Term; Value; renameᵗᵐ)
open import Reduction using (↠-refl; ↠-step)
open import proof.Reduction.Determinism using (value-run-stops;
  notValue-blame)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision using (Corr; _⊢_⊑_)
open import proof.LR.Desc using (Tag; renameTag)
open import proof.LR.World
open import proof.LR.WorldProps using (renameTag-id)
open import proof.LR.Steps using (none; more)
open import proof.LR.Relation
open import proof.LR.Monotone using (GoodI; GoodLeaf-transport; 𝒱-mono;
  𝒱≤-cast;
  𝒱-down)
open import proof.LR.InterpProps using (_≈ᴵ_; ≈ᴵ-trans; transportI-id;
  transportI-resp; 𝒱-resp)
open import proof.LR.Guarantee using (valBlame; ↠→^)

-- the given world is a future of the world rebuilt from empty runs
back : ∀ (w : World) (tags : TyVar (ΔL w) → Tag (ΔL w) (ΔR w))
  → (∀ X → tags (toRenameᵗ id↪ᵗ X) ≡ renameTag id↪ᵗ id↪ᵗ (tag w X))
  → w ⊒ mkWorld (ΔL w) (ΔR w) tags (storeR w) (pre w) (ΣR w)
back w tags ok = ext id↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id t≡ StoreRen-id
  where
  t≡ : ∀ X → tag w (toRenameᵗ id↪ᵗ X) ≡ renameTag id↪ᵗ id↪ᵗ (tags X)
  t≡ X =
    trans (cong (tag w) (toRename-id-eq X))
      (sym (trans (renameTag-id (tags X))
        (trans (cong tags (sym (toRename-id-eq X)))
          (trans (ok X) (renameTag-id (tag w X))))))

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (g : GoodI δ) where

  -- from the arrival world rebuilt from empty runs, back to w
  arrive : ∀ d n (tags : TyVar (ΔL w) → Tag (ΔL w) (ΔR w))
    (ok : ∀ X → tags (toRenameᵗ id↪ᵗ X)
                ≡ renameTag id↪ᵗ id↪ᵗ (tag w X))
    {Vl Vr}
    → 𝒱 d n p (mkWorld (ΔL w) (ΔR w) tags (storeR w) (pre w) (ΣR w))
        (transportI id↪ᵗ id↪ᵗ δ) Vl Vr
    → 𝒱 d n p w δ Vl Vr
  arrive d n tags ok {Vl} {Vr} r =
    𝒱-resp d n p w h
      (subst₂ (𝒱 d n p w (transportI id↪ᵗ id↪ᵗ (transportI id↪ᵗ id↪ᵗ δ)))
        (renameᵗᵐ-id Vl) (renameᵗᵐ-id Vr)
        (𝒱-mono d n p (back w tags ok)
          (λ X → GoodLeaf-transport id↪ᵗ id↪ᵗ (g X)) r))
    where
    h : transportI id↪ᵗ id↪ᵗ (transportI id↪ᵗ id↪ᵗ δ) ≈ᴵ δ
    h = ≈ᴵ-trans (transportI-resp id↪ᵗ id↪ᵗ (transportI-id δ))
          (transportI-id δ)

  valInv : ∀ d n {Vl Vr} → Value Vl → Value Vr
    → ℰ d (suc n) p w δ Vl Vr → 𝒱 d (suc n) p w δ Vl Vr
  valInv ≺ n vl vr (inj₁ (_ , _ , _ , ss))
      with value-run-stops none vl ss
  ... | ()
  valInv ≺ n vl vr (inj₂ (inj₁ (_ , _ , _ , _ , ss))) =
    ⊥-elim (valBlame none vl ss)
  valInv ≺ n vl vr (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ , _ ,
      more s _ , _))) = ⊥-elim (value-no-step vl s)
  valInv ≺ n vl vr (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ , _ ,
      none , ↠-step s _ , _))) = ⊥-elim (value-no-step vr s)
  valInv ≺ n vl vr (inj₂ (inj₂ (_ , _ , le , _ , _ , _ , _ , _ , _ ,
      refl , none , ↠-refl , _ , _ , _ , _ , _ , done refl , tags , ok ,
      a))) =
    arrive ≺ (suc n) tags ok (𝒱≤-cast ≺ le ≤′-refl p _ a)
  valInv ≻ n vl vr (inj₁ (_ , _ , _ , ss))
      with value-run-stops none vr ss
  ... | ()
  valInv ≻ n vl vr (inj₂ (inj₁ (_ , _ , ↠-refl))) = ⊥-elim (notValue-blame vl)
  valInv ≻ n vl vr (inj₂ (inj₁ (_ , _ , ↠-step s _))) =
    ⊥-elim (value-no-step vl s)
  valInv ≻ n vl vr (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ , _ ,
      ↠-step s _ , _))) = ⊥-elim (value-no-step vl s)
  valInv ≻ n vl vr (inj₂ (inj₂ (_ , _ , _ , _ , _ , _ , _ , _ , _ , _ ,
      ↠-refl , more s _ , _))) = ⊥-elim (value-no-step vr s)
  valInv ≻ n vl vr (inj₂ (inj₂ (_ , _ , le , _ , _ , _ , _ , _ , _ ,
      refl , ↠-refl , none , _ , _ , _ , _ , _ , done refl , tags , ok ,
      a))) =
    arrive ≻ (suc n) tags ok (𝒱≤-cast ≻ le ≤′-refl p _ a)

  -- related as expressions at every stage: related as values at every
  -- stage, in w
  valInv∀ : ∀ d {Vl Vr} → Value Vl → Value Vr
    → (∀ n → ℰ d n p w δ Vl Vr) → ∀ n → 𝒱 d n p w δ Vl Vr
  valInv∀ d vl vr E zero =
    𝒱-down d (n≤1+n zero) p w g (valInv d zero vl vr (E 1))
  valInv∀ d vl vr E (suc n) = valInv d n vl vr (E (suc n))
