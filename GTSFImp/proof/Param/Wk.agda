{-# OPTIONS --prop #-}

module proof.Param.Wk where

-- File Charter:
--   * Store growth for the parametricity relation (`ParamWorld.emb`):
--     `m ≼ m′` has at most one proof (`≼-unique`), so any two ways
--     of reaching a store give the same weakening; weakenings compose
--     (`wkTm-trans`, `wkTy-trans`, `wkFin-trans`); a store change
--     weakens as `emb` does (`stepLe`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import Consistency using (_↪ᵗ_; empty; keep; skip; id↪ᵗ; wk↪ᵗ;
  toRenameᵗ)
open import CastTerms using (Term; renameᵗᵐ)
open import Reduction using (StoreChange; keep; bind)
open import ParamWorld using (_≼_; ≼-refl; ≼-step; emb; wkFin; wkTy; wkTm)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TermRename using (renameᵗᵐ-∘)

private
  variable
    a b c m n : ℕ

------------------------------------------------------------------------
-- ≼ is a proposition
------------------------------------------------------------------------

≼-trans : a ≼ b → b ≼ c → a ≼ c
≼-trans p ≼-refl = p
≼-trans p (≼-step q) = ≼-step (≼-trans p q)

≼-suc-left : suc a ≼ b → a ≼ b
≼-suc-left ≼-refl = ≼-step ≼-refl
≼-suc-left (≼-step p) = ≼-step (≼-suc-left p)

≼-pred : suc a ≼ suc b → a ≼ b
≼-pred ≼-refl = ≼-refl
≼-pred (≼-step p) = ≼-suc-left p

suc≰′ : suc a ≼ a → ⊥
suc≰′ {zero} ()
suc≰′ {suc a} p = suc≰′ (≼-pred p)

≼-unique : (p q : a ≼ b) → p ≡ q
≼-unique ≼-refl ≼-refl = refl
≼-unique ≼-refl (≼-step q) = ⊥-elim (suc≰′ q)
≼-unique (≼-step p) ≼-refl = ⊥-elim (suc≰′ p)
≼-unique (≼-step p) (≼-step q) = cong ≼-step (≼-unique p q)

------------------------------------------------------------------------
-- Weakenings compose
------------------------------------------------------------------------

id∘↪ : (η : a ↪ᵗ b) → id↪ᵗ ∘↪ η ≡ η
id∘↪ empty = refl
id∘↪ (keep η) = cong keep (id∘↪ η)
id∘↪ (skip η) = cong skip (id∘↪ η)

skip-∘ : (π : b ↪ᵗ c) (η : a ↪ᵗ b) → skip π ∘↪ η ≡ skip (π ∘↪ η)
skip-∘ π empty = refl
skip-∘ π (keep η) = refl
skip-∘ π (skip η) = refl

emb-trans : (p : a ≼ b) (q : b ≼ c)
  → emb q ∘↪ emb p ≡ emb (≼-trans p q)
emb-trans p ≼-refl = id∘↪ (emb p)
emb-trans p (≼-step q) =
  trans (skip-∘ (emb q) (emb p)) (cong skip (emb-trans p q))

wkTm-trans : (p : a ≼ b) (q : b ≼ c) (M : Term a)
  → wkTm q (wkTm p M) ≡ wkTm (≼-trans p q) M
wkTm-trans p q M =
  trans (renameᵗᵐ-∘ (emb q) (emb p) M)
    (cong (λ η → renameᵗᵐ η M) (emb-trans p q))

wkFin-trans : (p : a ≼ b) (q : b ≼ c) (X : Fin a)
  → wkFin q (wkFin p X) ≡ wkFin (≼-trans p q) X
wkFin-trans p q X =
  trans (sym (toRenameᵗ-∘ (emb q) (emb p) X))
    (cong (λ η → toRenameᵗ η X) (emb-trans p q))

wkTy-trans : (p : a ≼ b) (q : b ≼ c) (A : Ty a)
  → wkTy q (wkTy p A) ≡ wkTy (≼-trans p q) A
wkTy-trans p q A =
  trans (renameᵗ-comp (toRenameᵗ (emb p)) (toRenameᵗ (emb q)) A)
    (renameᵗ-cong A (wkFin-trans p q))

-- a weakening is determined by its endpoints
wkTm-≡ : (p q : a ≼ b) (M : Term a) → wkTm p M ≡ wkTm q M
wkTm-≡ p q M = cong (λ r → wkTm r M) (≼-unique p q)

wkTy-≡ : (p q : a ≼ b) (A : Ty a) → wkTy p A ≡ wkTy q A
wkTy-≡ p q A = cong (λ r → wkTy r A) (≼-unique p q)

------------------------------------------------------------------------
-- Store changes
------------------------------------------------------------------------

stepLe : StoreChange m n → m ≼ n
stepLe keep = ≼-refl
stepLe (bind A) = ≼-step ≼-refl

0≼ : ∀ m → 0 ≼ m
0≼ zero = ≼-refl
0≼ (suc m) = ≼-step (0≼ m)
