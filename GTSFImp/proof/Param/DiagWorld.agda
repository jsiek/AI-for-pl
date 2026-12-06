{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.DiagWorld (res : Resizing) where

-- File Charter:
--   * The diagonal world (notes/merged-relation.md, Sections 9 and 17):
--     `diagW r Θ` pairs every name of a store Θ with itself, name ℓ
--     with the relation r ℓ (any relations, chosen per name).  Every
--     embedding η of a term's type variables is then paired with
--     itself (`diag-paired`).

open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; <-irrefl;
  _≟_; ≤∧≢⇒<)
open import Relation.Nullary using (yes; no)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import ParamWorld using (Pair; ⟪_,_,_⟫; Fresh; fresh-[]; fresh-∷;
  WFPairs; wf-[]; wf-∷; Bounded; bnd-[]; bnd-∷; world; Rel; World; lvl;
  lvl<; _∈ₚ_; here; there)
open import proof.Param.Compat res using (Paired; paired)

diagPairs : ∀ {E : Set₁} → (ℕ → E) → ℕ → List (Pair E)
diagPairs r zero = []
diagPairs r (suc Θ) = ⟪ Θ , Θ , r Θ ⟫ ∷ diagPairs r Θ

diag-fresh : ∀ {E : Set₁} (r : ℕ → E) Θ {ℓ} → Θ ≤ ℓ
  → Fresh ℓ ℓ (diagPairs r Θ)
diag-fresh r zero le = fresh-[]
diag-fresh r (suc Θ) le =
  fresh-∷ ne ne (diag-fresh r Θ (≤-trans (n≤1+n Θ) le))
  where
  ne : _ ≡ Θ → _
  ne refl = <-irrefl refl le

diag-wf : ∀ {E : Set₁} (r : ℕ → E) Θ → WFPairs (diagPairs r Θ)
diag-wf r zero = wf-[]
diag-wf r (suc Θ) = wf-∷ (diag-fresh r Θ ≤-refl) (diag-wf r Θ)

diag-bnd : ∀ {E : Set₁} (r : ℕ → E) Θ {Θ′} → Θ ≤ Θ′
  → Bounded Θ′ Θ′ (diagPairs r Θ)
diag-bnd r zero le = bnd-[]
diag-bnd r (suc Θ) le =
  bnd-∷ le le (diag-bnd r Θ (≤-trans (n≤1+n Θ) le))

diag-in : ∀ {E : Set₁} (r : ℕ → E) Θ {ℓ} → ℓ < Θ
  → ⟪ ℓ , ℓ , r ℓ ⟫ ∈ₚ diagPairs r Θ
diag-in r (suc Θ) {ℓ} (s≤s le) with ℓ ≟ Θ
diag-in r (suc Θ) {ℓ} (s≤s le) | yes refl = here
diag-in r (suc Θ) {ℓ} (s≤s le) | no ne =
  there (diag-in r Θ (≤∧≢⇒< le ne))

-- every name of Θ paired with itself, name ℓ with r ℓ
diagW : ∀ {k} → (ℕ → Rel k) → (Θ : ℕ) → World k Θ Θ
diagW r Θ = world (diagPairs r Θ) (diag-wf r Θ) (diag-bnd r Θ ≤-refl)

diag-paired : ∀ {k Δ Θ} (r : ℕ → Rel k) (η : Δ ↪ᵗ Θ)
  → Paired (diagW r Θ) η η
diag-paired {Θ = Θ} r η =
  paired λ X → r (lvl Θ (toRenameᵗ η X)) , diag-in r Θ (lvl< _)
