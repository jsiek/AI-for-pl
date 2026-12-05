module proof.LR.CompatSubst where

-- File Charter:
--   * Term-variable substitution laws for the compatibility lemmas
--     (notes/logrel-dgg.md, Section 7, "Compatibility lemmas"): the
--     fundamental lemma closes an open term by renaming its type
--     variables into the store (`renameᵗᵐ`) and then substituting
--     values for its term variables (`subst`).
--   * Pointwise, without function extensionality: `rename` and `subst`
--     respect pointwise-equal renamings and substitutions.
--   * Fusion: renaming and substitution compose, and type renaming
--     commutes with both (`renᵗ-subst`); hence the β law
--     `subst (exts σ) N [ W ] ≡ subst (W • σ) N` (`subst-β`).
--   * Closing commutes with a further type renaming along a world
--     extension (`close-ren`).

open import Data.Nat using (zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Types
open import Consistency using (_↪ᵗ_; keep; skip; wk↪ᵗ; id↪ᵗ)
open import CastTerms
open import proof.DGG.CenterRename using (_∘↪_)
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.LR.WorldProps using (∘↪-idʳ)
open import proof.LR.World using (∘↪-idˡ; skip-∘)
open import proof.LR.Semantic using (close)

private
  variable
    Δ Δ′ Δ″ : TyCtx

------------------------------------------------------------------------
-- Congruence
------------------------------------------------------------------------

ext-cong : ∀ {r r′ : Rename} → (∀ x → r x ≡ r′ x)
  → ∀ x → ext r x ≡ ext r′ x
ext-cong h zero = refl
ext-cong h (suc x) = cong suc (h x)

rename-cong : ∀ {r r′ : Rename} → (∀ x → r x ≡ r′ x)
  → (M : Term Δ) → rename r M ≡ rename r′ M
rename-cong h (` x) = cong `_ (h x)
rename-cong h (ƛ M) = cong ƛ_ (rename-cong (ext-cong h) M)
rename-cong h (L · M) = cong₂ _·_ (rename-cong h L) (rename-cong h M)
rename-cong h (Λ M) = cong Λ_ (rename-cong h M)
rename-cong h (L ⦂∀ C [ A ]) = cong (λ L′ → L′ ⦂∀ C [ A ]) (rename-cong h L)
rename-cong h ($ κ) = refl
rename-cong h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (rename-cong h L) (rename-cong h M)
rename-cong h (M ⟨ c ⟩) = cong (λ M′ → M′ ⟨ c ⟩) (rename-cong h M)
rename-cong h (M ↑ c) = cong (λ M′ → M′ ↑ c) (rename-cong h M)
rename-cong h (M ↓ c) = cong (λ M′ → M′ ↓ c) (rename-cong h M)
rename-cong h blame = refl

exts-cong : ∀ {σ σ′ : Subst Δ} → (∀ x → σ x ≡ σ′ x)
  → ∀ x → exts σ x ≡ exts σ′ x
exts-cong h zero = refl
exts-cong h (suc x) = cong (rename suc) (h x)

subst-cong : ∀ {σ σ′ : Subst Δ} → (∀ x → σ x ≡ σ′ x)
  → (M : Term Δ) → subst σ M ≡ subst σ′ M
subst-cong h (` x) = h x
subst-cong h (ƛ M) = cong ƛ_ (subst-cong (exts-cong h) M)
subst-cong h (L · M) = cong₂ _·_ (subst-cong h L) (subst-cong h M)
subst-cong h (Λ M) = cong Λ_ (subst-cong (λ x → cong ⇑ᵗᵐ (h x)) M)
subst-cong h (L ⦂∀ C [ A ]) = cong (λ L′ → L′ ⦂∀ C [ A ]) (subst-cong h L)
subst-cong h ($ κ) = refl
subst-cong h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (subst-cong h L) (subst-cong h M)
subst-cong h (M ⟨ c ⟩) = cong (λ M′ → M′ ⟨ c ⟩) (subst-cong h M)
subst-cong h (M ↑ c) = cong (λ M′ → M′ ↑ c) (subst-cong h M)
subst-cong h (M ↓ c) = cong (λ M′ → M′ ↓ c) (subst-cong h M)
subst-cong h blame = refl

------------------------------------------------------------------------
-- Type renaming commutes with term renaming and substitution
------------------------------------------------------------------------

renᵗ-rename : (ρ : Δ ↪ᵗ Δ′) (r : Rename) (M : Term Δ)
  → renameᵗᵐ ρ (rename r M) ≡ rename r (renameᵗᵐ ρ M)
renᵗ-rename ρ r (` x) = refl
renᵗ-rename ρ r (ƛ M) = cong ƛ_ (renᵗ-rename ρ (ext r) M)
renᵗ-rename ρ r (L · M) = cong₂ _·_ (renᵗ-rename ρ r L) (renᵗ-rename ρ r M)
renᵗ-rename ρ r (Λ M) = cong Λ_ (renᵗ-rename (keep ρ) r M)
renᵗ-rename ρ r (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ _ [ _ ]) (renᵗ-rename ρ r L)
renᵗ-rename ρ r ($ κ) = refl
renᵗ-rename ρ r (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (renᵗ-rename ρ r L) (renᵗ-rename ρ r M)
renᵗ-rename ρ r (M ⟨ c ⟩) = cong (λ M′ → M′ ⟨ _ ⟩) (renᵗ-rename ρ r M)
renᵗ-rename ρ r (M ↑ c) = cong (λ M′ → M′ ↑ _) (renᵗ-rename ρ r M)
renᵗ-rename ρ r (M ↓ c) = cong (λ M′ → M′ ↓ _) (renᵗ-rename ρ r M)
renᵗ-rename ρ r blame = refl

-- the shift past a new type variable commutes with a renaming under it
keep-wk : (ρ : Δ ↪ᵗ Δ′) → keep ρ ∘↪ wk↪ᵗ ≡ wk↪ᵗ ∘↪ ρ
keep-wk ρ =
  trans (cong skip (∘↪-idʳ ρ))
    (sym (trans (skip-∘ id↪ᵗ ρ) (cong skip (∘↪-idˡ ρ))))

renᵗ-⇑ : (ρ : Δ ↪ᵗ Δ′) (M : Term Δ)
  → renameᵗᵐ (keep ρ) (⇑ᵗᵐ M) ≡ ⇑ᵗᵐ (renameᵗᵐ ρ M)
renᵗ-⇑ ρ M =
  trans (renameᵗᵐ-∘ (keep ρ) wk↪ᵗ M)
    (trans (cong (λ η → renameᵗᵐ η M) (keep-wk ρ))
      (sym (renameᵗᵐ-∘ wk↪ᵗ ρ M)))

renᵗ-subst : (ρ : Δ ↪ᵗ Δ′) {σ : Subst Δ} {σ′ : Subst Δ′}
  → (∀ x → σ′ x ≡ renameᵗᵐ ρ (σ x)) → (M : Term Δ)
  → renameᵗᵐ ρ (subst σ M) ≡ subst σ′ (renameᵗᵐ ρ M)
renᵗ-subst ρ h (` x) = sym (h x)
renᵗ-subst ρ {σ} {σ′} h (ƛ M) = cong ƛ_ (renᵗ-subst ρ h′ M)
  where
  h′ : ∀ x → exts σ′ x ≡ renameᵗᵐ ρ (exts σ x)
  h′ zero = refl
  h′ (suc x) =
    trans (cong (rename suc) (h x)) (sym (renᵗ-rename ρ suc (σ x)))
renᵗ-subst ρ h (L · M) = cong₂ _·_ (renᵗ-subst ρ h L) (renᵗ-subst ρ h M)
renᵗ-subst ρ {σ} {σ′} h (Λ M) = cong Λ_ (renᵗ-subst (keep ρ) h′ M)
  where
  h′ : ∀ x → liftˢ σ′ x ≡ renameᵗᵐ (keep ρ) (liftˢ σ x)
  h′ x = trans (cong ⇑ᵗᵐ (h x)) (sym (renᵗ-⇑ ρ (σ x)))
renᵗ-subst ρ h (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ _ [ _ ]) (renᵗ-subst ρ h L)
renᵗ-subst ρ h ($ κ) = refl
renᵗ-subst ρ h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (renᵗ-subst ρ h L) (renᵗ-subst ρ h M)
renᵗ-subst ρ h (M ⟨ c ⟩) = cong (λ M′ → M′ ⟨ _ ⟩) (renᵗ-subst ρ h M)
renᵗ-subst ρ h (M ↑ c) = cong (λ M′ → M′ ↑ _) (renᵗ-subst ρ h M)
renᵗ-subst ρ h (M ↓ c) = cong (λ M′ → M′ ↓ _) (renᵗ-subst ρ h M)
renᵗ-subst ρ h blame = refl

------------------------------------------------------------------------
-- Fusion
------------------------------------------------------------------------

rename-rename : (r s t : Rename) → (∀ x → r (s x) ≡ t x)
  → (M : Term Δ) → rename r (rename s M) ≡ rename t M
rename-rename r s t h (` x) = cong `_ (h x)
rename-rename r s t h (ƛ M) =
  cong ƛ_ (rename-rename (ext r) (ext s) (ext t) h′ M)
  where
  h′ : ∀ x → ext r (ext s x) ≡ ext t x
  h′ zero = refl
  h′ (suc x) = cong suc (h x)
rename-rename r s t h (L · M) =
  cong₂ _·_ (rename-rename r s t h L) (rename-rename r s t h M)
rename-rename r s t h (Λ M) = cong Λ_ (rename-rename r s t h M)
rename-rename r s t h (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ C [ A ]) (rename-rename r s t h L)
rename-rename r s t h ($ κ) = refl
rename-rename r s t h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (rename-rename r s t h L)
    (rename-rename r s t h M)
rename-rename r s t h (M ⟨ c ⟩) =
  cong (λ M′ → M′ ⟨ c ⟩) (rename-rename r s t h M)
rename-rename r s t h (M ↑ c) = cong (λ M′ → M′ ↑ c) (rename-rename r s t h M)
rename-rename r s t h (M ↓ c) = cong (λ M′ → M′ ↓ c) (rename-rename r s t h M)
rename-rename r s t h blame = refl

subst-rename : (σ τ : Subst Δ) (r : Rename) → (∀ x → σ (r x) ≡ τ x)
  → (M : Term Δ) → subst σ (rename r M) ≡ subst τ M
subst-rename σ τ r h (` x) = h x
subst-rename σ τ r h (ƛ M) =
  cong ƛ_ (subst-rename (exts σ) (exts τ) (ext r) h′ M)
  where
  h′ : ∀ x → exts σ (ext r x) ≡ exts τ x
  h′ zero = refl
  h′ (suc x) = cong (rename suc) (h x)
subst-rename σ τ r h (L · M) =
  cong₂ _·_ (subst-rename σ τ r h L) (subst-rename σ τ r h M)
subst-rename σ τ r h (Λ M) =
  cong Λ_ (subst-rename (liftˢ σ) (liftˢ τ) r (λ x → cong ⇑ᵗᵐ (h x)) M)
subst-rename σ τ r h (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ C [ A ]) (subst-rename σ τ r h L)
subst-rename σ τ r h ($ κ) = refl
subst-rename σ τ r h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (subst-rename σ τ r h L)
    (subst-rename σ τ r h M)
subst-rename σ τ r h (M ⟨ c ⟩) =
  cong (λ M′ → M′ ⟨ c ⟩) (subst-rename σ τ r h M)
subst-rename σ τ r h (M ↑ c) =
  cong (λ M′ → M′ ↑ c) (subst-rename σ τ r h M)
subst-rename σ τ r h (M ↓ c) =
  cong (λ M′ → M′ ↓ c) (subst-rename σ τ r h M)
subst-rename σ τ r h blame = refl

rename-subst : (r : Rename) (σ τ : Subst Δ) → (∀ x → rename r (σ x) ≡ τ x)
  → (M : Term Δ) → rename r (subst σ M) ≡ subst τ M
rename-subst r σ τ h (` x) = h x
rename-subst r σ τ h (ƛ M) =
  cong ƛ_ (rename-subst (ext r) (exts σ) (exts τ) h′ M)
  where
  h′ : ∀ x → rename (ext r) (exts σ x) ≡ exts τ x
  h′ zero = refl
  h′ (suc x) =
    trans (rename-rename (ext r) suc (λ y → suc (r y)) (λ y → refl) (σ x))
      (trans (sym (rename-rename suc r (λ y → suc (r y)) (λ y → refl) (σ x)))
        (cong (rename suc) (h x)))
rename-subst r σ τ h (L · M) =
  cong₂ _·_ (rename-subst r σ τ h L) (rename-subst r σ τ h M)
rename-subst r σ τ h (Λ M) = cong Λ_ (rename-subst r (liftˢ σ) (liftˢ τ) h′ M)
  where
  h′ : ∀ x → rename r (liftˢ σ x) ≡ liftˢ τ x
  h′ x = trans (sym (renᵗ-rename wk↪ᵗ r (σ x))) (cong ⇑ᵗᵐ (h x))
rename-subst r σ τ h (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ C [ A ]) (rename-subst r σ τ h L)
rename-subst r σ τ h ($ κ) = refl
rename-subst r σ τ h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (rename-subst r σ τ h L)
    (rename-subst r σ τ h M)
rename-subst r σ τ h (M ⟨ c ⟩) =
  cong (λ M′ → M′ ⟨ c ⟩) (rename-subst r σ τ h M)
rename-subst r σ τ h (M ↑ c) =
  cong (λ M′ → M′ ↑ c) (rename-subst r σ τ h M)
rename-subst r σ τ h (M ↓ c) =
  cong (λ M′ → M′ ↓ c) (rename-subst r σ τ h M)
rename-subst r σ τ h blame = refl

subst-subst : (τ σ υ : Subst Δ) → (∀ x → subst τ (σ x) ≡ υ x)
  → (M : Term Δ) → subst τ (subst σ M) ≡ subst υ M
subst-subst τ σ υ h (` x) = h x
subst-subst τ σ υ h (ƛ M) =
  cong ƛ_ (subst-subst (exts τ) (exts σ) (exts υ) h′ M)
  where
  h′ : ∀ x → subst (exts τ) (exts σ x) ≡ exts υ x
  h′ zero = refl
  h′ (suc x) =
    trans (subst-rename (exts τ) (λ y → rename suc (τ y)) suc (λ y → refl)
             (σ x))
      (trans (sym (rename-subst suc τ (λ y → rename suc (τ y)) (λ y → refl)
                    (σ x)))
        (cong (rename suc) (h x)))
subst-subst τ σ υ h (L · M) =
  cong₂ _·_ (subst-subst τ σ υ h L) (subst-subst τ σ υ h M)
subst-subst τ σ υ h (Λ M) =
  cong Λ_ (subst-subst (liftˢ τ) (liftˢ σ) (liftˢ υ) h′ M)
  where
  h′ : ∀ x → subst (liftˢ τ) (liftˢ σ x) ≡ liftˢ υ x
  h′ x = trans (sym (renᵗ-subst wk↪ᵗ (λ y → refl) (σ x))) (cong ⇑ᵗᵐ (h x))
subst-subst τ σ υ h (L ⦂∀ C [ A ]) =
  cong (λ L′ → L′ ⦂∀ C [ A ]) (subst-subst τ σ υ h L)
subst-subst τ σ υ h ($ κ) = refl
subst-subst τ σ υ h (L ⊕[ op ] M) =
  cong₂ (λ L′ M′ → L′ ⊕[ op ] M′) (subst-subst τ σ υ h L)
    (subst-subst τ σ υ h M)
subst-subst τ σ υ h (M ⟨ c ⟩) =
  cong (λ M′ → M′ ⟨ c ⟩) (subst-subst τ σ υ h M)
subst-subst τ σ υ h (M ↑ c) = cong (λ M′ → M′ ↑ c) (subst-subst τ σ υ h M)
subst-subst τ σ υ h (M ↓ c) = cong (λ M′ → M′ ↓ c) (subst-subst τ σ υ h M)
subst-subst τ σ υ h blame = refl

-- substitution at the variables is the identity
subst-id : (σ : Subst Δ) → (∀ x → σ x ≡ ` x) → (M : Term Δ) → subst σ M ≡ M
subst-id σ h M = trans (subst-cong h M) (go M)
  where
  go : ∀ {Θ} (N : Term Θ) → subst `_ N ≡ N
  go (` x) = refl
  go (ƛ N) = cong ƛ_ (trans (subst-cong ex N) (go N))
    where
    ex : ∀ x → exts `_ x ≡ ` x
    ex zero = refl
    ex (suc x) = refl
  go (L · N) = cong₂ _·_ (go L) (go N)
  go (Λ N) = cong Λ_ (go N)
  go (L ⦂∀ C [ A ]) = cong (λ L′ → L′ ⦂∀ C [ A ]) (go L)
  go ($ κ) = refl
  go (L ⊕[ op ] N) = cong₂ (λ L′ N′ → L′ ⊕[ op ] N′) (go L) (go N)
  go (N ⟨ c ⟩) = cong (λ N′ → N′ ⟨ c ⟩) (go N)
  go (N ↑ c) = cong (λ N′ → N′ ↑ c) (go N)
  go (N ↓ c) = cong (λ N′ → N′ ↓ c) (go N)
  go blame = refl

------------------------------------------------------------------------
-- The β law
------------------------------------------------------------------------

infixr 5 _•ᵗ_

-- a substitution with W for the newest term variable
_•ᵗ_ : Term Δ → Subst Δ → Subst Δ
(W •ᵗ σ) zero = W
(W •ᵗ σ) (suc x) = σ x

subst-β : (σ : Subst Δ) (W : Term Δ) (N : Term Δ)
  → subst (exts σ) N [ W ] ≡ subst (W •ᵗ σ) N
subst-β σ W N = subst-subst (singleSub W) (exts σ) (W •ᵗ σ) h N
  where
  h : ∀ x → subst (singleSub W) (exts σ x) ≡ (W •ᵗ σ) x
  h zero = refl
  h (suc x) =
    trans (subst-rename (singleSub W) `_ suc (λ y → refl) (σ x))
      (subst-id `_ (λ y → refl) (σ x))

------------------------------------------------------------------------
-- Closing a term
------------------------------------------------------------------------

-- closing, then renaming along a further embedding
close-ren : (π : Δ′ ↪ᵗ Δ″) (η : Δ ↪ᵗ Δ′) (σ : Subst Δ′) (M : Term Δ)
  → renameᵗᵐ π (close η σ M)
    ≡ close (π ∘↪ η) (λ x → renameᵗᵐ π (σ x)) M
close-ren π η σ M =
  trans (renᵗ-subst π (λ x → refl) (renameᵗᵐ η M))
    (cong (subst (λ x → renameᵗᵐ π (σ x))) (renameᵗᵐ-∘ π η M))

-- the β law for a closed body, renamed along a further embedding
close-β : (π : Δ′ ↪ᵗ Δ″) (η : Δ ↪ᵗ Δ′) (σ : Subst Δ′) (N : Term Δ)
  (W : Term Δ″)
  → renameᵗᵐ π (subst (exts σ) (renameᵗᵐ η N)) [ W ]
    ≡ close (π ∘↪ η) (W •ᵗ (λ x → renameᵗᵐ π (σ x))) N
close-β π η σ N W =
  trans (cong (_[ W ]) (renᵗ-subst π h (renameᵗᵐ η N)))
    (trans (subst-β σ′ W (renameᵗᵐ π (renameᵗᵐ η N)))
      (cong (subst (W •ᵗ σ′)) (renameᵗᵐ-∘ π η N)))
  where
  σ′ : Subst _
  σ′ x = renameᵗᵐ π (σ x)

  h : ∀ x → exts σ′ x ≡ renameᵗᵐ π (exts σ x)
  h zero = refl
  h (suc x) = sym (renᵗ-rename π suc (σ x))

-- the body of a closed `Λ`, renamed along a further embedding
close-Λ : (π : Δ′ ↪ᵗ Δ″) (η : Δ ↪ᵗ Δ′) (σ : Subst Δ′) (V : Term (suc Δ))
  → renameᵗᵐ (keep π) (subst (liftˢ σ) (renameᵗᵐ (keep η) V))
    ≡ close (keep (π ∘↪ η)) (λ x → ⇑ᵗᵐ (renameᵗᵐ π (σ x))) V
close-Λ π η σ V =
  trans (close-ren (keep π) (keep η) (liftˢ σ) V)
    (subst-cong (λ x → renᵗ-⇑ π (σ x)) (renameᵗᵐ (keep (π ∘↪ η)) V))
