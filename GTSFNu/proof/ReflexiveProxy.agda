module proof.ReflexiveProxy where

-- File Charter:
--   * Reflexive proxies (`Refl⇝`): coercions built from `id` at atoms,
--     `↦` and `∀ᶜ`.  The generated coercions at a variable that does not
--     occur in the type are reflexive (`refl-gen`, `refl-con`), and keep
--     the type (`replace-fresh`).
--   * `IdWrap`: a value under zero or more reflexive proxies.
--   * A reflexive coercion is well typed in every store (`Refl-⊢♯`).
--   * Around a value, a reflexive proxy is a value or steps to the value
--     (`reflStep`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (suc-injective; _≟_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore using (TyStore)
open import Consistency
open import Coercion
open import CastTerms
open import Reduction using (_—→_; β-id)

private
  variable
    m m′ : TyCtx

------------------------------------------------------------------------
-- Reflexive proxies
------------------------------------------------------------------------

-- a coercion built from `id` at atoms, `↦` and `∀ᶜ`
data Refl⇝ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set where
  r-id : ∀ {Δ} {μ : Env∼ Δ} {A} {a : Atom A} → Refl⇝ (id {μ = μ} a)
  r-↦ : ∀ {Δ} {μ : Env∼ Δ} {A A′ B B′}
    {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Refl⇝ c → Refl⇝ d → Refl⇝ (c ↦ d)
  r-∀ : ∀ {Δ} {μ : Env∼ Δ} {A B} {c : extᵐ μ ⊢ A ⇝ B}
    → Refl⇝ c → Refl⇝ (∀ᶜ c)

-- W is V under zero or more reflexive proxies, each of type T ⇝ T
data IdWrap {m} (T : Ty m) (V : Term m) : Term m → Set where
  unwrapped : IdWrap T V V
  wrapped : ∀ {W} {μ : Env∼ m} {S S′} {q : μ ⊢ S ⇝ S′}
    → IdWrap T V W → Refl⇝ q → S ≡ T → S′ ≡ T → IdWrap T V (W ⟨ q ⟩)

Refl-ren : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B} {c : μ ⊢ A ⇝ B}
  (π : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ π X ≡ μ ‼ X)
  → Refl⇝ c → Refl⇝ (rename⇝ {μ′ = μ′} π eq c)
Refl-ren π eq (r-id {a = ＇ X}) = r-id
Refl-ren π eq (r-id {a = ‵ ι}) = r-id
Refl-ren π eq (r-id {a = ★}) = r-id
Refl-ren {μ = μ} {μ′} π eq (r-↦ r s) =
  r-↦ (Refl-ren π (flip-rename-env {μ = μ} {μ′ = μ′} π eq) r)
    (Refl-ren π eq s)
Refl-ren π eq (r-∀ r) = r-∀ (Refl-ren (extᵗ π) (extᵐ-rename π eq) r)

IdWrap-ren : (η : m ↪ᵗ m′) {T : Ty m} {V W : Term m}
  → IdWrap T V W
  → IdWrap (renameᵗ (toRenameᵗ η) T) (renameᵗᵐ η V) (renameᵗᵐ η W)
IdWrap-ren η unwrapped = unwrapped
IdWrap-ren η (wrapped iw r eS eT) =
  wrapped (IdWrap-ren η iw) (Refl-ren _ _ r)
    (cong (renameᵗ (toRenameᵗ η)) eS) (cong (renameᵗ (toRenameᵗ η)) eT)

-- a type with no occurrence of X: the generated coercions at X are
-- reflexive
mutual
  refl-gen : ∀ {Δ Δ′} {μ : Env∼ Δ′} (X : TyVar Δ′) (R : Ty Δ′)
    (π : Δ ⇒ʳ Δ′) (B : Ty Δ) ⦃ md : μ ‼ X ≡ X♯ ⦄
    → (∀ Y → X ≢ π Y)
    → Refl⇝ (〖_,_↑_〗 {μ = μ} X R (renameᵗ π B) ⦃ md ⦄)
  refl-gen X R π (＇ Y) ne with X ≟ π Y
  refl-gen X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
  refl-gen X R π (＇ Y) ne | no _ = r-id
  refl-gen X R π (‵ ι) ne = r-id
  refl-gen X R π ★ ne = r-id
  refl-gen {μ = μ} X R π (A ⇒ B) ⦃ md ⦄ ne =
    r-↦ (refl-con {μ = flipᵐ μ} X R π A ⦃ flip-X♯ μ X md ⦄ ne)
      (refl-gen {μ = μ} X R π B ⦃ md ⦄ ne)
  refl-gen {μ = μ} X R π (`∀ A) ⦃ md ⦄ ne =
    r-∀ (refl-gen {μ = extᵐ μ} (suc X) (⇑ᵗ R) (extᵗ π) A ⦃ md ⦄ (ext≢ ne))

  refl-con : ∀ {Δ Δ′} {μ : Env∼ Δ′} (X : TyVar Δ′) (R : Ty Δ′)
    (π : Δ ⇒ʳ Δ′) (B : Ty Δ) ⦃ md : μ ‼ X ≡ X♯ ⦄
    → (∀ Y → X ≢ π Y)
    → Refl⇝ (makeConceal {μ = μ} X R (renameᵗ π B) ⦃ md ⦄)
  refl-con X R π (＇ Y) ne with X ≟ π Y
  refl-con X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
  refl-con X R π (＇ Y) ne | no _ = r-id
  refl-con X R π (‵ ι) ne = r-id
  refl-con X R π ★ ne = r-id
  refl-con {μ = μ} X R π (A ⇒ B) ⦃ md ⦄ ne =
    r-↦ (refl-gen {μ = flipᵐ μ} X R π A ⦃ flip-X♯ μ X md ⦄ ne)
      (refl-con {μ = μ} X R π B ⦃ md ⦄ ne)
  refl-con {μ = μ} X R π (`∀ A) ⦃ md ⦄ ne =
    r-∀ (refl-con {μ = extᵐ μ} (suc X) (⇑ᵗ R) (extᵗ π) A ⦃ md ⦄ (ext≢ ne))

  ext≢ : ∀ {Δ Δ′} {X : TyVar Δ′} {π : Δ ⇒ʳ Δ′}
    → (∀ Y → X ≢ π Y) → ∀ Y → suc X ≢ extᵗ π Y
  ext≢ ne zero ()
  ext≢ ne (suc Y) eq = ne Y (suc-injective eq)

-- ... and those coercions have the type B on both sides: replacing a
-- variable that the renaming misses changes nothing
replace-fresh : ∀ {Δ Δ′} (X : TyVar Δ′) (R : Ty Δ′) (π : Δ ⇒ʳ Δ′)
  (B : Ty Δ) → (∀ Y → X ≢ π Y) → replaceTy X R (renameᵗ π B) ≡ renameᵗ π B
replace-fresh X R π (＇ Y) ne with X ≟ π Y
replace-fresh X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
replace-fresh X R π (＇ Y) ne | no _ = refl
replace-fresh X R π (‵ ι) ne = refl
replace-fresh X R π ★ ne = refl
replace-fresh X R π (A ⇒ B) ne =
  cong₂ _⇒_ (replace-fresh X R π A ne) (replace-fresh X R π B ne)
replace-fresh X R π (`∀ A) ne =
  cong `∀ (replace-fresh (suc X) (⇑ᵗ R) (extᵗ π) A (ext≢ ne))

-- a reflexive proxy around a value: a value, or one step away
reflStep : ∀ {μ : Env∼ m} {A B} {q : μ ⊢ A ⇝ B} {a : Term m}
  → Refl⇝ q → Value a → Value (a ⟨ q ⟩) ⊎ (a ⟨ q ⟩ —→ a)
reflStep r-id va = inj₂ (β-id va)
reflStep (r-↦ r s) va = inj₁ (va 《 fun 》)
reflStep (r-∀ r) va = inj₁ (va 《 all 》)

-- a reflexive coercion uses no seal, so it is well typed in every store
Refl-⊢♯ : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B} {c : μ ⊢ A ⇝ B}
  → Refl⇝ c → Σ ⊢♯ c
Refl-⊢♯ r-id = ♯-id
Refl-⊢♯ (r-↦ r s) = ♯-↦ (Refl-⊢♯ r) (Refl-⊢♯ s)
Refl-⊢♯ (r-∀ r) = ♯-∀ (Refl-⊢♯ r)
