module ObservationalPrecision where

-- File Charter:
--   * Observational precision, `L ⊑ᵒᵇˢ R ⦂ A ⊑ B`, between closed
--     cast-calculus programs L : A and R : B: what the dynamic gradual
--     guarantee (`GradualGuarantee`) says about two compiled programs.
--     L is the more precise program, R the less precise one.
--   * One field per part:
--       1. if L returns a value V, so does R, a value V′; if A is a base
--          type, V is a constant κ and V′ is κ or κ injected into ★
--          (`Reduction.ConstOrInj`);
--       2. if L diverges, so does R;
--       3. if R returns a value V′, then L blames or returns a value V;
--          if B is a base type, V and V′ are the same constant;
--       4. if R diverges, then L diverges or blames.
--   * The types A and B are used only to read off constants at base
--     types; the relation carries no precision derivation.

open import Data.Nat using (zero)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types using (Ty; ‵_)
open import CastTerms using (Term; Value; $; blame)
open import Reduction using (StoreChanges; _—↠[_]_; Divergesᶜ;
  DivergeOrBlameᶜ; ConstOrInj)

record _⊑ᵒᵇˢ_⦂_⊑_ (L R : Term zero) (A B : Ty zero) : Set where
  field
    -- if L returns a value, R returns one, related at a base type A
    left-value : ∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
      → L —↠[ χs ] V → Value V
      → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
          ((R —↠[ χs′ ] V′) × Value V′
           × (∀ {ι} → A ≡ ‵ ι → ∃[ κ ] (V ≡ $ κ × ConstOrInj ι κ V′)))

    -- if L diverges, so does R
    left-diverges : Divergesᶜ L → Divergesᶜ R

    -- if R returns a value, L blames or returns the same constant at a
    -- base type B
    right-value : ∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
      → R —↠[ χs′ ] V′ → Value V′
      → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
           ((L —↠[ χs ] V) × Value V
            × (∀ {ι} → B ≡ ‵ ι → ∃[ κ ] (V ≡ $ κ × V′ ≡ $ κ))))
        ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] (L —↠[ χs ] blame))

    -- if R diverges, L diverges or blames
    right-diverges : Divergesᶜ R → DivergeOrBlameᶜ L
