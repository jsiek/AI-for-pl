module GradualGuarantee where

-- File Charter:
--   * The dynamic gradual guarantee for GTSFImp (notes/logrel-dgg.md).
--   * Closed source programs M ⊑ M′, at types A ⊑ B, related by source
--     precision and compiled by `compileᴱ` (`Elaborate`) from any typing
--     derivations:
--       1. if the more precise program returns a value V, so does the
--          less precise one, a value V′; if A is a base type, V is a
--          constant κ and V′ is κ or κ injected into ★
--          (`Reduction.ConstOrInj`);
--       2. if the more precise program diverges, so does the less
--          precise one;
--       3. if the less precise program returns a value V′, then the more
--          precise one blames or returns a value V; if B is a base type,
--          V and V′ are the same constant;
--       4. if the less precise program diverges, then the more precise
--          one diverges or blames.
--   * A thin wrapper around `proof.LR.Guarantee.dgg`, which proves the
--     guarantee with a step-indexed logical relation.
--   * The premise `F3Rows` (`proof.LR.F3Rows`) is option Q's two open
--     link rows of the cast lemma (notes/step2-design.md): a left
--     `inst` from a source whose binder is linked (`∀⊑ᴸ`), and a left
--     `gen` into a target whose binder is linked.  It is a hypothesis,
--     not a postulate; every other case is proved.

open import Data.List using ([])
open import Data.Nat using (zero)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import CastTerms using (Term; Value; $; blame)
open import Reduction using (StoreChanges; _—↠[_]_; Divergesᶜ;
  DivergeOrBlameᶜ; ConstOrInj)
open import Elaborate using (compileᴱ)
open import proof.LR.F3Rows using (F3Rows)
import proof.LR.Guarantee as P

-- the premise F3Rows: option Q's two open link rows of the cast lemma
dynamic-gradual-guarantee : F3Rows
  → ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero}
    {A B : Ty zero} {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B)
  → (∀ {Δᴸ} (V : Term Δᴸ) (χs : StoreChanges zero Δᴸ)
     → compileᴱ M⊢ —↠[ χs ] V → Value V
     → ∃[ Δᴿ ] Σ[ χs′ ∈ StoreChanges zero Δᴿ ] ∃[ V′ ]
         ((compileᴱ M′⊢ —↠[ χs′ ] V′) × Value V′
          × (∀ {ι} → A ≡ ‵ ι → ∃[ κ ] (V ≡ $ κ × ConstOrInj ι κ V′))))
  × (Divergesᶜ (compileᴱ M⊢) → Divergesᶜ (compileᴱ M′⊢))
  × (∀ {Δᴿ} (V′ : Term Δᴿ) (χs′ : StoreChanges zero Δᴿ)
     → compileᴱ M′⊢ —↠[ χs′ ] V′ → Value V′
     → (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ] ∃[ V ]
          ((compileᴱ M⊢ —↠[ χs ] V) × Value V
           × (∀ {ι} → B ≡ ‵ ι → ∃[ κ ] (V ≡ $ κ × V′ ≡ $ κ))))
       ⊎ (∃[ Δᴸ ] Σ[ χs ∈ StoreChanges zero Δᴸ ]
            (compileᴱ M⊢ —↠[ χs ] blame)))
  × (Divergesᶜ (compileᴱ M′⊢) → DivergeOrBlameᶜ (compileᴱ M⊢))
dynamic-gradual-guarantee = P.dgg
