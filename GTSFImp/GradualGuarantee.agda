module GradualGuarantee where

-- File Charter:
--   * The dynamic gradual guarantee for GTSFImp (notes/logrel-dgg.md).
--   * Closed source programs M ⊑ M′, at types A ⊑ B, related by source
--     precision and compiled by `compileᴱ` (`Elaborate`) from any typing
--     derivations, are related by observational precision,
--     `compileᴱ M⊢ ⊑ᵒᵇˢ compileᴱ M′⊢ ⦂ A ⊑ B` (`ObservationalPrecision`):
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

open import Data.List using ([])
open import Data.Nat using (zero)

open import Types
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import ObservationalPrecision using (_⊑ᵒᵇˢ_⦂_⊑_)
open import Elaborate using (compileᴱ)
import proof.LR.Guarantee as P

dynamic-gradual-guarantee : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero}
    {A B : Ty zero} {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B)
  → compileᴱ M⊢ ⊑ᵒᵇˢ compileᴱ M′⊢ ⦂ A ⊑ B
dynamic-gradual-guarantee = P.dgg
