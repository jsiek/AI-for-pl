module GradualGuarantee where

-- File Charter:
--   * The dynamic gradual guarantee for GTSFImp, proved by a
--     step-indexed logical relation (notes/logrel-dgg.md).
--   * Closed source programs related by source precision, compiled by
--     `compileᴱ` from any typing derivations, satisfy `Guarantee`
--     (`LR.Semantic`):
--       1. if the more precise program returns a value, so does the
--          less precise one, and the two values are related;
--       2. if the more precise program diverges, so does the less
--          precise one;
--       3. if the less precise program returns a value, then the more
--          precise one returns a related value or blames;
--       4. if the less precise program diverges, then the more precise
--          one diverges or blames.
--     Values are related by `𝒱` over the final stores at every stage.
--   * A thin wrapper around `proof.LR.Guarantee.dgg`.

open import Data.List using ([])
open import Data.Nat using (zero)
open import Data.Product using (Σ-syntax)

open import Types
import Imprecision as I
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
open import LR.Precision
open import LR.Elaborate using (compileᴱ)
open import LR.Semantic using (Guarantee)
import proof.LR.Guarantee as P-G

dynamic-gradual-guarantee : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero}
    {A B : Ty zero} {p : μ I.⊢ A ⊑ B}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B)
  → Σ[ q ∈ [] ⊢ A ⊑ B ] Guarantee q (compileᴱ M⊢) (compileᴱ M′⊢)
dynamic-gradual-guarantee = P-G.dgg
