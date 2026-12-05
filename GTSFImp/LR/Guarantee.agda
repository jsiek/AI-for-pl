module LR.Guarantee where

-- File Charter:
--   * The public statement of the dynamic gradual guarantee proved by
--     the logical relation (notes/logrel-dgg.md, Sections 1 and 6.8):
--     closed programs related by source precision, compiled by
--     `compileᴱ` from any typing derivations, satisfy `Guarantee`
--     (`LR.Semantic`): the four parts of
--     `proof.DGG.DynamicGradualGuaranteeDef.GradualDGG`, with final
--     values related by `𝒱` at every stage.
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
