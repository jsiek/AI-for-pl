module ImprecisionConsistency where

-- File Charter:
--   * Consistency and imprecision: two types are consistent when they
--     have a common lower bound in type imprecision, and cross-free
--     consistency evidence (`Consistency.CrossFree`) yields one.
--   * States the theorem explicitly and delegates its proof to
--     `proof.ImprecisionConsistency`.

open import Data.Product using (∃-syntax; _×_)

open import Types
open import Consistency using (_∼_; CrossFree)
open import Imprecision using (_⊑_)
import proof.ImprecisionConsistency as P

consistency-iff-common-lower : ∀ {Δ} {A B : Ty Δ}
  → ((c : A ∼ B) → CrossFree c → ∃[ D ] D ⊑ A × D ⊑ B)
    × ((∃[ D ] D ⊑ A × D ⊑ B) → A ∼ B)
consistency-iff-common-lower = P.consistency-iff-common-lower
