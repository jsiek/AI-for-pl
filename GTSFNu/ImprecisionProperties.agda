module ImprecisionProperties where

-- File Charter:
--   * Properties of GTSFImp type imprecision (`Imprecision`): every
--     closed type is at least as precise as ★, and imprecision
--     derivations are unique.
--   * States the theorems explicitly and delegates their proofs to
--     `proof.Imprecision`.

open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Imprecision
import proof.Imprecision as P

-- every closed type is at least as precise as ★
imprecise-star : ∀ (A : Ty 0) → A ⊑ ★
imprecise-star = P.imprecise-star

-- an imprecision judgment has at most one derivation
⊑-unique : ∀ {Δ} {μ : ImpEnv Δ} {A B : Ty Δ}
  → (p q : μ ⊢ A ⊑ B)
  → p ≡ q
⊑-unique = P.⊑-unique
