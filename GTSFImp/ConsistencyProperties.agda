module ConsistencyProperties where

-- File Charter:
--   * Properties of GTSFImp type consistency (`Consistency`): every
--     closed type is consistent with ★, and the algorithmic consistency
--     of `Consistency2` (a common lower bound found by `lower?`) agrees
--     with declarative consistency on cross-free evidence.
--   * States the theorems explicitly and delegates their proofs to
--     `proof.Consistency` and `proof.Consistency2`.

open import Data.Product using (_×_)

open import Types
open import Consistency using (_∼_; CrossFree)
open import Consistency2 using (_∼ᵘ_)
import proof.Consistency as P-C
import proof.Consistency2 as P-C2

consistent-star : ∀ (A : Ty 0) → A ∼ ★
consistent-star = P-C.consistent-star

consistency↔consistency2 : ∀ {Δ} {A B : Ty Δ}
  → ((c : A ∼ B) → CrossFree c → A ∼ᵘ B)
    × (A ∼ᵘ B → A ∼ B)
consistency↔consistency2 = P-C2.consistency↔consistency2
