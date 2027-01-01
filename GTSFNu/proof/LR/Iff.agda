module proof.LR.Iff where

-- File Charter:
--   * Equivalence of relations in `Set₁`, as a pair of maps.

open import Level using (_⊔_)
import Data.Fin as Fin
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Vec as Vec
open import Types
open import proof.LR.Precision
open import proof.LR.PrecisionSubst

------------------------------------------------------------------------
-- Logical equivalence
------------------------------------------------------------------------

infix 3 _⇔_

record _⇔_ {a b} (P : Set a) (Q : Set b) : Set (a ⊔ b) where
  constructor iff
  field
    to : P → Q
    from : Q → P

open _⇔_ public

⇔-id : ∀ {a} {P : Set a} → P ⇔ P
⇔-id = iff (λ r → r) (λ r → r)

⇔-trans : ∀ {a b c} {P : Set a} {Q : Set b} {R : Set c} → P ⇔ Q → Q ⇔ R → P ⇔ R
⇔-trans f g = iff (λ r → to g (to f r)) (λ r → from f (from g r))

⇔-sym : ∀ {a b} {P : Set a} {Q : Set b} → P ⇔ Q → Q ⇔ P
⇔-sym f = iff (from f) (to f)

×-⇔ : ∀ {a b c d} {P : Set a} {P′ : Set b} {Q : Set c} {Q′ : Set d}
  → P ⇔ P′ → Q ⇔ Q′ → (P × Q) ⇔ (P′ × Q′)
×-⇔ f g = iff (λ r → to f (proj₁ r) , to g (proj₂ r))
  (λ r → from f (proj₁ r) , from g (proj₂ r))
