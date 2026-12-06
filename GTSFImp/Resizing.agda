{-# OPTIONS --prop #-}

module Resizing where

-- File Charter:
--   * Propositional resizing, the hypothesis of the parametricity
--     theorem (`Parametricity`, notes/parametricity.md, Section 3).  It
--     is a record that the theorem takes as an argument, not a
--     postulate, so the development stays `--safe`.  Only `Prop₁` is
--     resized into `Prop`; `Set₁` is never resized into `Set`.
--   * The `Prop`-valued connectives the relation is built from: truth,
--     falsity, conjunction, disjunction, existentials over `Set`, and
--     equality.

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Data.Empty using (⊥)

------------------------------------------------------------------------
-- Resizing
------------------------------------------------------------------------

record Resizing : Set₂ where
  field
    resize : Prop₁ → Prop
    up : ∀ {P : Prop₁} → P → resize P
    down : ∀ {P : Prop₁} → resize P → P

------------------------------------------------------------------------
-- Connectives in Prop
------------------------------------------------------------------------

record ⊤ₚ : Prop where
  constructor tt

data ⊥ₚ : Prop where

⊥ₚ-elim : ∀ {ℓ} {A : Set ℓ} → ⊥ₚ → A
⊥ₚ-elim ()

-- the empty Set, eliminated into Prop
absurdₚ : ∀ {ℓ} {P : Prop ℓ} → ⊥ → P
absurdₚ ()

infixr 3 _∧_
infixr 4 _,_
infixr 2 _∨_

record _∧_ {ℓ ℓ′} (P : Prop ℓ) (Q : Prop ℓ′) : Prop (ℓ ⊔ ℓ′) where
  constructor _,_
  field
    fst : P
    snd : Q

open _∧_ public

data _∨_ {ℓ ℓ′} (P : Prop ℓ) (Q : Prop ℓ′) : Prop (ℓ ⊔ ℓ′) where
  inl : P → P ∨ Q
  inr : Q → P ∨ Q

-- an existential over a type in Set ℓ
data ∃ₚ {ℓ ℓ′} {A : Set ℓ} (P : A → Prop ℓ′) : Prop (ℓ ⊔ ℓ′) where
  _,_ : (x : A) → P x → ∃ₚ P

∃ₚ-syntax : ∀ {ℓ ℓ′} (A : Set ℓ) → (A → Prop ℓ′) → Prop (ℓ ⊔ ℓ′)
∃ₚ-syntax A P = ∃ₚ {A = A} P

syntax ∃ₚ-syntax A (λ x → P) = ∃ₚ[ x ∈ A ] P

infix 4 _≐_

-- equality in Prop
data _≐_ {ℓ} {A : Set ℓ} (x : A) : A → Prop ℓ where
  refl : x ≐ x

-- a Set squashed into Prop
data ∥_∥ {ℓ} (A : Set ℓ) : Prop ℓ where
  ∣_∣ : A → ∥ A ∥
