{-# OPTIONS --prop #-}

module ParamWorld where

-- File Charter:
--   * Worlds for the parametricity relation (notes/parametricity.md,
--     Section 4).  A world is the history of the two runs' allocations
--     (`allocL`, `allocR`) and of the pairs of names linked so far
--     (`pair`), each pair carrying a relation.
--   * Worlds are stratified by stage: a pair in a world at stage k
--     carries a relation family over the stages below k (`Rel k`),
--     whose top component reads a world at stage k − 1.  This is plain
--     structural recursion on k; truncation `⌊_⌋` projects every pair's
--     relation, so it needs no function extensionality.
--   * `pairOf` reads a name pair's relation; `WF` says the pairs form a
--     partial bijection; `_⊒_` is world extension.
--   * Names are de Bruijn indices of the stores, newest first, as in
--     `TyStore`; an allocation shifts the older names by one.

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Types
open import CastTerms using (Term)

private
  variable
    m n m′ n′ m″ n″ : TyCtx

record ⊤₁ : Set₁ where
  constructor tt₁

------------------------------------------------------------------------
-- Histories
------------------------------------------------------------------------

data Hist (E : Set₁) : TyCtx → TyCtx → Set₁ where
  empty : Hist E 0 0
  allocL : Hist E m n → Hist E (suc m) n
  allocR : Hist E m n → Hist E m (suc n)
  pair : Hist E m n → Fin m → Fin n → E → Hist E m n

mapHist : ∀ {E F : Set₁} → (E → F) → Hist E m n → Hist F m n
mapHist f empty = empty
mapHist f (allocL h) = allocL (mapHist f h)
mapHist f (allocR h) = allocR (mapHist f h)
mapHist f (pair h α α′ r) = pair (mapHist f h) α α′ (f r)

------------------------------------------------------------------------
-- Stratified relations and worlds
------------------------------------------------------------------------

mutual
  -- a relation family below stage k
  Rel : ℕ → Set₁
  Rel zero = ⊤₁
  Rel (suc k) = Rel k × RelTop k

  -- a relation read at a world of stage k: the two representation
  -- types, then the two sealed payloads
  RelTop : ℕ → Set₁
  RelTop k = ∀ {m n} → Hist (Rel k) m n → Ty m → Ty n
    → Term m → Term n → Prop

World : ℕ → TyCtx → TyCtx → Set₁
World k = Hist (Rel k)

⌊_⌋ : ∀ {k} → World (suc k) m n → World k m n
⌊_⌋ = mapHist proj₁

------------------------------------------------------------------------
-- Reading a pair
------------------------------------------------------------------------

eqFin : ∀ {m} → Fin m → Fin m → Bool
eqFin zero zero = true
eqFin zero (suc Y) = false
eqFin (suc X) zero = false
eqFin (suc X) (suc Y) = eqFin X Y

-- the relation of the pair (α, α′), if they are paired
pairOf : ∀ {E} → Hist E m n → Fin m → Fin n → Maybe E
pairOf (allocL h) zero α′ = nothing
pairOf (allocL h) (suc α) α′ = pairOf h α α′
pairOf (allocR h) α zero = nothing
pairOf (allocR h) α (suc α′) = pairOf h α α′
pairOf (pair h β β′ r) α α′ =
  if eqFin α β ∧ eqFin α′ β′ then just r else pairOf h α α′

------------------------------------------------------------------------
-- Pairs form a partial bijection
------------------------------------------------------------------------

-- no pair mentions the left name α
FreeL : ∀ {E} → Hist E m n → Fin m → Set
FreeL (allocL h) zero = ⊤
FreeL (allocL h) (suc α) = FreeL h α
FreeL (allocR h) α = FreeL h α
FreeL (pair h β β′ r) α = (α ≢ β) × FreeL h α

-- no pair mentions the right name α′
FreeR : ∀ {E} → Hist E m n → Fin n → Set
FreeR (allocL h) α′ = FreeR h α′
FreeR (allocR h) zero = ⊤
FreeR (allocR h) (suc α′) = FreeR h α′
FreeR (pair h β β′ r) α′ = (α′ ≢ β′) × FreeR h α′

WF : ∀ {E} → Hist E m n → Set
WF empty = ⊤
WF (allocL h) = WF h
WF (allocR h) = WF h
WF (pair h β β′ r) = WF h × FreeL h β × FreeR h β′

------------------------------------------------------------------------
-- Extension
------------------------------------------------------------------------

infix 4 _⊒_

data _⊒_ {E : Set₁} : Hist E m′ n′ → Hist E m n → Set₁ where
  ⊒-refl : ∀ {w : Hist E m n} → w ⊒ w
  ⊒-allocL : ∀ {w′ : Hist E m′ n′} {w : Hist E m n}
    → w′ ⊒ w → allocL w′ ⊒ w
  ⊒-allocR : ∀ {w′ : Hist E m′ n′} {w : Hist E m n}
    → w′ ⊒ w → allocR w′ ⊒ w
  ⊒-pair : ∀ {w′ : Hist E m′ n′} {w : Hist E m n} {α α′ r}
    → w′ ⊒ w → pair w′ α α′ r ⊒ w

leL : ∀ {E} {w′ : Hist E m′ n′} {w : Hist E m n} → w′ ⊒ w → m ≤′ m′
leL ⊒-refl = ≤′-refl
leL (⊒-allocL e) = ≤′-step (leL e)
leL (⊒-allocR e) = leL e
leL (⊒-pair e) = leL e

leR : ∀ {E} {w′ : Hist E m′ n′} {w : Hist E m n} → w′ ⊒ w → n ≤′ n′
leR ⊒-refl = ≤′-refl
leR (⊒-allocL e) = leR e
leR (⊒-allocR e) = ≤′-step (leR e)
leR (⊒-pair e) = leR e

⊒-trans : ∀ {E} {w″ : Hist E m″ n″} {w′ : Hist E m′ n′} {w : Hist E m n}
  → w″ ⊒ w′ → w′ ⊒ w → w″ ⊒ w
⊒-trans ⊒-refl e = e
⊒-trans (⊒-allocL e′) e = ⊒-allocL (⊒-trans e′ e)
⊒-trans (⊒-allocR e′) e = ⊒-allocR (⊒-trans e′ e)
⊒-trans (⊒-pair e′) e = ⊒-pair (⊒-trans e′ e)

-- truncation preserves extension
⌊_⌋ᵉ : ∀ {k} {w′ : World (suc k) m′ n′} {w : World (suc k) m n}
  → w′ ⊒ w → ⌊ w′ ⌋ ⊒ ⌊ w ⌋
⌊ ⊒-refl ⌋ᵉ = ⊒-refl
⌊ ⊒-allocL e ⌋ᵉ = ⊒-allocL ⌊ e ⌋ᵉ
⌊ ⊒-allocR e ⌋ᵉ = ⊒-allocR ⌊ e ⌋ᵉ
⌊ ⊒-pair e ⌋ᵉ = ⊒-pair ⌊ e ⌋ᵉ
