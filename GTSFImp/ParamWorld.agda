{-# OPTIONS --prop #-}

module ParamWorld where

-- File Charter:
--   * Worlds for the parametricity relation (notes/parametricity.md,
--     Section 4).  A world is the history of the two runs' allocations
--     (`allocL`, `allocR`) and of the pairs of names linked so far
--     (`pair`), each pair carrying a relation.
--   * Worlds are stratified by stage: a pair in a world at stage k
--     carries a relation family over the stages below k (`Rel k`),
--     whose top component reads a world at stage k − 1 and comes with a
--     proof that it is preserved by world extension.  This is plain
--     structural recursion on k; truncation `⌊_⌋` projects every
--     pair's relation, so it needs no function extensionality.
--   * `PairIn` finds a pair; `WF` says the pairs form a partial
--     bijection; `_⊒_` is world extension.
--   * Names are de Bruijn indices of the stores, newest first, as in
--     `TyStore`; an allocation shifts the older names by one.  Store
--     growth `m ≼ m′` acts on names, types and terms by one renaming
--     (`emb`), the one reduction uses (`⇑ᵗᵐ = renameᵗᵐ wk↪ᵗ`).

open import Agda.Primitive using (lsuc; lzero)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Types
open import Consistency using (_↪ᵗ_; id↪ᵗ; skip; toRenameᵗ)
open import CastTerms using (Term; renameᵗᵐ)

private
  variable
    m n m′ n′ m″ n″ : TyCtx

record ⊤₁ : Set₁ where
  constructor tt₁

-- an element with a property in Prop₁
record _⊣_ (A : Set₁) (P : A → Prop₁) : Set₁ where
  constructor _,ₘ_
  field
    it : A
    ok : P it

open _⊣_ public

------------------------------------------------------------------------
-- Store growth
------------------------------------------------------------------------

-- the store grows from m to m′ by allocations (one ≼-step each)
infix 4 _≼_

data _≼_ : ℕ → ℕ → Set where
  ≼-refl : ∀ {m} → m ≼ m
  ≼-step : ∀ {m n} → m ≼ n → m ≼ suc n

emb : m ≼ m′ → m ↪ᵗ m′
emb ≼-refl = id↪ᵗ
emb (≼-step p) = skip (emb p)

wkFin : m ≼ m′ → Fin m → Fin m′
wkFin p = toRenameᵗ (emb p)

wkTy : m ≼ m′ → Ty m → Ty m′
wkTy p = renameᵗ (toRenameᵗ (emb p))

wkTm : m ≼ m′ → Term m → Term m′
wkTm p = renameᵗᵐ (emb p)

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

infix 4 _⊒_

data _⊒_ {E : Set₁} : Hist E m′ n′ → Hist E m n → Set₁ where
  ⊒-refl : ∀ {w : Hist E m n} → w ⊒ w
  ⊒-allocL : ∀ {w′ : Hist E m′ n′} {w : Hist E m n}
    → w′ ⊒ w → allocL w′ ⊒ w
  ⊒-allocR : ∀ {w′ : Hist E m′ n′} {w : Hist E m n}
    → w′ ⊒ w → allocR w′ ⊒ w
  ⊒-pair : ∀ {w′ : Hist E m′ n′} {w : Hist E m n} {α α′ r}
    → w′ ⊒ w → pair w′ α α′ r ⊒ w

leL : ∀ {E} {w′ : Hist E m′ n′} {w : Hist E m n} → w′ ⊒ w → m ≼ m′
leL ⊒-refl = ≼-refl
leL (⊒-allocL e) = ≼-step (leL e)
leL (⊒-allocR e) = leL e
leL (⊒-pair e) = leL e

leR : ∀ {E} {w′ : Hist E m′ n′} {w : Hist E m n} → w′ ⊒ w → n ≼ n′
leR ⊒-refl = ≼-refl
leR (⊒-allocL e) = leR e
leR (⊒-allocR e) = ≼-step (leR e)
leR (⊒-pair e) = leR e

⊒-trans : ∀ {E} {w″ : Hist E m″ n″} {w′ : Hist E m′ n′} {w : Hist E m n}
  → w″ ⊒ w′ → w′ ⊒ w → w″ ⊒ w
⊒-trans ⊒-refl e = e
⊒-trans (⊒-allocL e′) e = ⊒-allocL (⊒-trans e′ e)
⊒-trans (⊒-allocR e′) e = ⊒-allocR (⊒-trans e′ e)
⊒-trans (⊒-pair e′) e = ⊒-pair (⊒-trans e′ e)

------------------------------------------------------------------------
-- Stratified relations and worlds
------------------------------------------------------------------------

mutual
  -- a relation family below stage k
  Rel : ℕ → Set₁
  Rel zero = ⊤₁
  Rel (suc k) = Rel k × (RelTop k ⊣ KripkeTop k)

  -- a relation read at a world of stage k: the two representation
  -- types, then the two sealed payloads
  RelTop : ℕ → Set₁
  RelTop k = ∀ {m n} → Hist (Rel k) m n → Ty m → Ty n
    → Term m → Term n → Prop

  -- preserved by world extension
  KripkeTop : (k : ℕ) → RelTop k → Prop₁
  KripkeTop k r = ∀ {m n m′ n′} {w : Hist (Rel k) m n}
    {w′ : Hist (Rel k) m′ n′} (e : w′ ⊒ w) {T T′ V V′}
    → r w T T′ V V′
    → r w′ (wkTy (leL e) T) (wkTy (leR e) T′)
        (wkTm (leL e) V) (wkTm (leR e) V′)

World : ℕ → TyCtx → TyCtx → Set₁
World k = Hist (Rel k)

⌊_⌋ : ∀ {k} → World (suc k) m n → World k m n
⌊_⌋ = mapHist proj₁

-- truncation preserves extension
⌊_⌋ᵉ : ∀ {k} {w′ : World (suc k) m′ n′} {w : World (suc k) m n}
  → w′ ⊒ w → ⌊ w′ ⌋ ⊒ ⌊ w ⌋
⌊ ⊒-refl ⌋ᵉ = ⊒-refl
⌊ ⊒-allocL e ⌋ᵉ = ⊒-allocL ⌊ e ⌋ᵉ
⌊ ⊒-allocR e ⌋ᵉ = ⊒-allocR ⌊ e ⌋ᵉ
⌊ ⊒-pair e ⌋ᵉ = ⊒-pair ⌊ e ⌋ᵉ

------------------------------------------------------------------------
-- Pairs
------------------------------------------------------------------------

-- (α, α′) is paired in the history, with relation r
data PairIn {E : Set₁} : Hist E m n → Fin m → Fin n → E → Set₁ where
  here : ∀ {h : Hist E m n} {α α′ r} → PairIn (pair h α α′ r) α α′ r
  there : ∀ {h : Hist E m n} {α α′ β β′ r s}
    → PairIn h α α′ r → PairIn (pair h β β′ s) α α′ r
  thereL : ∀ {h : Hist E m n} {α α′ r}
    → PairIn h α α′ r → PairIn (allocL h) (suc α) α′ r
  thereR : ∀ {h : Hist E m n} {α α′ r}
    → PairIn h α α′ r → PairIn (allocR h) α (suc α′) r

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

-- the pairs form a partial bijection
WF : ∀ {E} → Hist E m n → Set
WF empty = ⊤
WF (allocL h) = WF h
WF (allocR h) = WF h
WF (pair h β β′ r) = WF h × FreeL h β × FreeR h β′
