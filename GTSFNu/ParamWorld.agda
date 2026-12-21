{-# OPTIONS --prop #-}

module ParamWorld where

-- File Charter:
--   * Worlds for the parametricity relation (notes/parametricity.md,
--     Section 4).  A world at store sizes m (left) and n (right) is a
--     list of pairs of names, each with a relation.  A pair names its
--     two type variables by *level* (position from the oldest), which
--     allocation never changes, so an allocation on either side leaves
--     a world's pairs as they are (`allocL`, `allocR`).
--   * Worlds are stratified by stage: a pair in a world at stage k
--     carries a relation family over the stages below k (`Rel k`),
--     whose top component reads a world at stage k − 1 and comes with a
--     proof that it is preserved by world extension.  This is plain
--     structural recursion on k; truncation `⌊_⌋` projects every
--     pair's relation, so it needs no function extensionality.
--   * A world's pairs always form a partial bijection (`wf`) and name
--     existing variables (`bnd`), so the next allocated names are in no
--     pair (`fresh-new`); `PairIn` finds a pair; `_⊒_` is world
--     extension: the stores grow and pairs are added.  The evidence
--     `wf`, `bnd` is in `Prop`, so two worlds with the same pairs are
--     definitionally equal (truncation commutes with allocation and
--     pairing by `refl`).
--   * Names are de Bruijn indices of the stores, newest first, as in
--     `TyStore`; an allocation shifts the older names by one.  Store
--     growth `m ≼ m′` acts on names, types and terms by one renaming
--     (`emb`), the one reduction uses (`⇑ᵗᵐ = renameᵗᵐ wk↪ᵗ`).

open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; <-irrefl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym)

open import Types
open import Consistency using (_↪ᵗ_; id↪ᵗ; skip; toRenameᵗ)
open import CastTerms using (Term; renameᵗᵐ)

private
  variable
    m n m′ n′ : TyCtx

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

-- every store grows from the empty one
0≼ : ∀ m → 0 ≼ m
0≼ zero = ≼-refl
0≼ (suc m) = ≼-step (0≼ m)

emb : m ≼ m′ → m ↪ᵗ m′
emb ≼-refl = id↪ᵗ
emb (≼-step p) = skip (emb p)

wkFin : m ≼ m′ → Fin m → Fin m′
wkFin p = toRenameᵗ (emb p)

wkTy : m ≼ m′ → Ty m → Ty m′
wkTy p = renameᵗ (toRenameᵗ (emb p))

wkTm : m ≼ m′ → Term m → Term m′
wkTm p = renameᵗᵐ (emb p)

-- the level of a name: its position from the oldest
lvl : ∀ m → Fin m → ℕ
lvl (suc m) zero = m
lvl (suc m) (suc α) = lvl m α

------------------------------------------------------------------------
-- Worlds over a type of relations
------------------------------------------------------------------------

record Pair (E : Set₁) : Set₁ where
  constructor ⟪_,_,_⟫
  field
    ℓL : ℕ
    ℓR : ℕ
    rel : E

open Pair public

-- the pairs form a partial bijection: no level occurs twice on a side
data Fresh {E : Set₁} (ℓ ℓ′ : ℕ) : List (Pair E) → Prop₁ where
  fresh-[] : Fresh ℓ ℓ′ []
  fresh-∷ : ∀ {p ps} → ℓ ≢ ℓL p → ℓ′ ≢ ℓR p → Fresh ℓ ℓ′ ps
    → Fresh ℓ ℓ′ (p ∷ ps)

data WFPairs {E : Set₁} : List (Pair E) → Prop₁ where
  wf-[] : WFPairs []
  wf-∷ : ∀ {p ps} → Fresh (ℓL p) (ℓR p) ps → WFPairs ps
    → WFPairs (p ∷ ps)

-- the pairs name existing variables: their levels are below the
-- store sizes, so a newly allocated name is in no pair (`fresh-new`)
data Bounded {E : Set₁} (m n : ℕ) : List (Pair E) → Prop₁ where
  bnd-[] : Bounded m n []
  bnd-∷ : ∀ {p ps} → ℓL p < m → ℓR p < n → Bounded m n ps
    → Bounded m n (p ∷ ps)

record WorldOf (E : Set₁) (m n : TyCtx) : Set₁ where
  constructor world
  field
    pairs : List (Pair E)
    wf : WFPairs pairs
    bnd : Bounded m n pairs

open WorldOf public

mapPair : ∀ {E F : Set₁} → (E → F) → Pair E → Pair F
mapPair f ⟪ ℓ , ℓ′ , r ⟫ = ⟪ ℓ , ℓ′ , f r ⟫

fresh-map : ∀ {E F : Set₁} (f : E → F) {ℓ ℓ′ ps}
  → Fresh ℓ ℓ′ ps → Fresh ℓ ℓ′ (map (mapPair f) ps)
fresh-map f fresh-[] = fresh-[]
fresh-map f (fresh-∷ {p = ⟪ a , b , r ⟫} x y z) =
  fresh-∷ x y (fresh-map f z)

wf-map : ∀ {E F : Set₁} (f : E → F) {ps}
  → WFPairs ps → WFPairs (map (mapPair f) ps)
wf-map f wf-[] = wf-[]
wf-map f (wf-∷ {p = ⟪ a , b , r ⟫} x y) = wf-∷ (fresh-map f x) (wf-map f y)

bnd-map : ∀ {E F : Set₁} (f : E → F) {ps}
  → Bounded m n ps → Bounded m n (map (mapPair f) ps)
bnd-map f bnd-[] = bnd-[]
bnd-map f (bnd-∷ {p = ⟪ a , b , r ⟫} x y z) = bnd-∷ x y (bnd-map f z)

bnd-sucL : ∀ {E : Set₁} {ps : List (Pair E)}
  → Bounded m n ps → Bounded (suc m) n ps
bnd-sucL bnd-[] = bnd-[]
bnd-sucL (bnd-∷ x y z) = bnd-∷ (m≤n⇒m≤1+n x) y (bnd-sucL z)

bnd-sucR : ∀ {E : Set₁} {ps : List (Pair E)}
  → Bounded m n ps → Bounded m (suc n) ps
bnd-sucR bnd-[] = bnd-[]
bnd-sucR (bnd-∷ x y z) = bnd-∷ x (m≤n⇒m≤1+n y) (bnd-sucR z)

lvl< : ∀ {m} (γ : Fin m) → lvl m γ < m
lvl< {suc m} zero = ≤-refl
lvl< {suc m} (suc γ) = m≤n⇒m≤1+n (lvl< γ)

mapW : ∀ {E F : Set₁} → (E → F) → WorldOf E m n → WorldOf F m n
mapW f (world ps wf bd) =
  world (map (mapPair f) ps) (wf-map f wf) (bnd-map f bd)

-- the world of a program that has not run
∅ʷ : ∀ {E} → WorldOf E 0 0
∅ʷ = world [] wf-[] bnd-[]

-- allocations leave the pairs as they are
allocL : ∀ {E} → WorldOf E m n → WorldOf E (suc m) n
allocL (world ps wf bd) = world ps wf (bnd-sucL bd)

allocR : ∀ {E} → WorldOf E m n → WorldOf E m (suc n)
allocR (world ps wf bd) = world ps wf (bnd-sucR bd)

-- link two names that no pair mentions
pairW : ∀ {E} (w : WorldOf E m n) (α : Fin m) (α′ : Fin n) → E
  → Fresh (lvl m α) (lvl n α′) (pairs w) → WorldOf E m n
pairW {m = m} {n = n} (world ps wf bd) α α′ r fr =
  world (⟪ lvl m α , lvl n α′ , r ⟫ ∷ ps) (wf-∷ fr wf)
    (bnd-∷ (lvl< α) (lvl< α′) bd)

-- the levels of names allocated next are in no pair
fresh-new : ∀ {E} (w : WorldOf E m n) → Fresh m n (pairs w)
fresh-new {m = m} {n = n} w = go (bnd w)
  where
  go : ∀ {ps} → Bounded m n ps → Fresh m n ps
  go bnd-[] = fresh-[]
  go (bnd-∷ x y z) =
    fresh-∷ (λ eq → <-irrefl (sym eq) x) (λ eq → <-irrefl (sym eq) y)
      (go z)

infix 4 _⊒_

-- w′ is a future of w: both stores grew, and pairs were added
record _⊒_ {E : Set₁} (w′ : WorldOf E m′ n′) (w : WorldOf E m n)
    : Set₁ where
  constructor mkExt
  field
    leL : m ≼ m′
    leR : n ≼ n′
    new : List (Pair E)
    grow : pairs w′ ≡ new ++ pairs w

open _⊒_ public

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
  RelTop k = ∀ {m n} → WorldOf (Rel k) m n → Ty m → Ty n
    → Term m → Term n → Prop

  -- preserved by world extension
  KripkeTop : (k : ℕ) → RelTop k → Prop₁
  KripkeTop k r = ∀ {m n m′ n′} {w : WorldOf (Rel k) m n}
    {w′ : WorldOf (Rel k) m′ n′} (e : w′ ⊒ w) {T T′ V V′}
    → r w T T′ V V′
    → r w′ (wkTy (leL e) T) (wkTy (leR e) T′)
        (wkTm (leL e) V) (wkTm (leR e) V′)

World : ℕ → TyCtx → TyCtx → Set₁
World k = WorldOf (Rel k)

⌊_⌋ : ∀ {k} → World (suc k) m n → World k m n
⌊_⌋ = mapW proj₁

------------------------------------------------------------------------
-- Pairs
------------------------------------------------------------------------

infix 4 _∈ₚ_

data _∈ₚ_ {E : Set₁} (x : Pair E) : List (Pair E) → Set₁ where
  here : ∀ {xs} → x ∈ₚ (x ∷ xs)
  there : ∀ {y xs} → x ∈ₚ xs → x ∈ₚ (y ∷ xs)

-- (α, α′) is paired in w, with relation r
PairIn : ∀ {E} → WorldOf E m n → Fin m → Fin n → E → Set₁
PairIn {m = m} {n = n} w α α′ r = ⟪ lvl m α , lvl n α′ , r ⟫ ∈ₚ pairs w
