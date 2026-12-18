module proof.LR.World where

-- File Charter:
--   * Kripke worlds for the logical relation (notes/logrel-dgg.md,
--     Section 6.11): the sizes of the two stores, and for each left
--     store variable a tag descriptor (`proof.LR.Desc`).  Tags are syntax, so
--     worlds need no staging and live in `Set`.
--   * The right side has a scope and a store (notes/logrel-dgg.md,
--     Section 7, "Design (W)").  Tags, descriptors and leaves live in
--     the scope; right terms and the interpretations' right types live
--     in the store, which is the scope's oldest variables (`Prefix`).
--     The scope's other variables are reserved: the right program
--     allocates them next (`Steps`), so a right run can be replayed
--     from an earlier store.  An ordinary world reserves nothing
--     (`world`).
--   * Extension `w′ ⊒ w` embeds the left store, the right scope and the
--     right store in order, compatibly with the store's place in the
--     scope, and keeps every old tag, renamed.  The right scope only
--     grows at its new end (`Grows`), as every run's does; a replay
--     world needs this (notes/logrel-dgg.md, Gap G1).
--   * A world also records the right store's contents `ΣR` (the types
--     the right program's allocations bound), so that right terms can be
--     typed in it; an extension keeps every entry, renamed
--     (`StoreRen`), and a run's arrival store is the run's store
--     changes applied to it.
--   * New names (notes/step2-design.md, "The relation's `∀` clauses"):
--     a `∀` clause adds a new left name, variable 0 of the left store,
--     and, when the right instantiates too, a new right name, which the
--     right store binds to a type `Ar`, taking the oldest reserved
--     variable or extending the scope (`Step1`).  The left name's leaf
--     is an entry (`NewPair`, `NewOnly`); the worlds with the new names
--     are `pairW` and `onlyW`, which also take the left name's tag (fix
--     A+ of notes/step2-f2-options.md: the clause's producer chooses
--     it).  A new left name linked to an existing right name
--     (`NewLink`, option Q of notes/step2-q-check.md) adds a left name
--     only, as `onlyW` does (`leftW`).
--   * The lemmas about these definitions are in `proof.LR.WorldProps`.

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ) renaming (suc to sucℕ)
open import Data.Product using (Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; skip; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_)
open import CastTerms using (Term)
open import Reduction using (StoreChange; StoreChanges; keep; bind; []; _∷_;
  applyStore)
open import proof.TypeInTermSubst using (StoreRename)
open import proof.LR.Desc
open import proof.LR.Steps using (embedᶜ)

------------------------------------------------------------------------
-- The right store inside the right scope
------------------------------------------------------------------------

-- the right store Θ as the oldest variables of the right scope Δ; each
-- `pres` reserves one more variable, newer than the others
data Prefix : TyCtx → TyCtx → Set where
  pid : ∀ {Θ} → Prefix Θ Θ
  pres : ∀ {Θ Δ} → Prefix Θ Δ → Prefix Θ (sucℕ Δ)

-- the store's embedding in the scope
ιᴾ : ∀ {Θ Δ} → Prefix Θ Δ → Θ ↪ᵗ Δ
ιᴾ pid = id↪ᵗ
ιᴾ (pres p) = skip (ιᴾ p)

-- the store after allocating the oldest reserved variable
consumeᴾ : ∀ {Θ Δ} → Prefix Θ Δ → Prefix (sucℕ Θ) (sucℕ Δ)
consumeᴾ pid = pid
consumeᴾ (pres p) = pres (consumeᴾ p)

-- one change: an allocation takes the oldest reserved variable, or
-- extends the scope when none is reserved; the new prefix and the old
-- scope's embedding in the new one
data Step1 : ∀ {Θ Θ′ Δ Δ′} → Prefix Θ Δ → StoreChange Θ Θ′
    → Prefix Θ′ Δ′ → Δ ↪ᵗ Δ′ → Set where
  fresh : ∀ {Θ Θ′} {χ : StoreChange Θ Θ′} → Step1 pid χ pid (embedᶜ χ)
  stay : ∀ {Θ Δ} {p : Prefix Θ Δ} → Step1 (pres p) keep (pres p) id↪ᵗ
  take : ∀ {Θ Δ} {p : Prefix Θ Δ} {A}
    → Step1 (pres p) (bind A) (consumeᴾ p) id↪ᵗ

-- a run's changes, in order; the embedding is given up to equality, so
-- that runs compose without rewriting
data Steps : ∀ {Θ Θ′ Δ Δ′} → Prefix Θ Δ → StoreChanges Θ Θ′
    → Prefix Θ′ Δ′ → Δ ↪ᵗ Δ′ → Set where
  done : ∀ {Θ Δ} {p : Prefix Θ Δ} {ρ} → ρ ≡ id↪ᵗ → Steps p [] p ρ
  more : ∀ {Θ Θ₁ Θ′ Δ Δ₁ Δ′} {p : Prefix Θ Δ} {χ : StoreChange Θ Θ₁}
      {χs : StoreChanges Θ₁ Θ′} {p₁ : Prefix Θ₁ Δ₁} {p′ : Prefix Θ′ Δ′}
      {ρ₁ ρ₂ ρ}
    → Step1 p χ p₁ ρ₁ → Steps p₁ χs p′ ρ₂ → ρ ≡ ρ₂ ∘↪ ρ₁
    → Steps p (χ ∷ χs) p′ ρ

-- the store embedding commutes with the scope embedding
Coh : ∀ {Θ Θ′ Δ Δ′} → Prefix Θ Δ → Prefix Θ′ Δ′
  → Θ ↪ᵗ Θ′ → Δ ↪ᵗ Δ′ → Set
Coh p p′ ρS ρR =
  ∀ X → toRenameᵗ ρR (toRenameᵗ (ιᴾ p) X)
        ≡ toRenameᵗ (ιᴾ p′) (toRenameᵗ ρS X)

------------------------------------------------------------------------
-- Embeddings that grow at the new end
------------------------------------------------------------------------

-- the scope only grows at its new end: the embedding is a prefix's
Grows : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Set
Grows {Δ} {Δ′} ρ = Σ[ q ∈ Prefix Δ Δ′ ] ρ ≡ ιᴾ q

------------------------------------------------------------------------
-- Store contents along embeddings
------------------------------------------------------------------------

-- every entry of Σ is in Σ′, renamed along ρ
StoreRen : ∀ {Θ Θ′} → Θ ↪ᵗ Θ′ → TyStore Θ → TyStore Θ′ → Set
StoreRen ρ Σ Σ′ = StoreRename (toRenameᵗ ρ) Σ Σ′

------------------------------------------------------------------------
-- Worlds
------------------------------------------------------------------------

-- the right store's contents `ΣR` are those the right program's
-- allocations gave it, so that right terms can be typed in it
record World : Set where
  constructor mkWorld
  field
    ΔL : TyCtx
    ΔR : TyCtx
    tag : TyVar ΔL → Tag ΔL ΔR
    storeR : TyCtx
    pre : Prefix storeR ΔR
    ΣR : TyStore storeR

open World public

-- an ordinary world: the right store is the whole scope
pattern world ΔL ΔR tag Σ = mkWorld ΔL ΔR tag _ pid Σ

-- the right store's embedding in the scope
ιʷ : (w : World) → storeR w ↪ᵗ ΔR w
ιʷ w = ιᴾ (pre w)

infix 4 _⊒_

-- w′ is a possible future of w
record _⊒_ (w′ w : World) : Set where
  constructor ext
  field
    ρL : ΔL w ↪ᵗ ΔL w′
    ρR : ΔR w ↪ᵗ ΔR w′
    ρS : storeR w ↪ᵗ storeR w′
    coh : Coh (pre w) (pre w′) ρS ρR
    grows : Grows ρR
    tags≡ : ∀ X → tag w′ (toRenameᵗ ρL X) ≡ renameTag ρL ρR (tag w X)
    ΣR⊒ : StoreRen ρS (ΣR w) (ΣR w′)

open _⊒_ public

------------------------------------------------------------------------
-- Relations at a world
------------------------------------------------------------------------

-- a relation at a world: left terms are in the left store, right terms
-- in the right store
Rel : World → Set₁
Rel w = Term (ΔL w) → Term (storeR w) → Set

------------------------------------------------------------------------
-- New names
------------------------------------------------------------------------

-- the tags of a world with a new left name, variable 0, tagged t; the
-- right scope is embedded along ρ
newTags : (w : World) {Δ′ : TyCtx} → ΔR w ↪ᵗ Δ′
  → Tag (sucℕ (ΔL w)) Δ′ → TyVar (sucℕ (ΔL w)) → Tag (sucℕ (ΔL w)) Δ′
newTags w ρ t zero = t
newTags w ρ t (suc X) = renameTag wk↪ᵗ ρ (tag w X)

-- a new pair of names: the left name α (variable 0) and the right name
-- β, which the right store binds to Ar; α's leaf is an entry E whose
-- right representation is β's binding (`PairEntry`)
record NewPair (w : World) : Set where
  constructor newPair
  field
    Ar : Ty (storeR w)
    {ΔRᴺ} : TyCtx
    preᴺ : Prefix (sucℕ (storeR w)) ΔRᴺ
    ρᴺ : ΔR w ↪ᵗ ΔRᴺ
    stepᴺ : Step1 (pre w) (bind Ar) preᴺ ρᴺ
    entryᴺ : Entry (sucℕ (ΔL w)) ΔRᴺ
    entry-ok : PairEntry (toRenameᵗ (ιᴾ preᴺ) zero)
      (renameᵗ (toRenameᵗ (ιᴾ preᴺ)) (⇑ᵗ Ar)) entryᴺ

open NewPair public

-- the new right name
βᴺ : ∀ {w} → (np : NewPair w) → TyVar (ΔRᴺ np)
βᴺ np = toRenameᵗ (ιᴾ (preᴺ np)) zero

-- the world with the new pair, α tagged t (the clause's producer
-- chooses t: notes/step2-f2-options.md, A+)
pairW : (w : World) (np : NewPair w) → Tag (sucℕ (ΔL w)) (ΔRᴺ np) → World
pairW w np t =
  mkWorld (sucℕ (ΔL w)) (ΔRᴺ np) (newTags w (ρᴺ np) t)
    (sucℕ (storeR w)) (preᴺ np) (applyStore (bind (Ar np)) (ΣR w))

-- a new left name only, whose leaf is an entry whose right values have
-- type `★` (`OnlyEntry`)
record NewOnly (w : World) : Set where
  constructor newOnly
  field
    entryᴼ : Entry (sucℕ (ΔL w)) (ΔR w)
    only-ok : OnlyEntry entryᴼ

open NewOnly public

-- the world with a new left name only, tagged t
leftW : (w : World) → Tag (sucℕ (ΔL w)) (ΔR w) → World
leftW w t =
  mkWorld (sucℕ (ΔL w)) (ΔR w) (newTags w id↪ᵗ t) (storeR w) (pre w) (ΣR w)

-- the world with the new left-only name, tagged t
onlyW : (w : World) → NewOnly w → Tag (sucℕ (ΔL w)) (ΔR w) → World
onlyW w no t = leftW w t

-- a new left name linked to the existing right name β, which the right
-- type T of the linked variable names (notes/step2-q-check.md, option
-- Q): its entry is sealed outermost by β on the right, with
-- representation `★` (an `rvar` stands for a name a `ν̅` allocated)
record NewLink (w : World) (T : Ty (ΔR w)) : Set where
  constructor newLink
  field
    βᴸ : TyVar (ΔR w)
    isName : T ≡ ＇ βᴸ
    entryᴸ : Entry (sucℕ (ΔL w)) (ΔR w)
    link-ok : PairEntry βᴸ ★ entryᴸ

open NewLink public
