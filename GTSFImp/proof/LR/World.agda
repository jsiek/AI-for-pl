module proof.LR.World where

-- File Charter:
--   * Kripke worlds for the logical relation (notes/logrel-dgg.md,
--     Section 6.11): the sizes of the two stores, and for each left
--     store variable (name) its tag (`proof.LR.Desc`): its partner and the
--     sealed descriptor of the values it seals.  A descriptor's variables
--     are names, read by these tags, so the tags are the world's
--     correspondence between the two stores.  Tags are syntax, so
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
--   * The lemmas about these definitions are in `proof.LR.WorldProps`.
--   * Relations relative to a store: a relation at each stage, applied
--     at any world together with embeddings of the store into the
--     world's left store and right scope (`RelΩ`).  This is how a leaf
--     relation built in one world is read in a later one.

open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ-syntax; _×_; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; skip; toRenameᵗ; id↪ᵗ)
open import CastTerms using (Term)
open import Reduction using (StoreChange; StoreChanges; keep; bind; []; _∷_)
open import proof.DGG.CenterRename using (_∘↪_)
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
  pres : ∀ {Θ Δ} → Prefix Θ Δ → Prefix Θ (suc Δ)

-- the store's embedding in the scope
ιᴾ : ∀ {Θ Δ} → Prefix Θ Δ → Θ ↪ᵗ Δ
ιᴾ pid = id↪ᵗ
ιᴾ (pres p) = skip (ιᴾ p)

-- the store after allocating the oldest reserved variable
consumeᴾ : ∀ {Θ Δ} → Prefix Θ Δ → Prefix (suc Θ) (suc Δ)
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

-- the values a left name seals
sdescOf : (w : World) → TyVar (ΔL w) → SDesc (ΔL w) (ΔR w)
sdescOf w X = proj₂ (tag w X)

-- a sealed descriptor is well formed in a world, whose names its
-- variables are
WFS : (w : World) → SDesc (ΔL w) (ΔR w) → Set
WFS w c = WFDesc (sdescOf w) (core c)

-- the descriptors a left-only clause quantifies over: well formed, with
-- right type `★` (notes/logrel-dgg.md, Gaps D1 and D2)
OnlyS : (w : World) → SDesc (ΔL w) (ΔR w) → Set
OnlyS w c = WFS w c × RightStar (sealsR c) (core c)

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
-- Relations relative to a store
------------------------------------------------------------------------

-- a relation at a world: left terms are in the left store, right terms
-- in the right store
Rel : World → Set₁
Rel w = Term (ΔL w) → Term (storeR w) → Set

-- a relation at each stage, read at any world through embeddings of the
-- left store ΔL and the right scope ΔR into the world's
RelΩ : TyCtx → TyCtx → Set₁
RelΩ ΔL₀ ΔR₀ = (k : ℕ) (w : World) → ΔL₀ ↪ᵗ ΔL w → ΔR₀ ↪ᵗ ΔR w → Rel w

-- moving a relation to a larger store
transportΩ : ∀ {ΔL₀ ΔR₀ ΔL₁ ΔR₁}
  → ΔL₀ ↪ᵗ ΔL₁ → ΔR₀ ↪ᵗ ΔR₁ → RelΩ ΔL₀ ΔR₀ → RelΩ ΔL₁ ΔR₁
transportΩ σL σR R k w τL τR = R k w (τL ∘↪ σL) (τR ∘↪ σR)

-- the trivial relation
⊤Ω : ∀ {ΔL₀ ΔR₀} → RelΩ ΔL₀ ΔR₀
⊤Ω k w τL τR V V′ = ⊤
