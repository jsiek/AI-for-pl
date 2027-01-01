module proof.LR.World where

-- File Charter:
--   * Kripke worlds for the logical relation: the sizes of the two stores,
--     and for each left store variable a tag, the entry that relates the
--     left values tagged with it to right values of type `★`.  Entries
--     are syntax, so worlds need no staging.
--   * The right side has a scope and a store (notes/logrel-dgg.md,
--     Section 7, "Design (W)").  Tags and entries live in the scope;
--     right terms live in the store, which is the scope's oldest
--     variables (`Prefix`).  The scope's other variables are reserved:
--     the right program allocates them next (`Steps`), so a right run can
--     be replayed from an earlier store.
--   * Extension `w′ ⊒ w` embeds the left store, the right scope and the
--     right store in order, compatibly with the store's place in the
--     scope, and keeps every old tag, renamed.  The right scope only
--     grows at its new end (`Grows`), as every run's does.
--   * A world also records the right store's contents `ΣR`, so that right
--     terms can be typed in it; an extension keeps every binding, renamed
--     (`StoreRen`).
--   * New names (notes/overview.md, "New names"): a `∀` clause adds a new
--     left name, variable 0 of the left store, and, when the right
--     instantiates too, a new right name, which the right store binds to
--     a type `Ar` (`Step1`).  The record of a new name (`NewPair`,
--     `NewOnly`, `NewLink`) holds its entry's contents with their typing;
--     the worlds with the new names (`pairW`, `leftW`) also take the left
--     name's tag.
--   * Extension is reflexive and transitive; the worlds with new names
--     extend the world.  The store steps are in `proof.LR.StoreSteps`.

open import Data.Fin using (zero; suc)
open import Data.Nat using () renaming (suc to sucℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_; toRenameᵗ-∘)
open import CastTerms using (Term)
open import Reduction using (StoreChanges; bind; applyStore; applyStores)
open import proof.TypeInTermSubst using (toRename-id-eq; StoreRename-wk-bind)
open import proof.LR.Steps using (embedᶜˢ)
open import proof.LR.StoreSteps using (Prefix; ιᴾ; Step1; Steps; Coh; Grows;
  StoreRen; coh-id; coh-step; coh-∘; coh-steps; Grows-id; Grows-∘; Step1-grows;
  Steps-grows; StoreRen-id; StoreRen-∘; StoreRen-steps)
open import proof.LR.RuntimeImprecision

record World : Set₁ where
  constructor mkWorld
  field
    ΔL : TyCtx
    ΔR : TyCtx
    tag : TyVar ΔL → Entry ΔL ΔR
    storeR : TyCtx
    pre : Prefix storeR ΔR
    ΣR : TyStore storeR

open World public

ιʷ : (w : World) → storeR w ↪ᵗ ΔR w
ιʷ w = ιᴾ (pre w)

infix 4 _⊒_

record _⊒_ (w′ w : World) : Set₁ where
  constructor ext
  field
    ρL : ΔL w ↪ᵗ ΔL w′
    ρR : ΔR w ↪ᵗ ΔR w′
    ρS : storeR w ↪ᵗ storeR w′
    coh : Coh (pre w) (pre w′) ρS ρR
    grows : Grows ρR
    tags≡ : ∀ X → tag w′ (toRenameᵗ ρL X) ≡ renE ρL ρR (tag w X)
    ΣR⊒ : StoreRen ρS (ΣR w) (ΣR w′)

open _⊒_ public

Rel : World → Set₂
Rel w = Term (ΔL w) → Term (storeR w) → Set₁

------------------------------------------------------------------------
-- New names
------------------------------------------------------------------------

newTags : (w : World) {Δ′ : TyCtx} → ΔR w ↪ᵗ Δ′
  → Entry (sucℕ (ΔL w)) Δ′ → TyVar (sucℕ (ΔL w)) → Entry (sucℕ (ΔL w)) Δ′
newTags w ρ t zero = t
newTags w ρ t (suc X) = renE wk↪ᵗ ρ (tag w X)

-- a new pair of names, the right one bound to Ar
record NewPair (w : World) : Set₁ where
  constructor newPair
  field
    Ar : Ty (storeR w)
    {ΔRᴺ} : TyCtx
    preᴺ : Prefix (sucℕ (storeR w)) ΔRᴺ
    ρᴺ : ΔR w ↪ᵗ ΔRᴺ
    stepᴺ : Step1 (pre w) (bind Ar) preᴺ ρᴺ
    Aᴺ : Ty (sucℕ (ΔL w))
    Dᴺ : RImp (sucℕ (ΔL w)) ΔRᴺ
    Dᴺ-ok : Dᴺ ⦂ Aᴺ ⊑ᴿ renameᵗ (toRenameᵗ (ιᴾ preᴺ)) (⇑ᵗ Ar)

  βᴺ : TyVar ΔRᴺ
  βᴺ = toRenameᵗ (ιᴾ preᴺ) zero

  entryᴺ : Entry (sucℕ (ΔL w)) ΔRᴺ
  entryᴺ =
    sealᴸ zero Aᴺ (sealᴿ Dᴺ βᴺ (renameᵗ (toRenameᵗ (ιᴾ preᴺ)) (⇑ᵗ Ar)))

open NewPair public

-- a new left name, its contents against `★`
record NewOnly (w : World) : Set₁ where
  constructor newOnly
  field
    Aᴼ : Ty (sucℕ (ΔL w))
    Dᴼ : RImp (sucℕ (ΔL w)) (ΔR w)
    Dᴼ-ok : Dᴼ ⦂ Aᴼ ⊑ᴿ ★

  entryᴼ : Entry (sucℕ (ΔL w)) (ΔR w)
  entryᴼ = sealᴸ zero Aᴼ Dᴼ

open NewOnly public

-- a new left name linked to the existing right name that T is
record NewLink (w : World) (T : Ty (ΔR w)) : Set₁ where
  constructor newLink
  field
    βᴸ : TyVar (ΔR w)
    isName : T ≡ ＇ βᴸ
    newᴸ : NewOnly w

  entryᴸ : Entry (sucℕ (ΔL w)) (ΔR w)
  entryᴸ = sealᴸ zero (Aᴼ newᴸ) (sealᴿ (Dᴼ newᴸ) βᴸ ★)

open NewLink public

pairW : (w : World) (np : NewPair w) → Entry (sucℕ (ΔL w)) (ΔRᴺ np) → World
pairW w np t =
  mkWorld (sucℕ (ΔL w)) (ΔRᴺ np) (newTags w (ρᴺ np) t)
    (sucℕ (storeR w)) (preᴺ np) (applyStore (bind (Ar np)) (ΣR w))

leftW : (w : World) → Entry (sucℕ (ΔL w)) (ΔR w) → World
leftW w t =
  mkWorld (sucℕ (ΔL w)) (ΔR w) (newTags w id↪ᵗ t) (storeR w) (pre w) (ΣR w)

------------------------------------------------------------------------
-- Extension
------------------------------------------------------------------------

⊒-refl : ∀ (w : World) → w ⊒ w
⊒-refl w =
  ext id↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id
    (λ X → trans (cong (tag w) (toRename-id-eq X)) (sym (renE-id (tag w X))))
    StoreRen-id

⊒-trans : ∀ {w w′ w″ : World} → w″ ⊒ w′ → w′ ⊒ w → w″ ⊒ w
⊒-trans {w} {w′} {w″} e′ e =
  ext (ρL e′ ∘↪ ρL e) (ρR e′ ∘↪ ρR e) (ρS e′ ∘↪ ρS e)
    (coh-∘ {p₁ = pre w} {p₂ = pre w′} {p₃ = pre w″} (coh e) (coh e′))
    (Grows-∘ (grows e′) (grows e)) tags≡′ (StoreRen-∘ (ΣR⊒ e) (ΣR⊒ e′))
  where
  tags≡′ : ∀ X → tag w″ (toRenameᵗ (ρL e′ ∘↪ ρL e) X)
    ≡ renE (ρL e′ ∘↪ ρL e) (ρR e′ ∘↪ ρR e) (tag w X)
  tags≡′ X =
    trans (cong (tag w″) (toRenameᵗ-∘ (ρL e′) (ρL e) X))
      (trans (tags≡ e′ (toRenameᵗ (ρL e) X))
        (trans (cong (renE (ρL e′) (ρR e′)) (tags≡ e X))
          (renE-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) (tag w X))))

stepExt : ∀ {w : World} {ΔL₁ ΘR₁ Δ₁}
    (χsL : StoreChanges (ΔL w) ΔL₁) (χsR : StoreChanges (storeR w) ΘR₁)
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Steps (pre w) χsR p₁ ρ
  → (tags : TyVar ΔL₁ → Entry ΔL₁ Δ₁)
  → (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
         ≡ renE (embedᶜˢ χsL) ρ (tag w X))
  → mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)) ⊒ w
stepExt χsL χsR {ρ = ρ} st tags ok =
  ext (embedᶜˢ χsL) ρ (embedᶜˢ χsR) (coh-steps st) (Steps-grows st) ok
    (StoreRen-steps χsR)

pairW⊒ : ∀ (w : World) (np : NewPair w) t → pairW w np t ⊒ w
pairW⊒ w np t =
  ext wk↪ᵗ (ρᴺ np) wk↪ᵗ (coh-step (stepᴺ np)) (Step1-grows (stepᴺ np))
    (λ X → cong (λ Y → renE wk↪ᵗ (ρᴺ np) (tag w Y)) (toRename-id-eq X))
    StoreRename-wk-bind

leftW⊒ : ∀ (w : World) t → leftW w t ⊒ w
leftW⊒ w t =
  ext wk↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id
    (λ X → cong (λ Y → renE wk↪ᵗ id↪ᵗ (tag w Y)) (toRename-id-eq X))
    StoreRen-id

NewLink-≡ : ∀ {w : World} {T T′ : Ty (ΔR w)}
  → T ≡ T′ → NewLink w T → NewLink w T′
NewLink-≡ eq nl = newLink (βᴸ nl) (trans (sym eq) (isName nl)) (newᴸ nl)

------------------------------------------------------------------------
-- Interpretations along extensions
------------------------------------------------------------------------

infixl 20 _↑ᴵ_

_↑ᴵ_ : ∀ {Δ Δ′} {w w′ : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → w′ ⊒ w → Interp Δ Δ′ (ΔL w′) (ΔR w′)
δ ↑ᴵ e = renI (ρL e) (ρR e) δ

-- to the worlds with new names
infixl 20 _↑ᴾ_ _↑ᴼ_

_↑ᴾ_ : ∀ {Δ Δ′} {w : World} → Interp Δ Δ′ (ΔL w) (ΔR w) → (np : NewPair w)
  → Interp Δ Δ′ (sucℕ (ΔL w)) (ΔRᴺ np)
δ ↑ᴾ np = renI wk↪ᵗ (ρᴺ np) δ

_↑ᴼ_ : ∀ {Δ Δ′} {w : World} → Interp Δ Δ′ (ΔL w) (ΔR w) → NewOnly w
  → Interp Δ Δ′ (sucℕ (ΔL w)) (ΔR w)
δ ↑ᴼ no = renI wk↪ᵗ id↪ᵗ δ

↑ᴵ-refl : ∀ {Δ Δ′} {w : World} (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → δ ↑ᴵ ⊒-refl w ≡ δ
↑ᴵ-refl δ = renI-id δ

↑ᴵ-trans : ∀ {Δ Δ′} {w w′ w″ : World} (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
    (e′ : w″ ⊒ w′) (e : w′ ⊒ w)
  → (δ ↑ᴵ e) ↑ᴵ e′ ≡ δ ↑ᴵ ⊒-trans e′ e
↑ᴵ-trans δ e′ e = renI-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) δ
