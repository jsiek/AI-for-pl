module proof.LR.Desc where

-- File Charter:
--   * Descriptors: syntactic closures that name relations between left
--     and right runtime values (notes/logrel-dgg.md, Section 6.11).
--     A descriptor is a two-context precision derivation together with
--     an environment for its variables, over the two runtime stores.
--   * An entry describes a variable's values: the left values are
--     sealed by a nonempty list of left store variables (outermost
--     first), the right values are wrapped by a list of right wrappers,
--     seals or injections at store variables (`Wrap`, notes/logrel-dgg.md,
--     "The wrapper rule"), and the contents are related by a descriptor.
--     The type under each wrapper is the next wrapper's or, for the
--     innermost one, the contents' (`repL`, `repR`; after a right tag
--     it is `★`).  The relation does not check a seal against it: the
--     values are typed, and the store says what a store variable's seal
--     hides (`proof.LR.Relation`, `typedAt`).
--       - shared variable:      seals Xl [] [ rseal Xr ] c
--       - left-only variable:   seals Xl [] [] c
--       - after a right `inst` (notes/denotational-dgg.md, 8b):
--                               seals σ [] [ rseal β′ , rseal α′ ] c
--       - after a right `gen` (case 7 of the cast lemma):
--                               seals β [] [ rtag α′ , rseal α′ ] c
--   * A tag describes how a left value tagged with a left store
--     variable relates to a right `★` value: the right tag variable, if
--     the right tags too, and an entry for the payloads.
--   * Descriptors are syntax, so the relations can quantify over them
--     without leaving `Set`.  Quantifying over semantic relations, as
--     PolyGν does on paper, needs an impredicative universe.
--   * Environments are vectors, so equal descriptors are equal as data
--     (no function extensionality).
--   * Renaming along order-preserving embeddings of the stores.
--   * Well-formedness (`WFDesc`): paired variables are right-sealed.
--     `OnlyS` adds that the right values have type `★`: the outermost
--     right wrapper is a tag, or there is none and the core relates
--     into `★` (the descriptors a left-only `∀` clause quantifies over,
--     notes/logrel-dgg.md, Gaps D1 and D2).

open import Data.List using (List; []; _∷_; map)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
import Data.Vec as Vec
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import proof.LR.Precision

------------------------------------------------------------------------
-- Descriptors and entries
------------------------------------------------------------------------

-- a right wrapper: a seal `V ↓ seal Y R`, or an injection `V ⟨ Y ! ⟩`
data Wrap (Δ : TyCtx) : Set where
  rseal rtag : TyVar Δ → Wrap Δ

mutual
  data Desc (ΔL ΔR : TyCtx) : Set where
    desc : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
      → Φ ⊢ A ⊑ A′
      → Vec (Entry ΔL ΔR) Δ
      → Vec (Ty ΔR) Δ′
      → Desc ΔL ΔR

  data Entry (ΔL ΔR : TyCtx) : Set where
    seals : TyVar ΔL → List (TyVar ΔL) → List (Wrap ΔR)
      → Desc ΔL ΔR → Entry ΔL ΔR

-- how a left value tagged with a store variable relates to a right
-- `★` value
Tag : TyCtx → TyCtx → Set
Tag ΔL ΔR = Maybe (TyVar ΔR) × Entry ΔL ΔR

------------------------------------------------------------------------
-- The types a descriptor relates
------------------------------------------------------------------------

-- the left type of a variable: its outermost seal
entryTy : ∀ {ΔL ΔR} → Entry ΔL ΔR → Ty ΔL
entryTy (seals X Xs Ys c) = ＇ X

leftTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔL
leftTy (desc {A = A} p env envR) = substᵗ (λ X → entryTy (lookup env X)) A

rightTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔR
rightTy (desc {A′ = A′} p env envR) = substᵗ (lookup envR) A′

-- the representation type of a seal: the next seal's variable, or the
-- contents' type for the innermost seal
repL : ∀ {ΔL ΔR} → List (TyVar ΔL) → Desc ΔL ΔR → Ty ΔL
repL [] c = leftTy c
repL (X ∷ Xs) c = ＇ X

-- the type of a right value under the wrappers: a seal's variable, `★`
-- for a tag, the contents' type when there are none
repR : ∀ {ΔL ΔR} → List (Wrap ΔR) → Desc ΔL ΔR → Ty ΔR
repR [] c = rightTy c
repR (rseal Y ∷ Ys) c = ＇ Y
repR (rtag Y ∷ Ys) c = ★

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

renameVar : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → TyVar Δ → TyVar Δ′
renameVar σ = toRenameᵗ σ

renameWrap : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Wrap Δ → Wrap Δ′
renameWrap σ (rseal Y) = rseal (renameVar σ Y)
renameWrap σ (rtag Y) = rtag (renameVar σ Y)

mutual
  renameDesc : ∀ {ΔL ΔL′ ΔR ΔR′}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Desc ΔL ΔR → Desc ΔL′ ΔR′
  renameDesc σL σR (desc p env envR) =
    desc p (renameEntries σL σR env)
      (Vec.map (renameᵗ (toRenameᵗ σR)) envR)

  renameEntries : ∀ {ΔL ΔL′ ΔR ΔR′ k}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Vec (Entry ΔL ΔR) k → Vec (Entry ΔL′ ΔR′) k
  renameEntries σL σR []ᵛ = []ᵛ
  renameEntries σL σR (e ∷ᵛ es) =
    renameEntry σL σR e ∷ᵛ renameEntries σL σR es

  renameEntry : ∀ {ΔL ΔL′ ΔR ΔR′}
    → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Entry ΔL ΔR → Entry ΔL′ ΔR′
  renameEntry σL σR (seals X Xs Ys c) =
    seals (renameVar σL X) (map (renameVar σL) Xs) (map (renameWrap σR) Ys)
      (renameDesc σL σR c)

renameTag : ∀ {ΔL ΔL′ ΔR ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Tag ΔL ΔR → Tag ΔL′ ΔR′
renameTag σL σR (just Y , e) = just (renameVar σR Y) , renameEntry σL σR e
renameTag σL σR (nothing , e) = nothing , renameEntry σL σR e

------------------------------------------------------------------------
-- Sealed descriptors
------------------------------------------------------------------------

-- a descriptor under seals: the left values are sealed by Xs and the
-- right values wrapped by Ys (outermost first), around values related
-- by the descriptor
record SDesc (ΔL ΔR : TyCtx) : Set where
  constructor sdesc
  field
    sealsL : List (TyVar ΔL)
    sealsR : List (Wrap ΔR)
    core : Desc ΔL ΔR

open SDesc public

plain : ∀ {ΔL ΔR} → Desc ΔL ΔR → SDesc ΔL ΔR
plain c = sdesc [] [] c

leftTyS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Ty ΔL
leftTyS (sdesc Xs Ys c) = repL Xs c

rightTyS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Ty ΔR
rightTyS (sdesc Xs Ys c) = repR Ys c

renameSDesc : ∀ {ΔL ΔL′ ΔR ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → SDesc ΔL ΔR → SDesc ΔL′ ΔR′
renameSDesc σL σR (sdesc Xs Ys c) =
  sdesc (map (renameVar σL) Xs) (map (renameWrap σR) Ys) (renameDesc σL σR c)

------------------------------------------------------------------------
-- Well-formed descriptors
------------------------------------------------------------------------

-- the entry of a paired variable is sealed on the right too, outermost
-- by the store variable its right type names
data RSealed {ΔL ΔR} : Entry ΔL ΔR → Ty ΔR → Set where
  rsealed : ∀ {X Xs Y Ys c} → RSealed (seals X Xs (rseal Y ∷ Ys) c) (＇ Y)

-- every paired variable is right-sealed, and every right variable
-- that nothing pairs (`gonly`) is read as `★`: the descriptor's right
-- types are store variables or `★`, so a conversion at a fresh store
-- variable passes over them
WFDesc : ∀ {ΔL ΔR} → Desc ΔL ΔR → Set
WFDesc (desc {Φ = Φ} p env envR) =
  (∀ {Z Y′} → Φ ∋ Z ↔ Y′ → RSealed (lookup env Z) (lookup envR Y′))
  × (∀ {Y′} → Φ ∋ Y′ orphan → lookup envR Y′ ≡ ★)

WFS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Set
WFS c = WFDesc (core c)

-- the core's derivation relates into `★`
CoreStar : ∀ {ΔL ΔR} → Desc ΔL ΔR → Set
CoreStar (desc {A′ = A′} p env envR) = A′ ≡ ★

-- the right values have type `★`: the outermost wrapper is a tag, or
-- there is none and the core relates into `★`
RightStar : ∀ {ΔL ΔR} → List (Wrap ΔR) → Desc ΔL ΔR → Set
RightStar [] c = CoreStar c
RightStar (rseal Y ∷ Ys) c = ⊥
RightStar (rtag Y ∷ Ys) c = ⊤

-- the descriptors a left-only clause quantifies over: well formed, with
-- right type `★` (notes/logrel-dgg.md, Gaps D1 and D2)
OnlyS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Set
OnlyS c = WFS c × RightStar (sealsR c) (core c)
