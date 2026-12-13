module proof.LR.Desc where

-- File Charter:
--   * Descriptors: syntax that names a relation between left and right
--     runtime values (notes/logrel-dgg.md, Section 6.11).  A descriptor
--     is a two-context precision derivation whose left variables are
--     closed by left store variables (names) and whose right variables
--     by right types.  What a name's values are is not part of the
--     descriptor: the world says it, once for each name
--     (`proof.LR.World`), so a descriptor is flat data.
--   * A sealed descriptor puts right wrappers around a descriptor: the
--     right values are wrapped by seals or injections at store variables
--     (`Wrap`, outermost first; notes/logrel-dgg.md, "The wrapper
--     rule").  Each right seal records its representation type, the next
--     wrapper's type or the contents' type (`repR`; after a tag it is
--     `★`).
--   * A tag is what the world records for a left name α: its partner,
--     the right name that a right value tagged like `W ⟨ α! ⟩` is tagged
--     with, if any, and the sealed descriptor of the values α seals.
--       - shared name:          just β  , sdesc [ rseal β ] c
--       - left-only name:       nothing , sdesc [] c
--       - after a right `inst` (notes/denotational-dgg.md, 8b):
--                               just β′ , sdesc [ rseal β′ , rseal α′ ] c
--       - after a right `gen` (case 7 of the cast lemma):
--                               nothing , sdesc [ rtag α′ , rseal α′ ] c
--     A value sealed twice on the left, `(W ↓ seal α R) ↓ seal β α`, is
--     described by β's descriptor at a variable closed by α.
--   * Descriptors are syntax, so the relations can quantify over them
--     without leaving `Set`.  Quantifying over semantic relations, as
--     PolyGν does on paper, needs an impredicative universe.
--   * Renaming along order-preserving embeddings of the stores.
--   * Well-formedness (`WFDesc`), relative to the names' sealed
--     descriptors: a paired variable's name is right-sealed.  `OnlyS`
--     adds that the right values have type `★`: the outermost right
--     wrapper is a tag, or there is none and the core relates into `★`
--     (the descriptors a left-only `∀` clause quantifies over,
--     notes/logrel-dgg.md, Gaps D1 and D2).

open import Data.List using (List; []; _∷_; map)
open import Data.Vec using (Vec; lookup)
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
-- Descriptors
------------------------------------------------------------------------

-- a right wrapper: a seal `V ↓ seal Y R`, or an injection `V ⟨ Y ! ⟩`
data Wrap (Δ : TyCtx) : Set where
  rseal rtag : TyVar Δ → Wrap Δ

data Desc (ΔL ΔR : TyCtx) : Set where
  desc : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′
    → Vec (TyVar ΔL) Δ
    → Vec (Ty ΔR) Δ′
    → Desc ΔL ΔR

-- a descriptor under right wrappers (outermost first)
record SDesc (ΔL ΔR : TyCtx) : Set where
  constructor sdesc
  field
    sealsR : List (Wrap ΔR)
    core : Desc ΔL ΔR

open SDesc public

-- what the world records for a left name: its partner, and the values
-- it seals
Tag : TyCtx → TyCtx → Set
Tag ΔL ΔR = Maybe (TyVar ΔR) × SDesc ΔL ΔR

------------------------------------------------------------------------
-- The types a descriptor relates
------------------------------------------------------------------------

leftTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔL
leftTy (desc {A = A} p env envR) = substᵗ (λ X → ＇ lookup env X) A

rightTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔR
rightTy (desc {A′ = A′} p env envR) = substᵗ (lookup envR) A′

-- the type of a right value under the wrappers: a seal's variable, `★`
-- for a tag, the contents' type when there are none
repR : ∀ {ΔL ΔR} → List (Wrap ΔR) → Desc ΔL ΔR → Ty ΔR
repR [] c = rightTy c
repR (rseal Y ∷ Ys) c = ＇ Y
repR (rtag Y ∷ Ys) c = ★

leftTyS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Ty ΔL
leftTyS c = leftTy (core c)

rightTyS : ∀ {ΔL ΔR} → SDesc ΔL ΔR → Ty ΔR
rightTyS (sdesc Ys c) = repR Ys c

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

renameVar : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → TyVar Δ → TyVar Δ′
renameVar σ = toRenameᵗ σ

renameWrap : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Wrap Δ → Wrap Δ′
renameWrap σ (rseal Y) = rseal (renameVar σ Y)
renameWrap σ (rtag Y) = rtag (renameVar σ Y)

renameDesc : ∀ {ΔL ΔL′ ΔR ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Desc ΔL ΔR → Desc ΔL′ ΔR′
renameDesc σL σR (desc p env envR) =
  desc p (Vec.map (renameVar σL) env)
    (Vec.map (renameᵗ (toRenameᵗ σR)) envR)

renameSDesc : ∀ {ΔL ΔL′ ΔR ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → SDesc ΔL ΔR → SDesc ΔL′ ΔR′
renameSDesc σL σR (sdesc Ys c) =
  sdesc (map (renameWrap σR) Ys) (renameDesc σL σR c)

renameTag : ∀ {ΔL ΔL′ ΔR ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Tag ΔL ΔR → Tag ΔL′ ΔR′
renameTag σL σR (just Y , c) = just (renameVar σR Y) , renameSDesc σL σR c
renameTag σL σR (nothing , c) = nothing , renameSDesc σL σR c

------------------------------------------------------------------------
-- Well-formed descriptors
------------------------------------------------------------------------

-- the values are sealed on the right, outermost by the store variable
-- that the right type names
data RSealed {ΔL ΔR} : SDesc ΔL ΔR → Ty ΔR → Set where
  rsealed : ∀ {Y Ys c} → RSealed (sdesc (rseal Y ∷ Ys) c) (＇ Y)

-- every paired variable's name is right-sealed, and every right
-- variable that nothing pairs (`gonly`) is read as `★`: the
-- descriptor's right types are store variables or `★`, so a conversion
-- at a fresh store variable passes over them
WFDesc : ∀ {ΔL ΔR} → (TyVar ΔL → SDesc ΔL ΔR) → Desc ΔL ΔR → Set
WFDesc sd (desc {Φ = Φ} p env envR) =
  (∀ {Z Y′} → Φ ∋ Z ↔ Y′ → RSealed (sd (lookup env Z)) (lookup envR Y′))
  × (∀ {Y′} → Φ ∋ Y′ orphan → lookup envR Y′ ≡ ★)

-- the core's derivation relates into `★`
CoreStar : ∀ {ΔL ΔR} → Desc ΔL ΔR → Set
CoreStar (desc {A′ = A′} p env envR) = A′ ≡ ★

-- the right values have type `★`: the outermost wrapper is a tag, or
-- there is none and the core relates into `★`
RightStar : ∀ {ΔL ΔR} → List (Wrap ΔR) → Desc ΔL ΔR → Set
RightStar [] c = CoreStar c
RightStar (rseal Y ∷ Ys) c = ⊥
RightStar (rtag Y ∷ Ys) c = ⊤
