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
--     Each seal records its representation type, the next wrapper's
--     type or, for the innermost one, the contents' type (`repL`,
--     `repR`; after a right tag it is `★`); a reveal only unseals a seal
--     with the representation it expects.
--       - shared variable:      seals Xl [] [ rseal Xr ] c
--       - left-only variable:   seals Xl [] [] c
--       - after a right `inst` (notes/denotational-dgg.md, 8b):
--                               seals σ [] [ rseal β′ , rseal α′ ] c
--       - after a right `gen` (case 7 of the cast lemma):
--                               seals β [] [ rtag α′ , rseal α′ ] c
--   * A tag describes how a left value tagged with a left store
--     variable relates to a right `★` value: the right tag variable, if
--     the right tags too, and an entry for the payloads.
--   * An entry's core is a precision derivation (`desc`: syntax, which
--     the fundamental lemma uses) or any `Set`-valued relation that does
--     not read the world (`atom`, which free theorems use).  So entries
--     and the relation are in `Set₁`, with no impredicative universe
--     (notes/one-relation.md).
--   * Environments are vectors, so equal descriptors are equal as data
--     (no function extensionality).
--   * Renaming along order-preserving embeddings of the stores.
--   * Well-formedness (`WFDesc`): paired variables are right-sealed.
--   * The entries a `∀` clause tags its new left name with
--     (notes/overview.md, "New names"): for a new
--     pair of names, sealed outermost by the left name on the left and
--     by the right name on the right, with the right name's binding as
--     representation (`PairEntry`); for a left name only, sealed
--     outermost by it, with right values of type `★`: the outermost
--     right wrapper is a tag, or there is none and the core relates into
--     `★` (`OnlyEntry`, notes/logrel-dgg.md, Gaps D1 and D2).

open import Data.Fin using () renaming (zero to fzero)
open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
import Data.Vec as Vec
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; _∘↪_)
open import CastTerms using (Term; renameᵗᵐ)
open import proof.LR.Precision

------------------------------------------------------------------------
-- Descriptors and entries
------------------------------------------------------------------------

-- the unit and empty types one level up: the relation is `Set₁`-valued,
-- since it quantifies over entries, which hold `Set`-valued relations
record ⊤₁ : Set₁ where
  constructor tt

data ⊥₁ : Set₁ where

-- a right wrapper: a seal `V ↓ seal Y R`, or an injection `V ⟨ Y ! ⟩`
data Wrap (Δ : TyCtx) : Set where
  rseal rtag : TyVar Δ → Wrap Δ

-- a relation chosen for a new name's payloads: any `Set`-valued relation
-- between left and right terms, at every future of the stores Θ and Θ′
-- it was chosen at (ρl, ρr embed them; ι is the right store in the right
-- scope), kept by extension and closed downward in the stage.  It does
-- not read the world's tags, so a world can store it.
record AtomRel (Θ Θ′ : TyCtx) : Set₁ where
  field
    atomRel : ∀ {ΔL ΘR ΔR} → Θ ↪ᵗ ΔL → Θ′ ↪ᵗ ΔR → ΘR ↪ᵗ ΔR
      → ℕ → Term ΔL → Term ΘR → Set
    atomMono : ∀ {ΔL ΘR ΔR ΔL′ ΘR′ ΔR′}
        {ρl : Θ ↪ᵗ ΔL} {ρr : Θ′ ↪ᵗ ΔR} {ι : ΘR ↪ᵗ ΔR}
        (πL : ΔL ↪ᵗ ΔL′) (πR : ΔR ↪ᵗ ΔR′) (πS : ΘR ↪ᵗ ΘR′)
        {ι′ : ΘR′ ↪ᵗ ΔR′}
      → (∀ X → toRenameᵗ πR (toRenameᵗ ι X)
                ≡ toRenameᵗ ι′ (toRenameᵗ πS X))
      → ∀ {k V V′} → atomRel ρl ρr ι k V V′
      → atomRel (πL ∘↪ ρl) (πR ∘↪ ρr) ι′ k (renameᵗᵐ πL V) (renameᵗᵐ πS V′)
    atomDown : ∀ {ΔL ΘR ΔR} {ρl : Θ ↪ᵗ ΔL} {ρr : Θ′ ↪ᵗ ΔR}
        {ι : ΘR ↪ᵗ ΔR} {k V V′}
      → atomRel ρl ρr ι (suc k) V V′ → atomRel ρl ρr ι k V V′

open AtomRel public

mutual
  data Desc (ΔL ΔR : TyCtx) : Set₁ where
    desc : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
      → Φ ⊢ A ⊑ A′
      → Vec (Entry ΔL ΔR) Δ
      → Vec (Ty ΔR) Δ′
      → Desc ΔL ΔR
    atom : ∀ {Θ Θ′} → Ty Θ → Ty Θ′ → AtomRel Θ Θ′
      → Θ ↪ᵗ ΔL → Θ′ ↪ᵗ ΔR → Desc ΔL ΔR

  data Entry (ΔL ΔR : TyCtx) : Set₁ where
    seals : TyVar ΔL → List (TyVar ΔL) → List (Wrap ΔR)
      → Desc ΔL ΔR → Entry ΔL ΔR

-- how a left value tagged with a store variable relates to a right
-- `★` value
Tag : TyCtx → TyCtx → Set₁
Tag ΔL ΔR = Maybe (TyVar ΔR) × Entry ΔL ΔR

------------------------------------------------------------------------
-- The types a descriptor relates
------------------------------------------------------------------------

-- the left type of a variable: its outermost seal
entryTy : ∀ {ΔL ΔR} → Entry ΔL ΔR → Ty ΔL
entryTy (seals X Xs Ys c) = ＇ X

leftTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔL
leftTy (desc {A = A} p env envR) = substᵗ (λ X → entryTy (lookup env X)) A
leftTy (atom A A′ R ρl ρr) = renameᵗ (toRenameᵗ ρl) A

rightTy : ∀ {ΔL ΔR} → Desc ΔL ΔR → Ty ΔR
rightTy (desc {A′ = A′} p env envR) = substᵗ (lookup envR) A′
rightTy (atom A A′ R ρl ρr) = renameᵗ (toRenameᵗ ρr) A′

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
  renameDesc σL σR (atom A A′ R ρl ρr) =
    atom A A′ R (σL ∘↪ ρl) (σR ∘↪ ρr)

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
-- Well-formed descriptors
------------------------------------------------------------------------

-- the entry of a paired variable is sealed on the right too, outermost
-- by the store variable its right type names
data RSealed {ΔL ΔR} : Entry ΔL ΔR → Ty ΔR → Set₁ where
  rsealed : ∀ {X Xs Y Ys c} → RSealed (seals X Xs (rseal Y ∷ Ys) c) (＇ Y)

-- every paired variable is right-sealed, and every right variable
-- that nothing pairs (`gonly`) is read as `★`: the descriptor's right
-- types are store variables or `★`, so a conversion at a fresh store
-- variable passes over them
WFDesc : ∀ {ΔL ΔR} → Desc ΔL ΔR → Set₁
WFDesc (desc {Φ = Φ} p env envR) =
  (∀ {Z Y′} → Φ ∋ Z ↔ Y′ → RSealed (lookup env Z) (lookup envR Y′))
  × (∀ {Y′} → Φ ∋ Y′ orphan → lookup envR Y′ ≡ ★)
WFDesc (atom A A′ R ρl ρr) = ⊤₁

-- the core's derivation relates into `★`
CoreStar : ∀ {ΔL ΔR} → Desc ΔL ΔR → Set
CoreStar (desc {A′ = A′} p env envR) = A′ ≡ ★
CoreStar (atom A A′ R ρl ρr) = A′ ≡ ★

-- the right values have type `★`: the outermost wrapper is a tag, or
-- there is none and the core relates into `★`
RightStar : ∀ {ΔL ΔR} → List (Wrap ΔR) → Desc ΔL ΔR → Set
RightStar [] c = CoreStar c
RightStar (rseal Y ∷ Ys) c = ⊥
RightStar (rtag Y ∷ Ys) c = ⊤

-- the entry of a new pair of names: sealed outermost by the left name
-- (variable 0) and by the right name β, whose contents have β's binding
-- R as type
data PairEntry {ΔL ΔR} (β : TyVar ΔR) (R : Ty ΔR) :
    Entry (suc ΔL) ΔR → Set₁ where
  pair-entry : ∀ {Xs Ys c}
    → WFDesc c
    → repR Ys c ≡ R
    → PairEntry β R (seals fzero Xs (rseal β ∷ Ys) c)

-- the entry of a new left name only: sealed outermost by it, with right
-- values of type `★` (notes/logrel-dgg.md, Gaps D1 and D2)
data OnlyEntry {ΔL ΔR} : Entry (suc ΔL) ΔR → Set₁ where
  only-entry : ∀ {Xs Ys c}
    → WFDesc c
    → RightStar Ys c
    → OnlyEntry (seals fzero Xs Ys c)
