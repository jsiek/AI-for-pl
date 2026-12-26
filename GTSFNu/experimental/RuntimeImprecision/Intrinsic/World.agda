module experimental.RuntimeImprecision.Intrinsic.World where

-- File Charter:
--   * Worlds over runtime imprecision: as `proof.LR.World`, but left
--     name X's tag is an entry sealed at X, against `★`, and a new name's
--     record holds its contents' derivation.  No typing premise is needed.
--   * Extension is reflexive and transitive; the worlds with new names
--     extend the world.

open import Data.Fin using (zero; suc)
open import Data.Nat using () renaming (suc to sucℕ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.HeterogeneousEquality as H using (_≅_; refl)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
  toRenameᵗ-∘)
open import CastTerms using (Term)
open import Reduction using (StoreChanges; bind; applyStore; applyStores)
open import proof.TypeInTermSubst using (toRename-id-eq;
  StoreRename-wk-bind)
open import proof.LR.Steps using (embedᶜˢ)
open import proof.LR.World public using (Prefix; pid; pres; ιᴾ; consumeᴾ;
  Step1; fresh; stay; take; Steps; done; more; Coh; Grows; StoreRen)
open import proof.LR.WorldProps using (coh-id; coh-step; coh-∘; coh-steps;
  Grows-id; Grows-∘; Step1-grows; Steps-grows; StoreRen-id; StoreRen-∘;
  StoreRen-steps; renameTy-id)
open import proof.LR.Precision using (Corr)
open import experimental.RuntimeImprecision.Intrinsic.Syntax

record World : Set₁ where
  constructor mkWorld
  field
    ΔL : TyCtx
    ΔR : TyCtx
    tag : ∀ X → Entry ΔL ΔR X ★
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

-- an entry at an equal name
atName : ∀ {ΔL ΔR X Y B} → X ≡ Y → Entry ΔL ΔR X B → Entry ΔL ΔR Y B
atName {B = B} eq = subst (λ X → Entry _ _ X B) eq

atName-≅ : ∀ {ΔL ΔR X Y B} (eq : X ≡ Y) (e : Entry ΔL ΔR X B)
  → atName eq e ≅ e
atName-≅ refl e = refl

newTags : (w : World) {Δ′ : TyCtx} → ΔR w ↪ᵗ Δ′
  → Entry (sucℕ (ΔL w)) Δ′ zero ★ → ∀ X → Entry (sucℕ (ΔL w)) Δ′ X ★
newTags w ρ t zero = t
newTags w ρ t (suc X) =
  atName (cong suc (toRename-id-eq X)) (renE wk↪ᵗ ρ (tag w X))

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
    Dᴺ : RImp (sucℕ (ΔL w)) ΔRᴺ Aᴺ (renameᵗ (toRenameᵗ (ιᴾ preᴺ)) (⇑ᵗ Ar))

  βᴺ : TyVar ΔRᴺ
  βᴺ = toRenameᵗ (ιᴾ preᴺ) zero

  entryᴺ : Entry (sucℕ (ΔL w)) ΔRᴺ zero (＇ βᴺ)
  entryᴺ = sealᴸ (sealᴿ Dᴺ)

open NewPair public

-- a new left name, its contents against `★`
record NewOnly (w : World) : Set₁ where
  constructor newOnly
  field
    Aᴼ : Ty (sucℕ (ΔL w))
    Dᴼ : RImp (sucℕ (ΔL w)) (ΔR w) Aᴼ ★

  entryᴼ : Entry (sucℕ (ΔL w)) (ΔR w) zero ★
  entryᴼ = sealᴸ Dᴼ

open NewOnly public

-- a new left name linked to the existing right name that T is
record NewLink (w : World) (T : Ty (ΔR w)) : Set₁ where
  constructor newLink
  field
    βᴸ : TyVar (ΔR w)
    isName : T ≡ ＇ βᴸ
    content : NewOnly w

  entryᴸ : Entry (sucℕ (ΔL w)) (ΔR w) zero (＇ βᴸ)
  entryᴸ = sealᴸ (sealᴿ (Dᴼ content))

open NewLink public

pairW : (w : World) (np : NewPair w) → Entry (sucℕ (ΔL w)) (ΔRᴺ np) zero ★
  → World
pairW w np t =
  mkWorld (sucℕ (ΔL w)) (ΔRᴺ np) (newTags w (ρᴺ np) t)
    (sucℕ (storeR w)) (preᴺ np) (applyStore (bind (Ar np)) (ΣR w))

leftW : (w : World) → Entry (sucℕ (ΔL w)) (ΔR w) zero ★ → World
leftW w t =
  mkWorld (sucℕ (ΔL w)) (ΔR w) (newTags w id↪ᵗ t) (storeR w) (pre w) (ΣR w)

------------------------------------------------------------------------
-- Extension
------------------------------------------------------------------------

-- the tag of an equal name
tag-≅ : ∀ (w : World) {X Y} → X ≡ Y → tag w X ≅ tag w Y
tag-≅ w refl = refl

renE-≅ : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′) {X Y B}
    {e : Entry ΔL ΔR X B} {e′ : Entry ΔL ΔR Y B}
  → X ≡ Y → e ≅ e′ → renE σL σR e ≅ renE σL σR e′
renE-≅ σL σR refl refl = refl

⊒-refl : ∀ (w : World) → w ⊒ w
⊒-refl w =
  ext id↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id
    (λ X → H.≅-to-≡ (H.trans (tag-≅ w (toRename-id-eq X))
      (H.sym (renE-id (tag w X)))))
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
    H.≅-to-≡ (H.trans (tag-≅ w″ (toRenameᵗ-∘ (ρL e′) (ρL e) X))
      (H.trans (H.≡-to-≅ (tags≡ e′ (toRenameᵗ (ρL e) X)))
        (H.trans (renE-≅ (ρL e′) (ρR e′) refl (H.≡-to-≅ (tags≡ e X)))
          (renE-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) (tag w X)))))

stepExt : ∀ {w : World} {ΔL₁ ΘR₁ Δ₁}
    (χsL : StoreChanges (ΔL w) ΔL₁) (χsR : StoreChanges (storeR w) ΘR₁)
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Steps (pre w) χsR p₁ ρ
  → (tags : ∀ X → Entry ΔL₁ Δ₁ X ★)
  → (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
         ≡ renE (embedᶜˢ χsL) ρ (tag w X))
  → mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)) ⊒ w
stepExt χsL χsR {ρ = ρ} st tags ok =
  ext (embedᶜˢ χsL) ρ (embedᶜˢ χsR) (coh-steps st) (Steps-grows st) ok
    (StoreRen-steps χsR)

newTags-old : ∀ (w : World) {Δ′} (ρ : ΔR w ↪ᵗ Δ′) t X
  → newTags w ρ t (toRenameᵗ wk↪ᵗ X) ≡ renE wk↪ᵗ ρ (tag w X)
newTags-old w ρ t X =
  H.≅-to-≡ (H.trans (atName-≅ _ (renE wk↪ᵗ ρ (tag w (toRenameᵗ id↪ᵗ X))))
    (renE-≅ wk↪ᵗ ρ (toRename-id-eq X) (tag-≅ w (toRename-id-eq X))))

pairW⊒ : ∀ (w : World) (np : NewPair w) t → pairW w np t ⊒ w
pairW⊒ w np t =
  ext wk↪ᵗ (ρᴺ np) wk↪ᵗ (coh-step (stepᴺ np)) (Step1-grows (stepᴺ np))
    (newTags-old w (ρᴺ np) t) StoreRename-wk-bind

leftW⊒ : ∀ (w : World) t → leftW w t ⊒ w
leftW⊒ w t =
  ext wk↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id (newTags-old w id↪ᵗ t)
    StoreRen-id

NewLink-≡ : ∀ {w : World} {T T′ : Ty (ΔR w)}
  → T ≡ T′ → NewLink w T → NewLink w T′
NewLink-≡ eq nl = newLink (βᴸ nl) (trans (sym eq) (isName nl)) (content nl)

------------------------------------------------------------------------
-- Interpretations along extensions
------------------------------------------------------------------------

infixl 20 _↑ᴵ_

_↑ᴵ_ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {w w′ : World}
  → Env (ΔL w) (ΔR w) Φ → w′ ⊒ w → Env (ΔL w′) (ΔR w′) Φ
δ ↑ᴵ e = renI (ρL e) (ρR e) δ

↑ᴵ-refl : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {w : World} (δ : Env (ΔL w) (ΔR w) Φ)
  → δ ↑ᴵ ⊒-refl w ≡ δ
↑ᴵ-refl δ = renI-id δ

↑ᴵ-trans : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {w w′ w″ : World} (δ : Env (ΔL w) (ΔR w) Φ)
    (e′ : w″ ⊒ w′) (e : w′ ⊒ w)
  → (δ ↑ᴵ e) ↑ᴵ e′ ≡ δ ↑ᴵ ⊒-trans e′ e
↑ᴵ-trans δ e′ e = renI-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) δ

-- a link's name is the type of the variable it is linked to
link-eq : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {w : World} (δ : Env (ΔL w) (ΔR w) Φ) Y
    (nl : NewLink w (δr δ Y))
  → ＇ βᴸ nl ≡ δr (renI (wk↪ᵗ {ΔL w}) id↪ᵗ δ) Y
link-eq δ Y nl =
  trans (sym (isName nl))
    (trans (sym (renameTy-id (δr δ Y))) (sym (δr-ren wk↪ᵗ id↪ᵗ δ Y)))
