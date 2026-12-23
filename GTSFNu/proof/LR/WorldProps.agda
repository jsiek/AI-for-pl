module proof.LR.WorldProps where

-- File Charter:
--   * Properties of worlds (notes/logrel-dgg.md, Section 6.9, lemma 1):
--     renaming descriptors, entries and tags along store embeddings is
--     the identity at the identity embedding and respects composition,
--     so world extension is reflexive and transitive.  The worlds with
--     new names extend the world (`pairW⊒`, `onlyW⊒`).
--   * Composition of embeddings is associative with the identity as
--     unit; this holds on the nose because embeddings are canonical
--     (the left unit law, `∘↪-idˡ`, is in `proof.LR.World`).
--   * The right run's steps (`Steps`) compose, a pure step keeps the
--     prefix, and an ordinary world's run extends its scope.
--   * Renaming keeps well-formed descriptors well formed, and right
--     values of type `★` of type `★` (`WFDesc-rename`, `OnlyS-rename`).

open import Data.List using (List; []; _∷_; map)
import Data.Fin as Fin
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Vec using (Vec) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
import Data.Vec as Vec
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst₂)

open import Types
open import Consistency
  using (_↪ᵗ_; empty; keep; skip; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
         toRenameᵗ-∘)
open import proof.TypeInTermSubst using (toRename-id-eq; renameᵗ-id;
  StoreRename-wk-bind; renameᵗ-pointwise-id)
open import TyStore using (TyStore; _∋_⦂_)
open import Reduction using (StoreChange; StoreChanges; keep; bind; [];
  _∷_; applyStore; applyStores)
open import proof.Reduction using (_++χ_)
open import proof.LR.Desc
open import proof.LR.Steps using (embedᶜ; embedᶜˢ)
open import proof.LR.World

------------------------------------------------------------------------
-- Embeddings
------------------------------------------------------------------------

∘↪-idʳ : ∀ {Δ Δ′} (π : Δ ↪ᵗ Δ′) → π ∘↪ id↪ᵗ ≡ π
∘↪-idʳ empty = refl
∘↪-idʳ (keep π) = cong keep (∘↪-idʳ π)
∘↪-idʳ {Δ = zero} (skip π) = refl
∘↪-idʳ {Δ = suc Δ} (skip π) = cong skip (∘↪-idʳ π)

∘↪-assoc : ∀ {Δ₁ Δ₂ Δ₃ Δ₄}
    (π : Δ₃ ↪ᵗ Δ₄) (η : Δ₂ ↪ᵗ Δ₃) (θ : Δ₁ ↪ᵗ Δ₂)
  → (π ∘↪ η) ∘↪ θ ≡ π ∘↪ (η ∘↪ θ)
∘↪-assoc π η empty = refl
∘↪-assoc (skip π) (keep η) (keep θ) =
  cong skip (∘↪-assoc π (keep η) (keep θ))
∘↪-assoc (skip π) (keep η) (skip θ) =
  cong skip (∘↪-assoc π (keep η) (skip θ))
∘↪-assoc (skip π) (skip η) (keep θ) =
  cong skip (∘↪-assoc π (skip η) (keep θ))
∘↪-assoc (skip π) (skip η) (skip θ) =
  cong skip (∘↪-assoc π (skip η) (skip θ))
∘↪-assoc (keep π) (keep η) (keep θ) = cong keep (∘↪-assoc π η θ)
∘↪-assoc (keep π) (keep η) (skip θ) = cong skip (∘↪-assoc π η θ)
∘↪-assoc (keep π) (skip η) (keep θ) = cong skip (∘↪-assoc π η (keep θ))
∘↪-assoc (keep π) (skip η) (skip θ) = cong skip (∘↪-assoc π η (skip θ))

------------------------------------------------------------------------
-- The right store inside the right scope: runs, coherence, growth
------------------------------------------------------------------------

-- every run has its steps
step1 : ∀ {Θ Θ′ Δ} (p : Prefix Θ Δ) (χ : StoreChange Θ Θ′)
  → Σ[ Δ′ ∈ TyCtx ] Σ[ p′ ∈ Prefix Θ′ Δ′ ] Σ[ ρ ∈ Δ ↪ᵗ Δ′ ] Step1 p χ p′ ρ
step1 pid χ = _ , pid , embedᶜ χ , fresh
step1 (pres p) keep = _ , pres p , id↪ᵗ , stay
step1 (pres p) (bind A) = _ , consumeᴾ p , id↪ᵗ , take

steps : ∀ {Θ Θ′ Δ} (p : Prefix Θ Δ) (χs : StoreChanges Θ Θ′)
  → Σ[ Δ′ ∈ TyCtx ] Σ[ p′ ∈ Prefix Θ′ Δ′ ] Σ[ ρ ∈ Δ ↪ᵗ Δ′ ] Steps p χs p′ ρ
steps p [] = _ , p , id↪ᵗ , done refl
steps p (χ ∷ χs) with step1 p χ
steps p (χ ∷ χs) | Δ₁ , p₁ , ρ₁ , s₁ with steps p₁ χs
steps p (χ ∷ χs) | Δ₁ , p₁ , ρ₁ , s₁ | Δ′ , p′ , ρ₂ , ss =
  Δ′ , p′ , ρ₂ ∘↪ ρ₁ , more s₁ ss refl

ιᴾ-consume : ∀ {Θ Δ} (p : Prefix Θ Δ) (X : TyVar Θ)
  → toRenameᵗ (ιᴾ (consumeᴾ p)) (Fin.suc X) ≡ Fin.suc (toRenameᵗ (ιᴾ p) X)
ιᴾ-consume pid X = refl
ιᴾ-consume (pres p) X = cong Fin.suc (ιᴾ-consume p X)

coh-id : ∀ {Θ Δ} (p : Prefix Θ Δ) → Coh p p id↪ᵗ id↪ᵗ
coh-id p X =
  trans (toRename-id-eq _) (cong (toRenameᵗ (ιᴾ p)) (sym (toRename-id-eq X)))

coh-step : ∀ {Θ Θ′ Δ Δ′} {p : Prefix Θ Δ} {χ : StoreChange Θ Θ′}
    {p′ : Prefix Θ′ Δ′} {ρ} → Step1 p χ p′ ρ → Coh p p′ (embedᶜ χ) ρ
coh-step {χ = χ} fresh X =
  trans (cong (toRenameᵗ (embedᶜ χ)) (toRename-id-eq X))
    (sym (toRename-id-eq _))
coh-step {p = pres p} stay = coh-id (pres p)
coh-step {p = pres p} take X =
  trans (toRename-id-eq _)
    (trans (sym (ιᴾ-consume p X))
      (cong (λ Y → toRenameᵗ (ιᴾ (consumeᴾ p)) (Fin.suc Y))
        (sym (toRename-id-eq X))))

coh-∘ : ∀ {Θ₁ Θ₂ Θ₃ Δ₁ Δ₂ Δ₃}
  {p₁ : Prefix Θ₁ Δ₁} {p₂ : Prefix Θ₂ Δ₂} {p₃ : Prefix Θ₃ Δ₃}
  {σ₁ : Θ₁ ↪ᵗ Θ₂} {σ₂ : Θ₂ ↪ᵗ Θ₃} {ρ₁ : Δ₁ ↪ᵗ Δ₂} {ρ₂ : Δ₂ ↪ᵗ Δ₃}
  → Coh p₁ p₂ σ₁ ρ₁ → Coh p₂ p₃ σ₂ ρ₂ → Coh p₁ p₃ (σ₂ ∘↪ σ₁) (ρ₂ ∘↪ ρ₁)
coh-∘ {p₁ = p₁} {p₃ = p₃} {σ₁} {σ₂} {ρ₁} {ρ₂} c₁ c₂ X =
  trans (toRenameᵗ-∘ ρ₂ ρ₁ _)
    (trans (cong (toRenameᵗ ρ₂) (c₁ X))
      (trans (c₂ _) (cong (toRenameᵗ (ιᴾ p₃)) (sym (toRenameᵗ-∘ σ₂ σ₁ X)))))

coh-steps : ∀ {Θ Θ′ Δ Δ′} {p : Prefix Θ Δ} {χs : StoreChanges Θ Θ′}
    {p′ : Prefix Θ′ Δ′} {ρ} → Steps p χs p′ ρ → Coh p p′ (embedᶜˢ χs) ρ
coh-steps {p = p} (done refl) = coh-id p
coh-steps {p = p} {χs = χ ∷ χs} {p′ = p′} (more {p₁ = p₁} s₁ ss refl) =
  coh-∘ {p₁ = p} {p₂ = p₁} {p₃ = p′} (coh-step s₁) (coh-steps ss)

infixr 5 _++ᴾ_

_++ᴾ_ : ∀ {Θ Δ Δ′} → Prefix Θ Δ → Prefix Δ Δ′ → Prefix Θ Δ′
p ++ᴾ pid = p
p ++ᴾ pres q = pres (p ++ᴾ q)

∘↪-idˡ : ∀ {Δ Δ′} (η : Δ ↪ᵗ Δ′) → id↪ᵗ ∘↪ η ≡ η
∘↪-idˡ empty = refl
∘↪-idˡ (keep η) = cong keep (∘↪-idˡ η)
∘↪-idˡ (skip η) = cong skip (∘↪-idˡ η)

skip-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂)
  → skip π ∘↪ η ≡ skip (π ∘↪ η)
skip-∘ π empty = refl
skip-∘ π (keep η) = refl
skip-∘ π (skip η) = refl

ιᴾ-++ : ∀ {Θ Δ Δ′} (p : Prefix Θ Δ) (q : Prefix Δ Δ′)
  → ιᴾ (p ++ᴾ q) ≡ ιᴾ q ∘↪ ιᴾ p
ιᴾ-++ p pid = sym (∘↪-idˡ (ιᴾ p))
ιᴾ-++ p (pres q) =
  trans (cong skip (ιᴾ-++ p q)) (sym (skip-∘ (ιᴾ q) (ιᴾ p)))

Grows-id : ∀ {Δ} → Grows (id↪ᵗ {Δ})
Grows-id = pid , refl

Grows-∘ : ∀ {Δ₁ Δ₂ Δ₃} {π : Δ₂ ↪ᵗ Δ₃} {η : Δ₁ ↪ᵗ Δ₂}
  → Grows π → Grows η → Grows (π ∘↪ η)
Grows-∘ (q , refl) (q′ , refl) = q′ ++ᴾ q , sym (ιᴾ-++ q′ q)

-- a run's scope embedding grows
Step1-grows : ∀ {Θ Θ′ Δ Δ′} {p : Prefix Θ Δ} {χ : StoreChange Θ Θ′}
    {p′ : Prefix Θ′ Δ′} {ρ} → Step1 p χ p′ ρ → Grows ρ
Step1-grows (fresh {χ = keep}) = pid , refl
Step1-grows (fresh {χ = bind A}) = pres pid , refl
Step1-grows stay = pid , refl
Step1-grows take = pid , refl

Steps-grows : ∀ {Θ Θ′ Δ Δ′} {p : Prefix Θ Δ} {χs : StoreChanges Θ Θ′}
    {p′ : Prefix Θ′ Δ′} {ρ} → Steps p χs p′ ρ → Grows ρ
Steps-grows (done refl) = Grows-id
Steps-grows (more s ss refl) = Grows-∘ (Steps-grows ss) (Step1-grows s)

StoreRen-id : ∀ {Θ} {Σ : TyStore Θ} → StoreRen id↪ᵗ Σ Σ
StoreRen-id {Σ = Σ} {X} {A} X∈ =
  subst₂ (λ Y B → Σ ∋ Y ⦂ B) (sym (toRename-id-eq X))
    (sym (renameᵗ-pointwise-id (toRenameᵗ id↪ᵗ) A toRename-id-eq)) X∈

StoreRen-∘ : ∀ {Θ₁ Θ₂ Θ₃} {π : Θ₂ ↪ᵗ Θ₃} {η : Θ₁ ↪ᵗ Θ₂}
    {Σ₁ : TyStore Θ₁} {Σ₂ : TyStore Θ₂} {Σ₃ : TyStore Θ₃}
  → StoreRen η Σ₁ Σ₂ → StoreRen π Σ₂ Σ₃ → StoreRen (π ∘↪ η) Σ₁ Σ₃
StoreRen-∘ {π = π} {η} {Σ₃ = Σ₃} hη hπ {X} {A} X∈ =
  subst₂ (λ Y B → Σ₃ ∋ Y ⦂ B) (sym (toRenameᵗ-∘ π η X))
    (trans (renameᵗ-comp (toRenameᵗ η) (toRenameᵗ π) A)
      (renameᵗ-cong A (λ Y → sym (toRenameᵗ-∘ π η Y))))
    (hπ (hη X∈))

-- a store change keeps the old entries
StoreRen-step : ∀ {Θ Θ′} (χ : StoreChange Θ Θ′) {Σ : TyStore Θ}
  → StoreRen (embedᶜ χ) Σ (applyStore χ Σ)
StoreRen-step keep = StoreRen-id
StoreRen-step (bind A) = StoreRename-wk-bind

StoreRen-steps : ∀ {Θ Θ′} (χs : StoreChanges Θ Θ′) {Σ : TyStore Θ}
  → StoreRen (embedᶜˢ χs) Σ (applyStores χs Σ)
StoreRen-steps [] = StoreRen-id
StoreRen-steps (χ ∷ χs) = StoreRen-∘ (StoreRen-step χ) (StoreRen-steps χs)

------------------------------------------------------------------------
-- The extension made by two reductions
------------------------------------------------------------------------

-- the right run's steps give the new scope and the store's place in it
stepExt : ∀ {w : World} {ΔL₁ ΘR₁ Δ₁}
    (χsL : StoreChanges (ΔL w) ΔL₁) (χsR : StoreChanges (storeR w) ΘR₁)
    {p₁ : Prefix ΘR₁ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Steps (pre w) χsR p₁ ρ
  → (tags : TyVar ΔL₁ → Tag ΔL₁ Δ₁)
  → (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
         ≡ renameTag (embedᶜˢ χsL) ρ (tag w X))
  → mkWorld ΔL₁ Δ₁ tags ΘR₁ p₁ (applyStores χsR (ΣR w)) ⊒ w
stepExt χsL χsR {ρ = ρ} st tags ok =
  ext (embedᶜˢ χsL) ρ (embedᶜˢ χsR) (coh-steps st) (Steps-grows st) ok
    (StoreRen-steps χsR)

------------------------------------------------------------------------
-- Variables, lists and types
------------------------------------------------------------------------

renameVar-id : ∀ {Δ} (X : TyVar Δ) → renameVar id↪ᵗ X ≡ X
renameVar-id = toRename-id-eq

renameVar-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂) X
  → renameVar π (renameVar η X) ≡ renameVar (π ∘↪ η) X
renameVar-∘ π η X = sym (toRenameᵗ-∘ π η X)

map-renameVar-id : ∀ {Δ} (Xs : List (TyVar Δ))
  → map (renameVar id↪ᵗ) Xs ≡ Xs
map-renameVar-id [] = refl
map-renameVar-id (X ∷ Xs) = cong₂ _∷_ (renameVar-id X) (map-renameVar-id Xs)

map-renameVar-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂)
    (Xs : List (TyVar Δ₁))
  → map (renameVar π) (map (renameVar η) Xs) ≡ map (renameVar (π ∘↪ η)) Xs
map-renameVar-∘ π η [] = refl
map-renameVar-∘ π η (X ∷ Xs) =
  cong₂ _∷_ (renameVar-∘ π η X) (map-renameVar-∘ π η Xs)

renameWrap-id : ∀ {Δ} (W : Wrap Δ) → renameWrap id↪ᵗ W ≡ W
renameWrap-id (rseal Y) = cong rseal (renameVar-id Y)
renameWrap-id (rtag Y) = cong rtag (renameVar-id Y)

renameWrap-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂) W
  → renameWrap π (renameWrap η W) ≡ renameWrap (π ∘↪ η) W
renameWrap-∘ π η (rseal Y) = cong rseal (renameVar-∘ π η Y)
renameWrap-∘ π η (rtag Y) = cong rtag (renameVar-∘ π η Y)

map-renameWrap-id : ∀ {Δ} (Ys : List (Wrap Δ))
  → map (renameWrap id↪ᵗ) Ys ≡ Ys
map-renameWrap-id [] = refl
map-renameWrap-id (W ∷ Ys) =
  cong₂ _∷_ (renameWrap-id W) (map-renameWrap-id Ys)

map-renameWrap-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂)
    (Ys : List (Wrap Δ₁))
  → map (renameWrap π) (map (renameWrap η) Ys)
    ≡ map (renameWrap (π ∘↪ η)) Ys
map-renameWrap-∘ π η [] = refl
map-renameWrap-∘ π η (W ∷ Ys) =
  cong₂ _∷_ (renameWrap-∘ π η W) (map-renameWrap-∘ π η Ys)

renameTy-id : ∀ {Δ} (A : Ty Δ) → renameᵗ (toRenameᵗ id↪ᵗ) A ≡ A
renameTy-id A = trans (renameᵗ-cong A toRename-id-eq) (renameᵗ-id A)

renameTy-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂) (A : Ty Δ₁)
  → renameᵗ (toRenameᵗ π) (renameᵗ (toRenameᵗ η) A)
    ≡ renameᵗ (toRenameᵗ (π ∘↪ η)) A
renameTy-∘ π η A =
  trans (renameᵗ-comp (toRenameᵗ η) (toRenameᵗ π) A)
    (renameᵗ-cong A (λ X → sym (toRenameᵗ-∘ π η X)))

map-renameTy-id : ∀ {Δ k} (As : Vec (Ty Δ) k)
  → Vec.map (renameᵗ (toRenameᵗ id↪ᵗ)) As ≡ As
map-renameTy-id []ᵛ = refl
map-renameTy-id (A ∷ᵛ As) = cong₂ _∷ᵛ_ (renameTy-id A) (map-renameTy-id As)

map-renameTy-∘ : ∀ {Δ₁ Δ₂ Δ₃ k} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂)
    (As : Vec (Ty Δ₁) k)
  → Vec.map (renameᵗ (toRenameᵗ π)) (Vec.map (renameᵗ (toRenameᵗ η)) As)
    ≡ Vec.map (renameᵗ (toRenameᵗ (π ∘↪ η))) As
map-renameTy-∘ π η []ᵛ = refl
map-renameTy-∘ π η (A ∷ᵛ As) =
  cong₂ _∷ᵛ_ (renameTy-∘ π η A) (map-renameTy-∘ π η As)

------------------------------------------------------------------------
-- Descriptors, entries and tags
------------------------------------------------------------------------

mutual
  renameDesc-id : ∀ {ΔL ΔR} (c : Desc ΔL ΔR)
    → renameDesc id↪ᵗ id↪ᵗ c ≡ c
  renameDesc-id (desc p env envR) =
    cong₂ (desc p) (renameEntries-id env) (map-renameTy-id envR)
  renameDesc-id (atom A A′ R ρl ρr) =
    cong₂ (atom A A′ R) (∘↪-idˡ ρl) (∘↪-idˡ ρr)

  renameEntries-id : ∀ {ΔL ΔR k} (es : Vec (Entry ΔL ΔR) k)
    → renameEntries id↪ᵗ id↪ᵗ es ≡ es
  renameEntries-id []ᵛ = refl
  renameEntries-id (e ∷ᵛ es) =
    cong₂ _∷ᵛ_ (renameEntry-id e) (renameEntries-id es)

  renameEntry-id : ∀ {ΔL ΔR} (e : Entry ΔL ΔR)
    → renameEntry id↪ᵗ id↪ᵗ e ≡ e
  renameEntry-id (seals X Xs Ys c)
    rewrite renameVar-id X | map-renameVar-id Xs | map-renameWrap-id Ys
          | renameDesc-id c = refl

mutual
  renameDesc-∘ : ∀ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃}
      (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
      (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) (c : Desc ΔL₁ ΔR₁)
    → renameDesc πL πR (renameDesc ηL ηR c)
      ≡ renameDesc (πL ∘↪ ηL) (πR ∘↪ ηR) c
  renameDesc-∘ πL ηL πR ηR (desc p env envR) =
    cong₂ (desc p) (renameEntries-∘ πL ηL πR ηR env)
      (map-renameTy-∘ πR ηR envR)
  renameDesc-∘ πL ηL πR ηR (atom A A′ R ρl ρr) =
    cong₂ (atom A A′ R) (sym (∘↪-assoc πL ηL ρl))
      (sym (∘↪-assoc πR ηR ρr))

  renameEntries-∘ : ∀ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃ k}
      (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
      (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) (es : Vec (Entry ΔL₁ ΔR₁) k)
    → renameEntries πL πR (renameEntries ηL ηR es)
      ≡ renameEntries (πL ∘↪ ηL) (πR ∘↪ ηR) es
  renameEntries-∘ πL ηL πR ηR []ᵛ = refl
  renameEntries-∘ πL ηL πR ηR (e ∷ᵛ es) =
    cong₂ _∷ᵛ_ (renameEntry-∘ πL ηL πR ηR e)
      (renameEntries-∘ πL ηL πR ηR es)

  renameEntry-∘ : ∀ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃}
      (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
      (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) (e : Entry ΔL₁ ΔR₁)
    → renameEntry πL πR (renameEntry ηL ηR e)
      ≡ renameEntry (πL ∘↪ ηL) (πR ∘↪ ηR) e
  renameEntry-∘ πL ηL πR ηR (seals X Xs Ys c)
    rewrite renameVar-∘ πL ηL X | map-renameVar-∘ πL ηL Xs
          | map-renameWrap-∘ πR ηR Ys | renameDesc-∘ πL ηL πR ηR c = refl

------------------------------------------------------------------------
-- The types a descriptor relates, renamed
------------------------------------------------------------------------

lookup-renameEntries : ∀ {ΔL ΔL′ ΔR ΔR′ k}
    (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′) (es : Vec (Entry ΔL ΔR) k) X
  → Vec.lookup (renameEntries σL σR es) X
    ≡ renameEntry σL σR (Vec.lookup es X)
lookup-renameEntries σL σR (e ∷ᵛ es) Fin.zero = refl
lookup-renameEntries σL σR (e ∷ᵛ es) (Fin.suc X) =
  lookup-renameEntries σL σR es X

entryTy-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (e : Entry ΔL ΔR)
  → entryTy (renameEntry σL σR e) ≡ renameᵗ (toRenameᵗ σL) (entryTy e)
entryTy-rename σL σR (seals X Xs Ys c) = refl

leftTy-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (c : Desc ΔL ΔR)
  → leftTy (renameDesc σL σR c) ≡ renameᵗ (toRenameᵗ σL) (leftTy c)
leftTy-rename σL σR (desc {A = A} p env envR) =
  trans (substᵗ-cong A eq)
    (sym (renameᵗ-subst (toRenameᵗ σL)
      (λ X → entryTy (Vec.lookup env X)) A))
  where
  eq : ∀ X → entryTy (Vec.lookup (renameEntries σL σR env) X)
    ≡ renameᵗ (toRenameᵗ σL) (entryTy (Vec.lookup env X))
  eq X = trans (cong entryTy (lookup-renameEntries σL σR env X))
    (entryTy-rename σL σR (Vec.lookup env X))
leftTy-rename σL σR (atom A A′ R ρl ρr) = sym (renameTy-∘ σL ρl A)

rightTy-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (c : Desc ΔL ΔR)
  → rightTy (renameDesc σL σR c) ≡ renameᵗ (toRenameᵗ σR) (rightTy c)
rightTy-rename σL σR (desc {A′ = A′} p env envR) =
  trans (substᵗ-cong A′ (λ X → lookup-map X (renameᵗ (toRenameᵗ σR)) envR))
    (sym (renameᵗ-subst (toRenameᵗ σR) (Vec.lookup envR) A′))
rightTy-rename σL σR (atom A A′ R ρl ρr) = sym (renameTy-∘ σR ρr A′)

repL-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (Xs : List (TyVar ΔL)) (c : Desc ΔL ΔR)
  → repL (map (renameVar σL) Xs) (renameDesc σL σR c)
    ≡ renameᵗ (toRenameᵗ σL) (repL Xs c)
repL-rename σL σR [] c = leftTy-rename σL σR c
repL-rename σL σR (X ∷ Xs) c = refl

repR-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (Ys : List (Wrap ΔR)) (c : Desc ΔL ΔR)
  → repR (map (renameWrap σR) Ys) (renameDesc σL σR c)
    ≡ renameᵗ (toRenameᵗ σR) (repR Ys c)
repR-rename σL σR [] c = rightTy-rename σL σR c
repR-rename σL σR (rseal Y ∷ Ys) c = refl
repR-rename σL σR (rtag Y ∷ Ys) c = refl

-- well-formedness is kept by renaming
WFDesc-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (c : Desc ΔL ΔR) → WFDesc c → WFDesc (renameDesc σL σR c)
WFDesc-rename σL σR (desc p env envR) (wf , wo) =
  (λ {Z} {Y′} z → subst₂ RSealed (sym (lookup-renameEntries σL σR env Z))
    (sym (lookup-map Y′ (renameᵗ (toRenameᵗ σR)) envR))
    (ren (wf z))) ,
  (λ {Y′} y → trans (lookup-map Y′ (renameᵗ (toRenameᵗ σR)) envR)
    (cong (renameᵗ (toRenameᵗ σR)) (wo y)))
  where
  ren : ∀ {e T} → RSealed e T
    → RSealed (renameEntry σL σR e) (renameᵗ (toRenameᵗ σR) T)
  ren rsealed = rsealed
WFDesc-rename σL σR (atom A A′ R ρl ρr) wf = tt

-- so is a core into `★`, whatever the seals around it
CoreStar-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (c : Desc ΔL ΔR) → CoreStar c → CoreStar (renameDesc σL σR c)
CoreStar-rename σL σR (desc p env envR) h = h
CoreStar-rename σL σR (atom A A′ R ρl ρr) h = h

-- and so is a right type `★`
RightStar-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (Ys : List (Wrap ΔR)) (c : Desc ΔL ΔR) → RightStar Ys c
  → RightStar (map (renameWrap σR) Ys) (renameDesc σL σR c)
RightStar-rename σL σR [] c h = CoreStar-rename σL σR c h
RightStar-rename σL σR (rseal Y ∷ Ys) c ()
RightStar-rename σL σR (rtag Y ∷ Ys) c h = h

OnlyS-rename : ∀ {ΔL ΔL′ ΔR ΔR′} (σL : ΔL ↪ᵗ ΔL′) (σR : ΔR ↪ᵗ ΔR′)
    (Ys : List (Wrap ΔR)) (c : Desc ΔL ΔR)
  → WFDesc c × RightStar Ys c
  → WFDesc (renameDesc σL σR c)
    × RightStar (map (renameWrap σR) Ys) (renameDesc σL σR c)
OnlyS-rename σL σR Ys c (wf , cs) =
  WFDesc-rename σL σR c wf , RightStar-rename σL σR Ys c cs

renameTag-id : ∀ {ΔL ΔR} (t : Tag ΔL ΔR) → renameTag id↪ᵗ id↪ᵗ t ≡ t
renameTag-id (just Y , e)
  rewrite renameVar-id Y | renameEntry-id e = refl
renameTag-id (nothing , e) rewrite renameEntry-id e = refl

renameTag-∘ : ∀ {ΔL₁ ΔL₂ ΔL₃ ΔR₁ ΔR₂ ΔR₃}
    (πL : ΔL₂ ↪ᵗ ΔL₃) (ηL : ΔL₁ ↪ᵗ ΔL₂)
    (πR : ΔR₂ ↪ᵗ ΔR₃) (ηR : ΔR₁ ↪ᵗ ΔR₂) (t : Tag ΔL₁ ΔR₁)
  → renameTag πL πR (renameTag ηL ηR t)
    ≡ renameTag (πL ∘↪ ηL) (πR ∘↪ ηR) t
renameTag-∘ πL ηL πR ηR (just Y , e)
  rewrite renameVar-∘ πR ηR Y | renameEntry-∘ πL ηL πR ηR e = refl
renameTag-∘ πL ηL πR ηR (nothing , e)
  rewrite renameEntry-∘ πL ηL πR ηR e = refl

------------------------------------------------------------------------
-- Extension is reflexive and transitive
------------------------------------------------------------------------

⊒-refl : ∀ (w : World) → w ⊒ w
⊒-refl w =
  ext id↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id tags≡′ StoreRen-id
  where
  tags≡′ : ∀ X → tag w (toRenameᵗ id↪ᵗ X) ≡ renameTag id↪ᵗ id↪ᵗ (tag w X)
  tags≡′ X = trans (cong (tag w) (toRename-id-eq X))
                   (sym (renameTag-id (tag w X)))

⊒-trans : ∀ {w w′ w″ : World} → w″ ⊒ w′ → w′ ⊒ w → w″ ⊒ w
⊒-trans {w} {w′} {w″} e′ e =
  ext (ρL e′ ∘↪ ρL e) (ρR e′ ∘↪ ρR e) (ρS e′ ∘↪ ρS e)
    (coh-∘ {p₁ = pre w} {p₂ = pre w′} {p₃ = pre w″} (coh e) (coh e′))
    (Grows-∘ (grows e′) (grows e)) tags≡′ (StoreRen-∘ (ΣR⊒ e) (ΣR⊒ e′))
  where
  tags≡′ : ∀ X → tag w″ (toRenameᵗ (ρL e′ ∘↪ ρL e) X)
    ≡ renameTag (ρL e′ ∘↪ ρL e) (ρR e′ ∘↪ ρR e) (tag w X)
  tags≡′ X =
    trans (cong (tag w″) (toRenameᵗ-∘ (ρL e′) (ρL e) X))
      (trans (tags≡ e′ (toRenameᵗ (ρL e) X))
        (trans (cong (renameTag (ρL e′) (ρR e′)) (tags≡ e X))
          (renameTag-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) (tag w X))))

------------------------------------------------------------------------
-- The worlds with new names extend the world
------------------------------------------------------------------------

-- `δ ↑ᴵ pairW⊒ w np` is `δ ↑ᴾ np`, and `δ ↑ᴵ onlyW⊒ w no` is
-- `δ ↑ᴼ no`, by definition
-- (the new left name's tag t is free: `tags≡` concerns the old names)
pairW⊒ : ∀ (w : World) (np : NewPair w) t → pairW w np t ⊒ w
pairW⊒ w np t =
  ext wk↪ᵗ (ρᴺ np) wk↪ᵗ (coh-step (stepᴺ np)) (Step1-grows (stepᴺ np))
    (λ X → cong (λ Y → renameTag wk↪ᵗ (ρᴺ np) (tag w Y))
      (toRename-id-eq X))
    StoreRename-wk-bind

leftW⊒ : ∀ (w : World) t → leftW w t ⊒ w
leftW⊒ w t =
  ext wk↪ᵗ id↪ᵗ id↪ᵗ (coh-id (pre w)) Grows-id
    (λ X → cong (λ Y → renameTag wk↪ᵗ id↪ᵗ (tag w Y)) (toRename-id-eq X))
    StoreRen-id

onlyW⊒ : ∀ (w : World) (no : NewOnly w) t → onlyW w no t ⊒ w
onlyW⊒ w no t = leftW⊒ w t

-- a new link for a right type is one for an equal type, with the same
-- entry
NewLink-≡ : ∀ {w : World} {T T′ : Ty (ΔR w)}
  → T ≡ T′ → NewLink w T → NewLink w T′
NewLink-≡ eq nl =
  newLink (βᴸ nl) (trans (sym eq) (isName nl)) (entryᴸ nl) (link-ok nl)

------------------------------------------------------------------------
-- The right run's steps
------------------------------------------------------------------------

Steps-≡ : ∀ {Θ Θ′ Δ Δ′} {p : Prefix Θ Δ} {χs : StoreChanges Θ Θ′}
    {p′ : Prefix Θ′ Δ′} {ρ ρ′ : Δ ↪ᵗ Δ′}
  → ρ ≡ ρ′ → Steps p χs p′ ρ → Steps p χs p′ ρ′
Steps-≡ refl st = st

-- runs compose
Steps-++ : ∀ {Θ₀ Θ₁ Θ₂ Δ₀ Δ₁ Δ₂} {p₀ : Prefix Θ₀ Δ₀}
    {χs : StoreChanges Θ₀ Θ₁} {ψs : StoreChanges Θ₁ Θ₂}
    {p₁ : Prefix Θ₁ Δ₁} {p₂ : Prefix Θ₂ Δ₂} {ρ ρ′}
  → Steps p₀ χs p₁ ρ → Steps p₁ ψs p₂ ρ′
  → Steps p₀ (χs ++χ ψs) p₂ (ρ′ ∘↪ ρ)
Steps-++ {ρ′ = ρ′} (done refl) st′ = Steps-≡ (sym (∘↪-idʳ ρ′)) st′
Steps-++ {ρ′ = ρ′} (more {ρ₁ = ρ₁} {ρ₂ = ρ₂} s ss refl) st′ =
  more s (Steps-++ ss st′) (sym (∘↪-assoc ρ′ ρ₂ ρ₁))

-- the store after two runs
applyStores-++ : ∀ {Θ₀ Θ₁ Θ₂} (χs : StoreChanges Θ₀ Θ₁)
    (ψs : StoreChanges Θ₁ Θ₂) (Σ : TyStore Θ₀)
  → applyStores (χs ++χ ψs) Σ ≡ applyStores ψs (applyStores χs Σ)
applyStores-++ [] ψs Σ = refl
applyStores-++ (χ ∷ χs) ψs Σ = applyStores-++ χs ψs (applyStore χ Σ)

-- a pure step keeps the prefix
step1-keep : ∀ {Θ Δ} (p : Prefix Θ Δ) → Step1 p keep p id↪ᵗ
step1-keep pid = fresh
step1-keep (pres p) = stay

Steps-keep : ∀ {Θ Δ} (p : Prefix Θ Δ) → Steps p (keep ∷ []) p id↪ᵗ
Steps-keep p = more (step1-keep p) (done refl) (sym (∘↪-idʳ id↪ᵗ))

-- an ordinary world's run: the scope is the store
Steps-pid : ∀ {Θ Θ′} (χs : StoreChanges Θ Θ′)
  → Steps pid χs pid (embedᶜˢ χs)
Steps-pid [] = done refl
Steps-pid (χ ∷ χs) = more fresh (Steps-pid χs) refl
