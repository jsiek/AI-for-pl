module proof.LR.StoreSteps where

-- File Charter:
--   * How the right store sits in the world's right scope (`Prefix`), and
--     how a run moves it (`Step1`, `Steps`): a run's allocation takes the
--     oldest reserved variable or extends the scope.
--   * What an extension of a world keeps: the store's place in the scope
--     (`Coh`), the scope's old variables (`Grows`) and the store's
--     bindings (`StoreRen`), each closed under identity, composition and
--     a run's steps.
--   * Runs compose (`Steps-++`), a pure step keeps the prefix
--     (`Steps-keep`), and every run has its steps (`steps`).
--   * Composition of embeddings is associative with the identity as
--     unit, and renaming along them respects both.

open import Data.Fin using () renaming (zero to fzero)
open import Data.Nat using (suc; zero)
open import Data.List using ([]; _∷_; map)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
import Data.Vec as Vec
open import Data.Product using (_,_; Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; cong₂; subst₂)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; _∘↪_; skip; id↪ᵗ; empty; keep;
  toRenameᵗ-∘)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ) renaming (suc to sucℕ)
open import TyStore using (TyStore; _∋_⦂_)
open import Reduction using (StoreChange; StoreChanges; keep; bind; []; _∷_;
  applyStore; applyStores)
open import proof.TypeInTermSubst using (StoreRename; toRename-id-eq;
  renameᵗ-id; StoreRename-wk-bind; renameᵗ-pointwise-id)
import Data.Fin as Fin
open import proof.Reduction using (_++χ_)
open import proof.LR.Precision
open import proof.LR.Steps using (embedᶜ; embedᶜˢ)

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

renameVar : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → TyVar Δ → TyVar Δ′
renameVar σ = toRenameᵗ σ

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
-- Variables, lists and types
------------------------------------------------------------------------

renameVar-id : ∀ {Δ} (X : TyVar Δ) → renameVar id↪ᵗ X ≡ X
renameVar-id = toRename-id-eq

renameVar-∘ : ∀ {Δ₁ Δ₂ Δ₃} (π : Δ₂ ↪ᵗ Δ₃) (η : Δ₁ ↪ᵗ Δ₂) X
  → renameVar π (renameVar η X) ≡ renameVar (π ∘↪ η) X
renameVar-∘ π η X = sym (toRenameᵗ-∘ π η X)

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
