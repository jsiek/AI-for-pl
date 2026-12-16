module proof.TypeInTermSubst where

-- File Charter:
--   * Type-variable renaming and store transport for GTSFNu terms.
--     A run-time application `V •` is renamed and transported only
--     where its store's newest entry stays the newest (the stores are
--     inverted, `bindRen`, `bindTransport`); an embedding that skips
--     the newest name gives `blame` (`CastTerms.renameᵗᵐ`).
--   * Proves that renaming preserves values, coercion validity, and term
--     typing, with both lifted and freshly bound store corollaries.
--   * Supplies store replacement and lookup uniqueness used by preservation.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (suc)
import Data.Nat as Nat
import Data.Fin as Fin
open import Relation.Binary.PropositionalEquality
  using (cong; cong₂; sym; trans)
  renaming (subst to subst≡)

open import Types
open import TyStore
open import TermCtx hiding (_∋_⦂_)
open import Consistency
open import Coercion
open import Primitives
open import CastTerms
open import proof.Coercion using (⌈idᵍ⌉-rename)
open import proof.Consistency using (renameGenSafe; subst-left-gen-safe)

------------------------------------------------------------------------
-- Store lookup transport
------------------------------------------------------------------------

StoreTransport : ∀ {Δ}
  → TyStore Δ
  → TyStore Δ
  → Set
StoreTransport Σ Σ′ = ∀ {X A} → Σ ∋ X ⦂ A → Σ′ ∋ X ⦂ A

StoreRename : ∀ {Δ Δ′}
  → (rho : Δ ⇒ʳ Δ′)
  → TyStore Δ
  → TyStore Δ′
  → Set
StoreRename rho Σ Σ′ = ∀ {X A}
  → Σ ∋ X ⦂ A
  → Σ′ ∋ rho X ⦂ renameᵗ rho A

StoreRename-ext : ∀ {Δ Δ′} {rho : Δ ⇒ʳ Δ′} {Σ Σ′}
  → StoreRename rho Σ Σ′
  → StoreRename (extᵗ rho) (store-lift Σ) (store-lift Σ′)
StoreRename-ext {rho = rho} hΣ (S-lift∋ X∈ eq) =
  S-lift∋ (hΣ X∈)
    (trans (cong (renameᵗ (extᵗ rho)) eq) (renameᵗ-shift rho _))

toRename-keep-eq : ∀ {Δ Δ′} (rho : Δ ↪ᵗ Δ′) X
  → toRenameᵗ (keep rho) X ≡ extᵗ (toRenameᵗ rho) X
toRename-keep-eq rho Fin.zero = refl
toRename-keep-eq rho (Fin.suc X) = refl

StoreRename-keep : ∀ {Δ Δ′} {rho : Δ ↪ᵗ Δ′} {Σ Σ′}
  → StoreRename (toRenameᵗ rho) Σ Σ′
  → StoreRename (toRenameᵗ (keep rho))
      (store-lift Σ) (store-lift Σ′)
StoreRename-keep {rho = rho} hΣ (S-lift∋ X∈ eq) =
  S-lift∋ (hΣ X∈)
    (trans (cong (renameᵗ (toRenameᵗ (keep rho))) eq)
      (trans (renameᵗ-cong _ (toRename-keep-eq rho))
        (renameᵗ-shift (toRenameᵗ rho) _)))

toRename-id-eq : ∀ {Δ} (X : TyVar Δ) → toRenameᵗ id↪ᵗ X ≡ X
toRename-id-eq {Nat.zero} ()
toRename-id-eq {suc Δ} Fin.zero = refl
toRename-id-eq {suc Δ} (Fin.suc X) = cong Fin.suc (toRename-id-eq X)

toRename-wk-eq : ∀ {Δ} (X : TyVar Δ)
  → toRenameᵗ wk↪ᵗ X ≡ Fin.suc X
toRename-wk-eq X = cong Fin.suc (toRename-id-eq X)

renameᵗ-wk-eq : ∀ {Δ} (A : Ty Δ)
  → renameᵗ (toRenameᵗ wk↪ᵗ) A ≡ ⇑ᵗ A
renameᵗ-wk-eq A = renameᵗ-cong A toRename-wk-eq

StoreRename-ext-bind : ∀ {Δ Δ′} {rho : Δ ⇒ʳ Δ′} {Σ Σ′} {C : Ty Δ}
  → StoreRename rho Σ Σ′
  → StoreRename (extᵗ rho) (store-bind Σ C) (store-bind Σ′ (renameᵗ rho C))
StoreRename-ext-bind {rho = rho} hΣ (Z∋ eq) =
  Z∋ (trans (cong (renameᵗ (extᵗ rho)) eq) (renameᵗ-shift rho _))
StoreRename-ext-bind {rho = rho} hΣ (S-bind∋ X∈ eq) =
  S-bind∋ (hΣ X∈)
    (trans (cong (renameᵗ (extᵗ rho)) eq) (renameᵗ-shift rho _))

keep-shift : ∀ {Δ Δ′} (rho : Δ ↪ᵗ Δ′) (A : Ty Δ)
  → renameᵗ (toRenameᵗ (keep rho)) (⇑ᵗ A) ≡ ⇑ᵗ (renameᵗ (toRenameᵗ rho) A)
keep-shift rho A =
  trans (renameᵗ-cong (⇑ᵗ A) (toRename-keep-eq rho))
    (renameᵗ-shift (toRenameᵗ rho) A)

StoreRename-keep-bind : ∀ {Δ Δ′} {rho : Δ ↪ᵗ Δ′} {Σ Σ′} {C : Ty Δ}
  → StoreRename (toRenameᵗ rho) Σ Σ′
  → StoreRename (toRenameᵗ (keep rho))
      (store-bind Σ C) (store-bind Σ′ (renameᵗ (toRenameᵗ rho) C))
StoreRename-keep-bind {rho = rho} hΣ (Z∋ eq) =
  Z∋ (trans (cong (renameᵗ (toRenameᵗ (keep rho))) eq) (keep-shift rho _))
StoreRename-keep-bind {rho = rho} hΣ (S-bind∋ X∈ eq) =
  S-bind∋ (hΣ X∈)
    (trans (cong (renameᵗ (toRenameᵗ (keep rho))) eq) (keep-shift rho _))

shift-injective : ∀ {Δ} {A B : Ty Δ} → ⇑ᵗ A ≡ ⇑ᵗ B → A ≡ B
shift-injective {A = A} {B = B} eq =
  trans (sym (shift-openᵗ A ★))
    (trans (cong (λ T → T [ ★ ]ᵗ) eq) (shift-openᵗ B ★))

-- a store renamed from a binding by an embedding that keeps the
-- binding is a binding
data BindRen {Δ Δ′} (rho : Δ ↪ᵗ Δ′) (Σ : TyStore Δ) :
    TyStore (suc Δ′) → Set where
  bind-ren : ∀ {Σ′ A′}
    → StoreRename (toRenameᵗ rho) Σ Σ′
    → BindRen rho Σ (store-bind Σ′ A′)

bindRen : ∀ {Δ Δ′} {rho : Δ ↪ᵗ Δ′} {Σ A} {Σ′ : TyStore (suc Δ′)}
  → StoreRename (toRenameᵗ (keep rho)) (store-bind Σ A) Σ′
  → BindRen rho Σ Σ′
bindRen {Σ′ = store-lift Σ′} hΣ with hΣ (Z∋ refl)
... | ()
bindRen {rho = rho} {Σ = Σ} {Σ′ = store-bind Σ′ A′} hΣ = bind-ren at
  where
  at : StoreRename (toRenameᵗ rho) Σ Σ′
  at {X} {B} X∈ with hΣ (S-bind∋ {C = _} X∈ refl)
  ... | S-bind∋ X∈′ eq =
    subst≡ (λ T → Σ′ ∋ toRenameᵗ rho X ⦂ T)
      (shift-injective (trans (sym eq) (keep-shift rho B))) X∈′

data BindTransport {Δ} (Σ : TyStore Δ) : TyStore (suc Δ) → Set where
  bind-tr : ∀ {Σ′ A′}
    → StoreTransport Σ Σ′
    → BindTransport Σ (store-bind Σ′ A′)

bindTransport : ∀ {Δ} {Σ : TyStore Δ} {A} {Σ′ : TyStore (suc Δ)}
  → StoreTransport (store-bind Σ A) Σ′
  → BindTransport Σ Σ′
bindTransport {Σ′ = store-lift Σ′} hΣ with hΣ (Z∋ refl)
... | ()
bindTransport {Σ = Σ} {Σ′ = store-bind Σ′ A′} hΣ = bind-tr at
  where
  at : StoreTransport Σ Σ′
  at {X} {B} X∈ with hΣ (S-bind∋ {C = _} X∈ refl)
  ... | S-bind∋ X∈′ eq =
    subst≡ (λ T → Σ′ ∋ X ⦂ T) (shift-injective (sym eq)) X∈′

StoreRename-suc-lift : ∀ {Δ} {Σ : TyStore Δ}
  → StoreRename Fin.suc Σ (store-lift Σ)
StoreRename-suc-lift X∈ = S-lift∋ X∈ refl

StoreRename-suc-bind : ∀ {Δ} {Σ : TyStore Δ} {C : Ty Δ}
  → StoreRename Fin.suc Σ (store-bind Σ C)
StoreRename-suc-bind X∈ = S-bind∋ X∈ refl

renameᵗ-pointwise-id : ∀ {Δ} (rho : Δ ⇒ʳ Δ) (A : Ty Δ)
  → (∀ X → rho X ≡ X)
  → renameᵗ rho A ≡ A
renameᵗ-pointwise-id rho (＇ X) eq = cong ＇_ (eq X)
renameᵗ-pointwise-id rho (‵ ι) eq = refl
renameᵗ-pointwise-id rho ★ eq = refl
renameᵗ-pointwise-id rho (A ⇒ B) eq =
  cong₂ _⇒_ (renameᵗ-pointwise-id rho A eq)
    (renameᵗ-pointwise-id rho B eq)
renameᵗ-pointwise-id rho (`∀ A) eq =
  cong `∀ (renameᵗ-pointwise-id (extᵗ rho) A ext-eq)
  where
  ext-eq : ∀ X → extᵗ rho X ≡ X
  ext-eq Fin.zero = refl
  ext-eq (Fin.suc X) = cong Fin.suc (eq X)

renameᵗ-id : ∀ {Δ} (A : Ty Δ)
  → renameᵗ (λ X → X) A ≡ A
renameᵗ-id A = renameᵗ-pointwise-id (λ X → X) A (λ X → refl)

StoreRename-id : ∀ {Δ} {Σ : TyStore Δ}
  → StoreRename (λ X → X) Σ Σ
StoreRename-id {Σ = Σ} {A = A} X∈ =
  subst≡ (λ B → Σ ∋ _ ⦂ B) (sym (renameᵗ-id A)) X∈

storeRename-wk-lift-at : ∀ {Δ} {Σ : TyStore Δ}
    (X : TyVar Δ) (A : Ty Δ)
  → Σ ∋ X ⦂ A
  → store-lift Σ ∋ toRenameᵗ wk↪ᵗ X
      ⦂ renameᵗ (toRenameᵗ wk↪ᵗ) A
storeRename-wk-lift-at {Σ = Σ} X A X∈ =
  subst≡ (λ B → store-lift Σ ∋ toRenameᵗ wk↪ᵗ X ⦂ B)
    (sym (renameᵗ-wk-eq A))
    (subst≡ (λ Y → store-lift Σ ∋ Y ⦂ ⇑ᵗ A)
      (sym (toRename-wk-eq X)) (S-lift∋ X∈ refl))

StoreRename-wk-lift : ∀ {Δ} {Σ : TyStore Δ} {X A}
  → Σ ∋ X ⦂ A
  → store-lift Σ ∋ toRenameᵗ wk↪ᵗ X
      ⦂ renameᵗ (toRenameᵗ wk↪ᵗ) A
StoreRename-wk-lift X∈ = storeRename-wk-lift-at _ _ X∈

storeRename-wk-bind-at : ∀ {Δ} {Σ : TyStore Δ} (C : Ty Δ)
    (X : TyVar Δ) (A : Ty Δ)
  → Σ ∋ X ⦂ A
  → store-bind Σ C ∋ toRenameᵗ wk↪ᵗ X
      ⦂ renameᵗ (toRenameᵗ wk↪ᵗ) A
storeRename-wk-bind-at {Σ = Σ} C X A X∈ =
  subst≡ (λ B → store-bind Σ C ∋ toRenameᵗ wk↪ᵗ X ⦂ B)
    (sym (renameᵗ-wk-eq A))
    (subst≡ (λ Y → store-bind Σ C ∋ Y ⦂ ⇑ᵗ A)
      (sym (toRename-wk-eq X)) (S-bind∋ X∈ refl))

StoreRename-wk-bind : ∀ {Δ} {Σ : TyStore Δ} {C : Ty Δ}
    {X A}
  → Σ ∋ X ⦂ A
  → store-bind Σ C ∋ toRenameᵗ wk↪ᵗ X
      ⦂ renameᵗ (toRenameᵗ wk↪ᵗ) A
StoreRename-wk-bind X∈ = storeRename-wk-bind-at _ _ _ X∈

StoreTransport-lift : ∀ {Δ} {Σ Σ′ : TyStore Δ}
  → StoreTransport Σ Σ′
  → StoreTransport (store-lift Σ) (store-lift Σ′)
StoreTransport-lift hΣ (S-lift∋ X∈ eq) =
  S-lift∋ (hΣ X∈) eq

StoreTransport-bind : ∀ {Δ} {Σ Σ′ : TyStore Δ} {C : Ty Δ}
  → StoreTransport Σ Σ′
  → StoreTransport (store-bind Σ C) (store-bind Σ′ C)
StoreTransport-bind hΣ (Z∋ eq) = Z∋ eq
StoreTransport-bind hΣ (S-bind∋ X∈ eq) = S-bind∋ (hΣ X∈) eq

StoreTransport-lift-bind : ∀ {Δ} {Σ : TyStore Δ} {C : Ty Δ}
  → StoreTransport (store-lift Σ) (store-bind Σ C)
StoreTransport-lift-bind (S-lift∋ X∈ eq) = S-bind∋ X∈ eq

------------------------------------------------------------------------
-- Coercion validity under renaming and store transport
------------------------------------------------------------------------

⊢♯-subst-left : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {A A′ B}
    {c : μ ⊢ A ⇝ B}
  → (e : A ≡ A′) → Σ ⊢♯ c → Σ ⊢♯ subst-left-⇝ e c
⊢♯-subst-left refl c⊢ = c⊢

⊢♯-subst-right : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {A B B′}
    {c : μ ⊢ A ⇝ B}
  → (e : B ≡ B′) → Σ ⊢♯ c → Σ ⊢♯ subst-right-⇝ e c
⊢♯-subst-right refl c⊢ = c⊢

⊢♯-rename : ∀ {Δ Δ′} {rho : Δ ⇒ʳ Δ′}
    {Σ : TyStore Δ} {Σ′ : TyStore Δ′}
    {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B} {c : μ ⊢ A ⇝ B}
  → (eq : ∀ X → μ′ ‼ rho X ≡ μ ‼ X)
  → StoreRename rho Σ Σ′
  → Σ ⊢♯ c
  → Σ′ ⊢♯ rename⇝ {μ′ = μ′} rho eq c
⊢♯-rename eq hΣ (♯-id {a = ★}) = ♯-id
⊢♯-rename eq hΣ (♯-id {a = ‵ ι}) = ♯-id
⊢♯-rename eq hΣ (♯-id {a = ＇ X}) = ♯-id
⊢♯-rename {rho = rho} {μ = μ} {μ′ = μ′} eq hΣ (♯-↦ c⊢ d⊢) =
  ♯-↦ (⊢♯-rename {μ′ = flipᵐ μ′}
      (flip-rename-env {μ = μ} {μ′ = μ′} rho eq) hΣ c⊢)
    (⊢♯-rename eq hΣ d⊢)
⊢♯-rename {rho = rho} {μ′ = μ′} eq hΣ (♯-∀ c⊢) =
  ♯-∀ (⊢♯-rename {μ′ = extᵐ μ′} (extᵐ-rename rho eq)
    (StoreRename-ext hΣ) c⊢)
⊢♯-rename {rho = rho} eq hΣ (♯-! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ ⦃ Ans ⦄ c⊢) =
  ♯-! ⦃ renameGround rho Gᵍ ⦄ ⦃ rename∼★ rho eq G∼★ ⦄
    ⦃ renameNonStar rho Ans ⦄ (⊢♯-rename eq hΣ c⊢)
⊢♯-rename {rho = rho} eq hΣ (♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ ⦃ Bns ⦄ c⊢) =
  ♯-？ ⦃ renameGround rho Gᵍ ⦄ ⦃ rename★∼ rho eq ★∼G ⦄
    ⦃ renameNonStar rho Bns ⦄ (⊢♯-rename eq hΣ c⊢)
⊢♯-rename {rho = rho} {μ′ = μ′} eq hΣ (♯-ν̅ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c⊢) =
  ♯-ν̅ ⦃ renameNonVar (extᵗ rho) Anv ⦄ ⦃ rename-∈ᵗ (extᵗ rho) z∈A ⦄
    (⊢♯-subst-right (renameᵗ-shift rho B)
      (⊢♯-rename {μ′ = ν̅ᵐ μ′} (ν̅ᵐ-rename rho eq)
        (StoreRename-ext-bind hΣ) c⊢))
⊢♯-rename {rho = rho} {μ′ = μ′} eq hΣ
    (♯-ν {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ safe c⊢) =
  ♯-ν ⦃ renameNonVar (extᵗ rho) Bnv ⦄ ⦃ rename-∈ᵗ (extᵗ rho) z∈B ⦄
    (subst-left-gen-safe (renameᵗ-shift rho A)
      (renameGenSafe {μ′ = genᵐ μ′} (extᵗ rho) (genᵐ-rename rho eq) safe))
    (⊢♯-subst-left (renameᵗ-shift rho A)
      (⊢♯-rename {μ′ = genᵐ μ′} (genᵐ-rename rho eq)
        (StoreRename-ext hΣ) c⊢))
⊢♯-rename eq hΣ ♯-bot-elim = ♯-bot-elim
⊢♯-rename eq hΣ ♯-bot-intro = ♯-bot-intro
⊢♯-rename eq hΣ (♯-seal X∈) = ♯-seal (hΣ X∈)
⊢♯-rename eq hΣ (♯-unseal X∈) = ♯-unseal (hΣ X∈)

⊢♯-transport : ∀ {Δ} {Σ Σ′ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : μ ⊢ A ⇝ B}
  → StoreTransport Σ Σ′
  → Σ ⊢♯ c
  → Σ′ ⊢♯ c
⊢♯-transport hΣ ♯-id = ♯-id
⊢♯-transport hΣ (♯-↦ c⊢ d⊢) =
  ♯-↦ (⊢♯-transport hΣ c⊢) (⊢♯-transport hΣ d⊢)
⊢♯-transport hΣ (♯-∀ c⊢) =
  ♯-∀ (⊢♯-transport (StoreTransport-lift hΣ) c⊢)
⊢♯-transport hΣ (♯-! c⊢) = ♯-! (⊢♯-transport hΣ c⊢)
⊢♯-transport hΣ (♯-？ c⊢) = ♯-？ (⊢♯-transport hΣ c⊢)
⊢♯-transport hΣ (♯-ν̅ c⊢) =
  ♯-ν̅ (⊢♯-transport (StoreTransport-bind hΣ) c⊢)
⊢♯-transport hΣ (♯-ν safe c⊢) =
  ♯-ν safe (⊢♯-transport (StoreTransport-lift hΣ) c⊢)
⊢♯-transport hΣ ♯-bot-elim = ♯-bot-elim
⊢♯-transport hΣ ♯-bot-intro = ♯-bot-intro
⊢♯-transport hΣ (♯-seal X∈) = ♯-seal (hΣ X∈)
⊢♯-transport hΣ (♯-unseal X∈) = ♯-unseal (hΣ X∈)

------------------------------------------------------------------------
-- Renaming values and type application
------------------------------------------------------------------------

rename-star-injective : ∀ {Δ Δ′} (rho : Δ ⇒ʳ Δ′) {A : Ty Δ}
  → renameᵗ rho A ≡ ★
  → A ≡ ★
rename-star-injective rho {A = ＇ X} ()
rename-star-injective rho {A = ‵ ι} ()
rename-star-injective rho {A = ★} refl = refl
rename-star-injective rho {A = A ⇒ B} ()
rename-star-injective rho {A = `∀ A} ()

rename-occurs : ∀ {Δ Δ′} {X : TyVar Δ} {A : Ty Δ}
  → (rho : Δ ⇒ʳ Δ′)
  → X ∈ᵗ A
  → rho X ∈ᵗ renameᵗ rho A
rename-occurs rho var-∈ = var-∈
rename-occurs rho (∈-fun-left X∈A) = ∈-fun-left (rename-occurs rho X∈A)
rename-occurs {X = X} {A = A ⇒ B} rho (∈-fun-right X∉A X∈B)
    with occurs? (rho X) (renameᵗ rho A)
rename-occurs {X = X} {A = A ⇒ B} rho (∈-fun-right X∉A X∈B)
    | present rhoX∈A = ∈-fun-left rhoX∈A
rename-occurs {X = X} {A = A ⇒ B} rho (∈-fun-right X∉A X∈B)
    | absent rhoX∉A =
  ∈-fun-right rhoX∉A (rename-occurs rho X∈B)
rename-occurs rho (∈-all X∈A) = ∈-all (rename-occurs (extᵗ rho) X∈A)

renameᵗᵐ-preserves-Value : ∀ {Δ Δ′} (rho : Δ ↪ᵗ Δ′) {V}
  → Value V
  → Value (renameᵗᵐ rho V)
renameᵗᵐ-preserves-Value rho (ƛ N) = ƛ _
renameᵗᵐ-preserves-Value rho (Λ vV) =
  Λ (renameᵗᵐ-preserves-Value (keep rho) vV)
renameᵗᵐ-preserves-Value rho ($ κ) = $ κ
renameᵗᵐ-preserves-Value rho
    (vV 《 inj {μ = μ} {G = G} ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄
      ⦃ Gns = Gns ⦄ 》)
    =
  renameᵗᵐ-preserves-Value rho vV
    《 subst≡ Inert
      (cong (λ x → _! ⦃ Gᵍ′ ⦄ ⦃ G∼★′ ⦄ x ⦃ Gns′ ⦄)
        (sym (⌈idᵍ⌉-rename (toRenameᵗ rho) (renameEnv∼-preserves rho μ)
          Gᵍ)))
      (inj ⦃ Gᵍ = Gᵍ′ ⦄ ⦃ G∼★ = G∼★′ ⦄ ⦃ Gns = Gns′ ⦄) 》
  where
  Gᵍ′ = renameGround (toRenameᵗ rho) Gᵍ
  G∼★′ = rename∼★ (toRenameᵗ rho) (renameEnv∼-preserves rho μ) G∼★
  Gns′ = renameNonStar (toRenameᵗ rho) Gns
renameᵗᵐ-preserves-Value rho (vV 《 fun 》) =
  renameᵗᵐ-preserves-Value rho vV 《 fun 》
renameᵗᵐ-preserves-Value rho (vV 《 all 》) =
  renameᵗᵐ-preserves-Value rho vV 《 all 》
renameᵗᵐ-preserves-Value rho
    (vV 《 νᵥ {μ = μ} {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ A≠★ safe 》) =
  renameᵗᵐ-preserves-Value rho vV
    《 νᵥ ⦃ renameNonVar (extᵗ (toRenameᵗ rho)) Bnv ⦄
        ⦃ rename-∈ᵗ (extᵗ (toRenameᵗ rho)) z∈B ⦄
        (rename-≢★ (toRenameᵗ rho) A≠★)
      (subst-left-gen-safe (renameᵗ-shift (toRenameᵗ rho) A)
        (renameGenSafe (extᵗ (toRenameᵗ rho))
          (genᵐ-rename (toRenameᵗ rho) (renameEnv∼-preserves rho μ))
          safe)) 》
renameᵗᵐ-preserves-Value rho (vV 《 seal {μ = μ} {X = X} ⦃ m ⦄ 》) =
  renameᵗᵐ-preserves-Value rho vV
    《 seal ⦃ trans (renameEnv∼-preserves rho μ X) m ⦄ 》

renameCtx-shift : ∀ {Δ Δ′} (rho : Δ ⇒ʳ Δ′) Γ
  → renameCtx (extᵗ rho) (⇑ᶜ Γ) ≡ ⇑ᶜ (renameCtx rho Γ)
renameCtx-shift rho [] = refl
renameCtx-shift rho (A ∷ Γ) =
  cong₂ _∷_ (renameᵗ-shift rho A) (renameCtx-shift rho Γ)

renameCtx-wk-eq : ∀ {Δ} (Γ : TermCtx Δ)
  → renameCtx (toRenameᵗ wk↪ᵗ) Γ ≡ ⇑ᶜ Γ
renameCtx-wk-eq [] = refl
renameCtx-wk-eq (A ∷ Γ) =
  cong₂ _∷_ (renameᵗ-wk-eq A) (renameCtx-wk-eq Γ)

renameCtx-keep-shift : ∀ {Δ Δ′} (rho : Δ ↪ᵗ Δ′) Γ
  → renameCtx (toRenameᵗ (keep rho)) (⇑ᶜ Γ) ≡
    ⇑ᶜ (renameCtx (toRenameᵗ rho) Γ)
renameCtx-keep-shift rho [] = refl
renameCtx-keep-shift rho (A ∷ Γ) =
  cong₂ _∷_
    (trans (renameᵗ-cong (⇑ᵗ A) (toRename-keep-eq rho))
      (renameᵗ-shift (toRenameᵗ rho) A))
    (renameCtx-keep-shift rho Γ)

rename-openᵗ : ∀ {Δ Δ′} (rho : Δ ⇒ʳ Δ′)
    (B : Ty (suc Δ)) (A : Ty Δ)
  → renameᵗ rho (B [ A ]ᵗ) ≡
    renameᵗ (extᵗ rho) B [ renameᵗ rho A ]ᵗ
rename-openᵗ rho B A =
  trans (renameᵗ-subst rho (singleSubᵗ A) B)
    (trans (substᵗ-cong B env-eq)
      (sym (substᵗ-rename (singleSubᵗ (renameᵗ rho A))
        (extᵗ rho) B)))
  where
  env-eq : ∀ X
    → renameᵗ rho (singleSubᵗ A X) ≡
      singleSubᵗ (renameᵗ rho A) (extᵗ rho X)
  env-eq Fin.zero = refl
  env-eq (Fin.suc X) = refl

------------------------------------------------------------------------
-- Typing under type renaming and store replacement
------------------------------------------------------------------------

typing-renameᵗ : ∀ {Δ Δ′} {rho : Δ ↪ᵗ Δ′}
    {Σ : TyStore Δ} {Σ′ : TyStore Δ′} {Γ M A}
  → StoreRename (toRenameᵗ rho) Σ Σ′
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A
  → ⟨ Δ′ , Σ′ , renameCtx (toRenameᵗ rho) Γ ⟩
      ⊢ renameᵗᵐ rho M ⦂ renameᵗ (toRenameᵗ rho) A
typing-renameᵗ hΣ (⊢` x∈) = ⊢` (renameᵗ-∋ _ x∈)
typing-renameᵗ hΣ (⊢ƛ M⊢) = ⊢ƛ (typing-renameᵗ hΣ M⊢)
typing-renameᵗ hΣ (⊢· L⊢ M⊢) =
  ⊢· (typing-renameᵗ hΣ L⊢) (typing-renameᵗ hΣ M⊢)
typing-renameᵗ {rho = rho} {Σ′ = Σ′} {Γ = Γ} hΣ (⊢Λ vM M⊢) =
  ⊢Λ (renameᵗᵐ-preserves-Value (keep rho) vM) body⊢
  where
  renamed-body⊢ = typing-renameᵗ (StoreRename-keep hΣ) M⊢

  body-context⊢ =
    subst≡
      (λ Γ′ → ⟨ _ , store-lift Σ′ , Γ′ ⟩
        ⊢ renameᵗᵐ (keep rho) _ ⦂ _)
      (renameCtx-keep-shift rho Γ)
      renamed-body⊢

  body⊢ =
    subst≡ (λ T → _ ⊢ renameᵗᵐ (keep rho) _ ⦂ T)
      (renameᵗ-cong _ (toRename-keep-eq rho)) body-context⊢
typing-renameᵗ {rho = rho} hΣ
    (⊢ν {B = B} {C = C} {μ = μ} L⊢ c refl c⊢) =
  ⊢ν L⊢′ (renameᵐ⇝ (keep rho) c) (keep-shift rho B)
    (⊢♯-rename {μ′ = renameEnv∼ (keep rho) μ}
      (renameEnv∼-preserves (keep rho) μ)
      (StoreRename-keep-bind hΣ) c⊢)
  where
  L⊢′ =
    subst≡ (λ T → _ ⊢ _ ⦂ `∀ T)
      (sym (renameᵗ-cong C (toRename-keep-eq rho)))
      (typing-renameᵗ hΣ L⊢)
typing-renameᵗ {rho = skip rho} hΣ (⊢• V⊢ vV) = ⊢blame
typing-renameᵗ {rho = keep rho} hΣ (⊢• {C = C} V⊢ vV)
    with bindRen hΣ
... | bind-ren hΣ₀ =
  subst≡ (λ T → _ ⊢ _ ⦂ T)
    (sym (renameᵗ-cong C (toRename-keep-eq rho)))
    (⊢• (typing-renameᵗ hΣ₀ V⊢) (renameᵗᵐ-preserves-Value rho vV))
typing-renameᵗ {rho = rho} hΣ (⊢$ κ) =
  subst≡ (λ T → _ ⊢ _ ⦂ T)
    (constTy-renameᵗ (toRenameᵗ rho) κ) (⊢$ κ)
typing-renameᵗ hΣ (⊢⊕ addℕ L⊢ M⊢) =
  ⊢⊕ addℕ (typing-renameᵗ hΣ L⊢) (typing-renameᵗ hΣ M⊢)
typing-renameᵗ hΣ (⊢⊕ and𝔹 L⊢ M⊢) =
  ⊢⊕ and𝔹 (typing-renameᵗ hΣ L⊢) (typing-renameᵗ hΣ M⊢)
typing-renameᵗ {rho = rho} hΣ (⊢⟨⟩ {μ = μ} M⊢ c c⊢) =
  ⊢⟨⟩ (typing-renameᵗ hΣ M⊢) (renameᵐ⇝ rho c)
    (⊢♯-rename (renameEnv∼-preserves rho μ) hΣ c⊢)
typing-renameᵗ hΣ ⊢blame = ⊢blame

typing-shiftᵗ-lift : ∀ {Δ} {Σ : TyStore Δ} {Γ M A}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A
  → ⟨ suc Δ , store-lift Σ , ⇑ᶜ Γ ⟩ ⊢ ⇑ᵗᵐ M ⦂ ⇑ᵗ A
typing-shiftᵗ-lift {Σ = Σ} {Γ = Γ} {M = M} {A = A} M⊢ =
  subst≡
    (λ T → ⟨ _ , store-lift Σ , ⇑ᶜ Γ ⟩ ⊢ ⇑ᵗᵐ M ⦂ T)
    (renameᵗ-wk-eq A)
    (subst≡
      (λ Γ′ → ⟨ _ , store-lift Σ , Γ′ ⟩ ⊢ ⇑ᵗᵐ M ⦂ _)
      (renameCtx-wk-eq Γ) (typing-renameᵗ StoreRename-wk-lift M⊢))

typing-shiftᵗ-bind : ∀ {Δ} {Σ : TyStore Δ} {Γ M A} {C : Ty Δ}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A
  → ⟨ suc Δ , store-bind Σ C , ⇑ᶜ Γ ⟩ ⊢ ⇑ᵗᵐ M ⦂ ⇑ᵗ A
typing-shiftᵗ-bind {Σ = Σ} {Γ = Γ} {M = M} {A = A} {C = C} M⊢ =
  subst≡
    (λ T → ⟨ _ , store-bind Σ C , ⇑ᶜ Γ ⟩ ⊢ ⇑ᵗᵐ M ⦂ T)
    (renameᵗ-wk-eq A)
    (subst≡
      (λ Γ′ → ⟨ _ , store-bind Σ C , Γ′ ⟩ ⊢ ⇑ᵗᵐ M ⦂ _)
      (renameCtx-wk-eq Γ) (typing-renameᵗ StoreRename-wk-bind M⊢))

typing-store-transport : ∀ {Δ} {Σ Σ′ : TyStore Δ} {Γ M A}
  → StoreTransport Σ Σ′
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A
  → ⟨ Δ , Σ′ , Γ ⟩ ⊢ M ⦂ A
typing-store-transport hΣ (⊢` x∈) = ⊢` x∈
typing-store-transport hΣ (⊢ƛ M⊢) =
  ⊢ƛ (typing-store-transport hΣ M⊢)
typing-store-transport hΣ (⊢· L⊢ M⊢) =
  ⊢· (typing-store-transport hΣ L⊢)
    (typing-store-transport hΣ M⊢)
typing-store-transport hΣ (⊢Λ vM M⊢) =
  ⊢Λ vM (typing-store-transport (StoreTransport-lift hΣ) M⊢)
typing-store-transport hΣ (⊢ν L⊢ c eq c⊢) =
  ⊢ν (typing-store-transport hΣ L⊢) c eq
    (⊢♯-transport (StoreTransport-bind hΣ) c⊢)
typing-store-transport hΣ (⊢• V⊢ vV) with bindTransport hΣ
... | bind-tr hΣ₀ = ⊢• (typing-store-transport hΣ₀ V⊢) vV
typing-store-transport hΣ (⊢$ κ) = ⊢$ κ
typing-store-transport hΣ (⊢⊕ op L⊢ M⊢) =
  ⊢⊕ op (typing-store-transport hΣ L⊢)
    (typing-store-transport hΣ M⊢)
typing-store-transport hΣ (⊢⟨⟩ M⊢ c c⊢) =
  ⊢⟨⟩ (typing-store-transport hΣ M⊢) c (⊢♯-transport hΣ c⊢)
typing-store-transport hΣ ⊢blame = ⊢blame

typing-lift-to-bind : ∀ {Δ} {Σ : TyStore Δ} {Γ M A} {C : Ty Δ}
  → ⟨ suc Δ , store-lift Σ , Γ ⟩ ⊢ M ⦂ A
  → ⟨ suc Δ , store-bind Σ C , Γ ⟩ ⊢ M ⦂ A
typing-lift-to-bind = typing-store-transport StoreTransport-lift-bind
