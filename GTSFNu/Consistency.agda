module Consistency where

-- File Charter:
--   * Defines environment-indexed type consistency.
--   * Gives every universal type the ground representation `∀ X. ★`.
--   * Provides renaming and substitution for consistency evidence.
--   * Closes instantiation-bound consistency evidence at ★.
--   * Defines cross-free consistency evidence (`CrossFree`), the
--     hypothesis under which consistency yields a common lower bound
--     (`ImprecisionConsistency`, `ConsistencyProperties`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using
  (≤-refl; ≤-trans; +-mono-≤)
open import Data.Fin using (zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary using (no; yes)

open import Types

private
  variable
    Δ Δ′ : TyCtx

data Var∼ : Set where
  X∼X : Var∼
  X∼★ : Var∼
  ★∼X : Var∼
  ★∼X∼★ : Var∼
  -- seal-or-id (GTSF): seals `α♯`, `α♭` and `id` are allowed at the
  -- variable, tags are not; used only by coercions (`Coercion`)
  X♯ : Var∼

flipVar∼ : Var∼ → Var∼
flipVar∼ X∼X = X∼X
flipVar∼ X∼★ = ★∼X
flipVar∼ ★∼X = X∼★
flipVar∼ ★∼X∼★ = ★∼X∼★
flipVar∼ X♯ = X♯

flipVar∼-involutive : ∀ v → flipVar∼ (flipVar∼ v) ≡ v
flipVar∼-involutive X∼X = refl
flipVar∼-involutive X∼★ = refl
flipVar∼-involutive ★∼X = refl
flipVar∼-involutive ★∼X∼★ = refl
flipVar∼-involutive X♯ = refl

flipVar∼-to-X∼★ : ∀ {v}
  → flipVar∼ v ≡ X∼★
  → v ≡ ★∼X
flipVar∼-to-X∼★ {X∼X} ()
flipVar∼-to-X∼★ {X∼★} ()
flipVar∼-to-X∼★ {★∼X} refl = refl
flipVar∼-to-X∼★ {★∼X∼★} ()
flipVar∼-to-X∼★ {X♯} ()

flipVar∼-to-★∼X : ∀ {v}
  → flipVar∼ v ≡ ★∼X
  → v ≡ X∼★
flipVar∼-to-★∼X {X∼X} ()
flipVar∼-to-★∼X {X∼★} refl = refl
flipVar∼-to-★∼X {★∼X} ()
flipVar∼-to-★∼X {★∼X∼★} ()
flipVar∼-to-★∼X {X♯} ()

flipVar∼-to-★∼X∼★ : ∀ {v}
  → flipVar∼ v ≡ ★∼X∼★
  → v ≡ ★∼X∼★
flipVar∼-to-★∼X∼★ {X∼X} ()
flipVar∼-to-★∼X∼★ {X∼★} ()
flipVar∼-to-★∼X∼★ {★∼X} ()
flipVar∼-to-★∼X∼★ {★∼X∼★} refl = refl
flipVar∼-to-★∼X∼★ {X♯} ()

flipVar∼-to-X♯ : ∀ {v}
  → flipVar∼ v ≡ X♯
  → v ≡ X♯
flipVar∼-to-X♯ {X∼X} ()
flipVar∼-to-X♯ {X∼★} ()
flipVar∼-to-X♯ {★∼X} ()
flipVar∼-to-X♯ {★∼X∼★} ()
flipVar∼-to-X♯ {X♯} refl = refl

-- the mode of each type variable; a vector rather than a function, so
-- that equal environments are equal as data (no function extensionality)
Env∼ : TyCtx → Set
Env∼ Δ = Vec Var∼ Δ

infixl 9 _‼_

_‼_ : Env∼ Δ → TyVar Δ → Var∼
_‼_ = lookup

-- pointwise equality; a record, so that unification can recover the
-- environments from its type
record Env∼Eq {Δ} (μ ν : Env∼ Δ) : Set where
  constructor env∼-eq
  field
    pointwise : ∀ X → μ ‼ X ≡ ν ‼ X

open Env∼Eq public

idᶜ : ∀ {Δ} → Env∼ Δ
idᶜ {zero} = []
idᶜ {suc Δ} = ★∼X∼★ ∷ idᶜ

idᶜ-‼ : ∀ {Δ} (X : TyVar Δ) → idᶜ ‼ X ≡ ★∼X∼★
idᶜ-‼ zero = refl
idᶜ-‼ (suc X) = idᶜ-‼ X

idᶜ-≡ : ∀ {Δ Δ′} (X : TyVar Δ) (Y : TyVar Δ′) → idᶜ ‼ X ≡ idᶜ ‼ Y
idᶜ-≡ X Y = trans (idᶜ-‼ X) (sym (idᶜ-‼ Y))

extᵐ : Env∼ Δ → Env∼ (suc Δ)
extᵐ μ = X∼X ∷ μ

instᵐ : Env∼ Δ → Env∼ (suc Δ)
instᵐ μ = X∼★ ∷ μ

genᵐ : Env∼ Δ → Env∼ (suc Δ)
genᵐ μ = ★∼X ∷ μ

flipᵐ : Env∼ Δ → Env∼ Δ
flipᵐ [] = []
flipᵐ (v ∷ μ) = flipVar∼ v ∷ flipᵐ μ

flipᵐ-‼ : ∀ {Δ} (μ : Env∼ Δ) X → flipᵐ μ ‼ X ≡ flipVar∼ (μ ‼ X)
flipᵐ-‼ (v ∷ μ) zero = refl
flipᵐ-‼ (v ∷ μ) (suc X) = flipᵐ-‼ μ X

flipᵐ-‼⁻ : ∀ {Δ} (μ : Env∼ Δ) X {v}
  → flipᵐ μ ‼ X ≡ v
  → flipVar∼ (μ ‼ X) ≡ v
flipᵐ-‼⁻ μ X eq = trans (sym (flipᵐ-‼ μ X)) eq

flipEnv∼Eq : ∀ {Δ} {μ ν : Env∼ Δ}
  → Env∼Eq μ ν
  → Env∼Eq (flipᵐ μ) (flipᵐ ν)
pointwise (flipEnv∼Eq {μ = μ} {ν} eq) X =
  trans (flipᵐ-‼ μ X)
    (trans (cong flipVar∼ (pointwise eq X)) (sym (flipᵐ-‼ ν X)))

extEnv∼Eq : ∀ {Δ} {μ ν : Env∼ Δ}
  → Env∼Eq μ ν
  → Env∼Eq (extᵐ μ) (extᵐ ν)
pointwise (extEnv∼Eq eq) zero = refl
pointwise (extEnv∼Eq eq) (suc X) = pointwise eq X

instEnv∼Eq : ∀ {Δ} {μ ν : Env∼ Δ}
  → Env∼Eq μ ν
  → Env∼Eq (instᵐ μ) (instᵐ ν)
pointwise (instEnv∼Eq eq) zero = refl
pointwise (instEnv∼Eq eq) (suc X) = pointwise eq X

genEnv∼Eq : ∀ {Δ} {μ ν : Env∼ Δ}
  → Env∼Eq μ ν
  → Env∼Eq (genᵐ μ) (genᵐ ν)
pointwise (genEnv∼Eq eq) zero = refl
pointwise (genEnv∼Eq eq) (suc X) = pointwise eq X

----------------------------------------------------------------------
-- Consistency
----------------------------------------------------------------------

infix 4 _⊢_∼★ _⊢★∼_

data _⊢_∼★ {Δ : TyCtx} (μ : Env∼ Δ) : Ty Δ → Set where
  ⇒∼★ : μ ⊢ (★ ⇒ ★) ∼★
  ι∼★ : ∀ {ι} → μ ⊢ ‵ ι ∼★
  X∼★ᵍ : ∀ {X}
    → μ ‼ X ≡ X∼★
      ---------------
    → μ ⊢ ＇ X ∼★
  X∼★ᶜ : ∀ {X}
    → μ ‼ X ≡ ★∼X∼★
      ---------------
    → μ ⊢ ＇ X ∼★
  ∀∼★ : μ ⊢ (`∀ ★) ∼★

data _⊢★∼_ {Δ : TyCtx} (μ : Env∼ Δ) : Ty Δ → Set where
  ★∼⇒ : μ ⊢★∼ (★ ⇒ ★)
  ★∼ι : ∀ {ι} → μ ⊢★∼ ‵ ι
  ★∼Xᵍ : ∀ {X}
    → μ ‼ X ≡ ★∼X
      ---------------
    → μ ⊢★∼ ＇ X
  ★∼Xᶜ : ∀ {X}
    → μ ‼ X ≡ ★∼X∼★
      ---------------
    → μ ⊢★∼ ＇ X
  ★∼∀ : μ ⊢★∼ (`∀ ★)

data VarTo★ : Var∼ → Set where
  to★-dynamic : VarTo★ X∼★
  to★-cross : VarTo★ ★∼X∼★

data ★ToVar : Var∼ → Set where
  from★-dynamic : ★ToVar ★∼X
  from★-cross : ★ToVar ★∼X∼★

var-to★-gate : ∀ {Δ} {μ : Env∼ Δ} {X} {v}
  → μ ‼ X ≡ v
  → VarTo★ v
  → μ ⊢ ＇ X ∼★
var-to★-gate eq to★-dynamic = X∼★ᵍ eq
var-to★-gate eq to★-cross = X∼★ᶜ eq

★-to-var-gate : ∀ {Δ} {μ : Env∼ Δ} {X} {v}
  → μ ‼ X ≡ v
  → ★ToVar v
  → μ ⊢★∼ ＇ X
★-to-var-gate eq from★-dynamic = ★∼Xᵍ eq
★-to-var-gate eq from★-cross = ★∼Xᶜ eq

instance
  refl-instance : ∀ {A : Set} {x : A} → x ≡ x
  refl-instance = refl

  ∼★-⇒-instance : ∀ {Δ} {μ : Env∼ Δ}
    → μ ⊢ (★ ⇒ ★) ∼★
  ∼★-⇒-instance = ⇒∼★

  ∼★-ι-instance : ∀ {Δ} {μ : Env∼ Δ} {ι} → μ ⊢ ‵ ι ∼★
  ∼★-ι-instance = ι∼★

  to★-dynamic-instance : VarTo★ X∼★
  to★-dynamic-instance = to★-dynamic

  to★-cross-instance : VarTo★ ★∼X∼★
  to★-cross-instance = to★-cross

  ∼★-X-instance : ∀ {Δ} {μ : Env∼ Δ} {X}
    → ⦃ mode : VarTo★ (μ ‼ X) ⦄
    → μ ⊢ ＇ X ∼★
  ∼★-X-instance ⦃ mode ⦄ = var-to★-gate refl mode

  ∼★-∀-instance : ∀ {Δ} {μ : Env∼ Δ} → μ ⊢ (`∀ ★) ∼★
  ∼★-∀-instance = ∀∼★

  ★∼-⇒-instance : ∀ {Δ} {μ : Env∼ Δ} → μ ⊢★∼ (★ ⇒ ★)
  ★∼-⇒-instance = ★∼⇒

  ★∼-ι-instance : ∀ {Δ} {μ : Env∼ Δ} {ι} → μ ⊢★∼ ‵ ι
  ★∼-ι-instance = ★∼ι

  from★-dynamic-instance : ★ToVar ★∼X
  from★-dynamic-instance = from★-dynamic

  from★-cross-instance : ★ToVar ★∼X∼★
  from★-cross-instance = from★-cross

  ★∼-X-instance : ∀ {Δ} {μ : Env∼ Δ} {X}
    → ⦃ mode : ★ToVar (μ ‼ X) ⦄
    → μ ⊢★∼ ＇ X
  ★∼-X-instance ⦃ mode ⦄ = ★-to-var-gate refl mode

  ★∼-∀-instance : ∀ {Δ} {μ : Env∼ Δ} → μ ⊢★∼ (`∀ ★)
  ★∼-∀-instance = ★∼∀

infix 4 _⊢_∼_
infixr 7 _↦_
infix 8 _! ？_

data _⊢_∼_ {Δ : TyCtx} (μ : Env∼ Δ) :
    Ty Δ → Ty Δ → Set where

  id : ∀ {A}
    → Atom A
      ---------
    → μ ⊢ A ∼ A

  _↦_ : ∀ {A A′ B B′}
    → flipᵐ μ ⊢ A′ ∼ A
    → μ ⊢ B ∼ B′
      ---------------------------
    → μ ⊢ (A ⇒ B) ∼ (A′ ⇒ B′)

  ∀ᶜ_ : ∀ {A B}
    → extᵐ μ ⊢ A ∼ B
      -----------------------
    → μ ⊢ (`∀ A) ∼ (`∀ B)

  _! : ∀ {A G}
    → ⦃ Gᵍ : Ground G ⦄
    → ⦃ G∼★ : μ ⊢ G ∼★ ⦄
    → μ ⊢ A ∼ G
    → ⦃ Ans : NonStar A ⦄
      -----------
    → μ ⊢ A ∼ ★

  ？_ : ∀ {G B}
    → ⦃ Gᵍ : Ground G ⦄
    → ⦃ ★∼G : μ ⊢★∼ G ⦄
    → μ ⊢ G ∼ B
    → ⦃ Bns : NonStar B ⦄
      -----------
    → μ ⊢ ★ ∼ B

  inst_ : ∀ {A B}
    → ⦃ Anv : NonVar A ⦄
    → ⦃ z∈A : zero ∈ᵗ A ⦄
    → instᵐ μ ⊢ A ∼ ⇑ᵗ B
    → B ≢ ★
      ---------------------------
    → μ ⊢ (`∀ A) ∼ B

  gen_ : ∀ {A B}
    → ⦃ Bnv : NonVar B ⦄
    → ⦃ z∈B : zero ∈ᵗ B ⦄
    → genᵐ μ ⊢ ⇑ᵗ A ∼ B
    → A ≢ ★
      ---------------------------
    → μ ⊢ A ∼ (`∀ B)

  bot-elim :
      --------------------------------
    μ ⊢ (`∀ (＇ zero)) ∼ (`∀ ★)

  bot-intro :
      --------------------------------
    μ ⊢ (`∀ ★) ∼ (`∀ (＇ zero))

infix 4 _∼_

_∼_ : ∀ {Δ} → Ty Δ → Ty Δ → Set
A ∼ B = idᶜ ⊢ A ∼ B

idᵍ : ∀ {Δ} {G : Ty Δ} {μ : Env∼ Δ}
  → Ground G
  → μ ⊢ G ∼ G
idᵍ ★⇒★ = id ★ ↦ id ★
idᵍ (‵ ι) = id (‵ ι)
idᵍ (＇ X) = id (＇ X)
idᵍ ∀★ = ∀ᶜ (id ★)

ground≢★ : ∀ {Δ} {G : Ty Δ}
  → Ground G
  → G ≢ ★
ground≢★ ★⇒★ = λ ()
ground≢★ (‵ ι) = λ ()
ground≢★ (＇ X) = λ ()
ground≢★ ∀★ = λ ()

ground-nonstar : ∀ {Δ} {G : Ty Δ}
  → Ground G
  → NonStar G
ground-nonstar ★⇒★ = nonstar-⇒
ground-nonstar (‵ ι) = nonstar-ι
ground-nonstar (＇ X) = nonstar-X
ground-nonstar ∀★ = nonstar-∀

renameNonStar : ∀ {Δ Δ′} {A : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → NonStar A
  → NonStar (renameᵗ ρ A)
renameNonStar ρ nonstar-X = nonstar-X
renameNonStar ρ nonstar-ι = nonstar-ι
renameNonStar ρ nonstar-⇒ = nonstar-⇒
renameNonStar ρ nonstar-∀ = nonstar-∀

flip-∼★ : ∀ {Δ} {G : Ty Δ} {μ : Env∼ Δ}
  → μ ⊢ G ∼★
  → flipᵐ μ ⊢★∼ G
flip-∼★ ⇒∼★ = ★∼⇒
flip-∼★ ι∼★ = ★∼ι
flip-∼★ {μ = μ} (X∼★ᵍ eq) = ★∼Xᵍ (trans (flipᵐ-‼ μ _) (cong flipVar∼ eq))
flip-∼★ {μ = μ} (X∼★ᶜ eq) = ★∼Xᶜ (trans (flipᵐ-‼ μ _) (cong flipVar∼ eq))
flip-∼★ ∀∼★ = ★∼∀

flip-★∼ : ∀ {Δ} {G : Ty Δ} {μ : Env∼ Δ}
  → μ ⊢★∼ G
  → flipᵐ μ ⊢ G ∼★
flip-★∼ ★∼⇒ = ⇒∼★
flip-★∼ ★∼ι = ι∼★
flip-★∼ {μ = μ} (★∼Xᵍ eq) = X∼★ᵍ (trans (flipᵐ-‼ μ _) (cong flipVar∼ eq))
flip-★∼ {μ = μ} (★∼Xᶜ eq) = X∼★ᶜ (trans (flipᵐ-‼ μ _) (cong flipVar∼ eq))
flip-★∼ ★∼∀ = ∀∼★

transport-∼★ : ∀ {Δ} {μ ν : Env∼ Δ} {G : Ty Δ}
  → Env∼Eq μ ν
  → μ ⊢ G ∼★
  → ν ⊢ G ∼★
transport-∼★ eq ⇒∼★ = ⇒∼★
transport-∼★ eq ι∼★ = ι∼★
transport-∼★ eq (X∼★ᵍ mode) = X∼★ᵍ (trans (sym (pointwise eq _)) mode)
transport-∼★ eq (X∼★ᶜ mode) = X∼★ᶜ (trans (sym (pointwise eq _)) mode)
transport-∼★ eq ∀∼★ = ∀∼★

transport-★∼ : ∀ {Δ} {μ ν : Env∼ Δ} {G : Ty Δ}
  → Env∼Eq μ ν
  → μ ⊢★∼ G
  → ν ⊢★∼ G
transport-★∼ eq ★∼⇒ = ★∼⇒
transport-★∼ eq ★∼ι = ★∼ι
transport-★∼ eq (★∼Xᵍ mode) = ★∼Xᵍ (trans (sym (pointwise eq _)) mode)
transport-★∼ eq (★∼Xᶜ mode) = ★∼Xᶜ (trans (sym (pointwise eq _)) mode)
transport-★∼ eq ★∼∀ = ★∼∀

flip-extᵐ : ∀ {Δ} {μ : Env∼ Δ}
  → Env∼Eq (flipᵐ (extᵐ μ)) (extᵐ (flipᵐ μ))
pointwise flip-extᵐ zero = refl
pointwise flip-extᵐ (suc X) = refl

flip-instᵐ : ∀ {Δ} {μ : Env∼ Δ}
  → Env∼Eq (flipᵐ (instᵐ μ)) (genᵐ (flipᵐ μ))
pointwise flip-instᵐ zero = refl
pointwise flip-instᵐ (suc X) = refl

flip-genᵐ : ∀ {Δ} {μ : Env∼ Δ}
  → Env∼Eq (flipᵐ (genᵐ μ)) (instᵐ (flipᵐ μ))
pointwise flip-genᵐ zero = refl
pointwise flip-genᵐ (suc X) = refl

private

  flip-idᵐ : ∀ {Δ} → Env∼Eq (flipᵐ (idᶜ {Δ})) idᶜ
  pointwise flip-idᵐ X =
    trans (flipᵐ-‼ idᶜ X) (trans (cong flipVar∼ (idᶜ-‼ X)) (sym (idᶜ-‼ X)))

transport-env∼ : ∀ {Δ} {μ ν : Env∼ Δ} {A B : Ty Δ}
  → Env∼Eq μ ν
  → μ ⊢ A ∼ B
  → ν ⊢ A ∼ B
transport-env∼ eq (id a) = id a
transport-env∼ eq (c ↦ d) =
  transport-env∼ (flipEnv∼Eq eq) c ↦ transport-env∼ eq d
transport-env∼ eq (∀ᶜ c) =
  ∀ᶜ (transport-env∼ (extEnv∼Eq eq) c)
transport-env∼ eq (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ ⦄ ⦃ transport-∼★ eq G∼★ ⦄
    (transport-env∼ eq c) ⦃ Ans ⦄
transport-env∼ eq (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ ⦄ ⦃ transport-★∼ eq ★∼G ⦄
    (transport-env∼ eq c) ⦃ Bns ⦄
transport-env∼ eq (inst_ ⦃ Anv ⦄ ⦃ zero∈A ⦄ c B≢★) =
  inst_ ⦃ Anv ⦄ ⦃ zero∈A ⦄
    (transport-env∼ (instEnv∼Eq eq) c) B≢★
transport-env∼ eq (gen_ ⦃ Bnv ⦄ ⦃ zero∈B ⦄ c A≢★) =
  gen_ ⦃ Bnv ⦄ ⦃ zero∈B ⦄
    (transport-env∼ (genEnv∼Eq eq) c) A≢★
transport-env∼ eq bot-elim = bot-elim
transport-env∼ eq bot-intro = bot-intro

sym∼ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ}
  → μ ⊢ A ∼ B
  → flipᵐ μ ⊢ B ∼ A
sym∼ (id a) = id a
sym∼ (c ↦ d) = sym∼ c ↦ sym∼ d
sym∼ (∀ᶜ c) = ∀ᶜ (transport-env∼ flip-extᵐ (sym∼ c))
sym∼ (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  ？_ ⦃ Gᵍ ⦄ ⦃ flip-∼★ G∼★ ⦄ (sym∼ c) ⦃ Ans ⦄
sym∼ (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  _! ⦃ Gᵍ ⦄ ⦃ flip-★∼ ★∼G ⦄ (sym∼ c) ⦃ Bns ⦄
sym∼ (inst_ ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄ c B≢★) =
  gen_ ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄
    (transport-env∼ flip-instᵐ (sym∼ c)) B≢★
sym∼ (gen_ ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄ c A≢★) =
  inst_ ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄
    (transport-env∼ flip-genᵐ (sym∼ c)) A≢★
sym∼ bot-elim = bot-intro
sym∼ bot-intro = bot-elim

symᶜ : ∀ {Δ} {A B : Ty Δ} → A ∼ B → B ∼ A
symᶜ c = transport-env∼ flip-idᵐ (sym∼ c)



rename-∈ᵗ : ∀ {Δ Δ′} {X : TyVar Δ} {A : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → X ∈ᵗ A
  → ρ X ∈ᵗ renameᵗ ρ A
rename-∈ᵗ ρ var-∈ = var-∈
rename-∈ᵗ ρ (∈-fun-left X∈A) = ∈-fun-left (rename-∈ᵗ ρ X∈A)
rename-∈ᵗ {X = X} {A = A ⇒ B} ρ (∈-fun-right X∉A X∈B)
    with occurs? (ρ X) (renameᵗ ρ A)
rename-∈ᵗ {X = X} {A = A ⇒ B} ρ (∈-fun-right X∉A X∈B)
    | present ρX∈A = ∈-fun-left ρX∈A
rename-∈ᵗ {X = X} {A = A ⇒ B} ρ (∈-fun-right X∉A X∈B)
    | absent ρX∉A =
  ∈-fun-right ρX∉A (rename-∈ᵗ ρ X∈B)
rename-∈ᵗ ρ (∈-all X∈A) = ∈-all (rename-∈ᵗ (extᵗ ρ) X∈A)

rename-≢★ : ∀ {Δ Δ′} {A : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → A ≢ ★
  → renameᵗ ρ A ≢ ★
rename-≢★ {A = ＇ X} ρ A≢★ ()
rename-≢★ {A = ‵ ι} ρ A≢★ ()
rename-≢★ {A = ★} ρ A≢★ refl = A≢★ refl
rename-≢★ {A = A ⇒ B} ρ A≢★ ()
rename-≢★ {A = `∀ A} ρ A≢★ ()

extᵐ-rename : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → ∀ X → extᵐ μ′ ‼ (extᵗ ρ X) ≡ extᵐ μ ‼ X
extᵐ-rename ρ eq zero = refl
extᵐ-rename ρ eq (suc X) = eq X

instᵐ-rename : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → ∀ X → instᵐ μ′ ‼ (extᵗ ρ X) ≡ instᵐ μ ‼ X
instᵐ-rename ρ eq zero = refl
instᵐ-rename ρ eq (suc X) = eq X

genᵐ-rename : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → ∀ X → genᵐ μ′ ‼ (extᵗ ρ X) ≡ genᵐ μ ‼ X
genᵐ-rename ρ eq zero = refl
genᵐ-rename ρ eq (suc X) = eq X

subst-left-∼ : ∀ {Δ} {μ : Env∼ Δ} {A A′ B : Ty Δ}
  → A ≡ A′
  → μ ⊢ A ∼ B
  → μ ⊢ A′ ∼ B
subst-left-∼ refl c = c

subst-right-∼ : ∀ {Δ} {μ : Env∼ Δ} {A B B′ : Ty Δ}
  → B ≡ B′
  → μ ⊢ A ∼ B
  → μ ⊢ A ∼ B′
subst-right-∼ refl c = c

renameGround : ∀ {Δ Δ′} {G : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → Ground G
  → Ground (renameᵗ ρ G)
renameGround ρ ★⇒★ = ★⇒★
renameGround ρ (‵ ι) = ‵ ι
renameGround ρ (＇ X) = ＇ (ρ X)
renameGround ρ ∀★ = ∀★

rename∼★ : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    {G : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → μ ⊢ G ∼★
  → μ′ ⊢ renameᵗ ρ G ∼★
rename∼★ ρ eq ⇒∼★ = ⇒∼★
rename∼★ ρ eq ι∼★ = ι∼★
rename∼★ ρ eq (X∼★ᵍ {X = X} eq-X) =
  X∼★ᵍ (trans (eq X) eq-X)
rename∼★ ρ eq (X∼★ᶜ {X = X} eq-X) =
  X∼★ᶜ (trans (eq X) eq-X)
rename∼★ ρ eq ∀∼★ = ∀∼★

rename★∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    {G : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → μ ⊢★∼ G
  → μ′ ⊢★∼ renameᵗ ρ G
rename★∼ ρ eq ★∼⇒ = ★∼⇒
rename★∼ ρ eq ★∼ι = ★∼ι
rename★∼ ρ eq (★∼Xᵍ {X = X} eq-X) =
  ★∼Xᵍ (trans (eq X) eq-X)
rename★∼ ρ eq (★∼Xᶜ {X = X} eq-X) =
  ★∼Xᶜ (trans (eq X) eq-X)
rename★∼ ρ eq ★∼∀ = ★∼∀

flip-rename-env : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → ∀ X → flipᵐ μ′ ‼ (ρ X) ≡ flipᵐ μ ‼ X
flip-rename-env {μ = μ} {μ′} ρ eq X =
  trans (flipᵐ-‼ μ′ (ρ X))
    (trans (cong flipVar∼ (eq X)) (sym (flipᵐ-‼ μ X)))

rename∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → μ ⊢ A ∼ B
  → μ′ ⊢ renameᵗ ρ A ∼ renameᵗ ρ B
rename∼ ρ eq (id ★) = id ★
rename∼ ρ eq (id (‵ ι)) = id (‵ ι)
rename∼ ρ eq (id (＇ X)) = id (＇ (ρ X))
rename∼ {μ = μ} {μ′ = μ′} ρ eq (A∼A′ ↦ B∼B′) =
  rename∼ {μ = flipᵐ μ} {μ′ = flipᵐ μ′} ρ
    (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) A∼A′ ↦
  rename∼ {μ = μ} {μ′ = μ′} ρ eq B∼B′
rename∼ ρ eq (∀ᶜ A∼B) =
  ∀ᶜ (rename∼ (extᵗ ρ) (extᵐ-rename ρ eq) A∼B)
rename∼ {μ = μ} {μ′ = μ′} ρ eq
    (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ renameGround ρ Gᵍ ⦄ ⦃ rename∼★ ρ eq G∼★ ⦄
    (rename∼ ρ eq c) ⦃ renameNonStar ρ Ans ⦄
rename∼ {μ = μ} {μ′ = μ′} ρ eq
    (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ rename★∼ ρ eq ★∼G ⦄
    (rename∼ ρ eq c) ⦃ renameNonStar ρ Bns ⦄
rename∼ ρ eq
    (inst_ {B = B} ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄ A∼B B≢★) =
  inst_ ⦃ renameNonVar (extᵗ ρ) A-nonvar ⦄
    ⦃ rename-∈ᵗ (extᵗ ρ) zero∈A ⦄
    (subst-right-∼ (renameᵗ-shift ρ B)
      (rename∼ (extᵗ ρ) (instᵐ-rename ρ eq) A∼B))
    (rename-≢★ ρ B≢★)
rename∼ ρ eq
    (gen_ {A = A} ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄ A∼B A≢★) =
  gen_ ⦃ renameNonVar (extᵗ ρ) B-nonvar ⦄
    ⦃ rename-∈ᵗ (extᵗ ρ) zero∈B ⦄
    (subst-left-∼ (renameᵗ-shift ρ A)
      (rename∼ (extᵗ ρ) (genᵐ-rename ρ eq) A∼B))
    (rename-≢★ ρ A≢★)
rename∼ ρ eq bot-elim = bot-elim
rename∼ ρ eq bot-intro = bot-intro

renameᶜ : ∀ {Δ Δ′} {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → A ∼ B
  → renameᵗ ρ A ∼ renameᵗ ρ B
renameᶜ ρ c = rename∼ ρ (λ X → idᶜ-≡ (ρ X) X) c

renameEnvᶜ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → ν ‼ (ρ X) ≡ μ ‼ X)
  → μ ⊢ A ∼ B
  → ν ⊢ renameᵗ ρ A ∼ renameᵗ ρ B
renameEnvᶜ = rename∼

------------------------------------------------------------------------
-- Order-preserving renaming of environment-indexed consistency
------------------------------------------------------------------------

infix 4 _↪ᵗ_

data _↪ᵗ_ : TyCtx → TyCtx → Set where
  empty : zero ↪ᵗ zero
  keep : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → suc Δ ↪ᵗ suc Δ′
  skip : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Δ ↪ᵗ suc Δ′

toRenameᵗ : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Δ ⇒ʳ Δ′
toRenameᵗ empty ()
toRenameᵗ (keep ρ) zero = zero
toRenameᵗ (keep ρ) (suc X) = suc (toRenameᵗ ρ X)
toRenameᵗ (skip ρ) X = suc (toRenameᵗ ρ X)

id↪ᵗ : ∀ {Δ} → Δ ↪ᵗ Δ
id↪ᵗ {zero} = empty
id↪ᵗ {suc Δ} = keep id↪ᵗ

wk↪ᵗ : ∀ {Δ} → Δ ↪ᵗ suc Δ
wk↪ᵗ = skip id↪ᵗ

-- the embedding of the empty context
ε↪ᵗ : ∀ {Δ} → zero ↪ᵗ Δ
ε↪ᵗ {zero} = empty
ε↪ᵗ {suc Δ} = skip ε↪ᵗ

infixr 9 _∘↪_

_∘↪_ : ∀ {Δ₁ Δ₂ Δ₃}
  → Δ₂ ↪ᵗ Δ₃
  → Δ₁ ↪ᵗ Δ₂
  → Δ₁ ↪ᵗ Δ₃
π ∘↪ empty = π
(skip π) ∘↪ η = skip (π ∘↪ η)
(keep π) ∘↪ (keep η) = keep (π ∘↪ η)
(keep π) ∘↪ (skip η) = skip (π ∘↪ η)

toRenameᵗ-∘ : ∀ {Δ₁ Δ₂ Δ₃}
  → (π : Δ₂ ↪ᵗ Δ₃)
  → (η : Δ₁ ↪ᵗ Δ₂)
  → ∀ X
  → toRenameᵗ (π ∘↪ η) X ≡ toRenameᵗ π (toRenameᵗ η X)
toRenameᵗ-∘ π empty ()
toRenameᵗ-∘ (skip π) (keep η) X =
  cong suc (toRenameᵗ-∘ π (keep η) X)
toRenameᵗ-∘ (skip π) (skip η) X =
  cong suc (toRenameᵗ-∘ π (skip η) X)
toRenameᵗ-∘ (keep π) (keep η) zero = refl
toRenameᵗ-∘ (keep π) (keep η) (suc X) =
  cong suc (toRenameᵗ-∘ π η X)
toRenameᵗ-∘ (keep π) (skip η) X =
  cong suc (toRenameᵗ-∘ π η X)

renameEnv∼ : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → Env∼ Δ → Env∼ Δ′
renameEnv∼ empty μ = []
renameEnv∼ (keep ρ) (v ∷ μ) = v ∷ renameEnv∼ ρ μ
renameEnv∼ (skip ρ) μ = X∼X ∷ renameEnv∼ ρ μ

renameEnv∼-preserves : ∀ {Δ Δ′} (ρ : Δ ↪ᵗ Δ′) (μ : Env∼ Δ)
  → ∀ X → renameEnv∼ ρ μ ‼ toRenameᵗ ρ X ≡ μ ‼ X
renameEnv∼-preserves (keep ρ) (v ∷ μ) zero = refl
renameEnv∼-preserves (keep ρ) (v ∷ μ) (suc X) =
  renameEnv∼-preserves ρ μ X
renameEnv∼-preserves (skip ρ) μ X = renameEnv∼-preserves ρ μ X

renameᵐᶜ : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (ρ : Δ ↪ᵗ Δ′)
  → μ ⊢ A ∼ B
  → renameEnv∼ ρ μ ⊢ renameᵗ (toRenameᵗ ρ) A ∼
      renameᵗ (toRenameᵗ ρ) B
renameᵐᶜ {μ = μ} ρ c = rename∼ (toRenameᵗ ρ)
  (renameEnv∼-preserves ρ μ) c

↑ᶜ_ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ}
  → μ ⊢ A ∼ B
  → renameEnv∼ wk↪ᵗ μ
      ⊢ renameᵗ (toRenameᵗ wk↪ᵗ) A
      ∼ renameᵗ (toRenameᵗ wk↪ᵗ) B
↑ᶜ c = renameᵐᶜ wk↪ᵗ c

refl∼ : ∀ {Δ} {μ : Env∼ Δ} (A : Ty Δ) → μ ⊢ A ∼ A
refl∼ (＇ X) = id (＇ X)
refl∼ (‵ ι) = id (‵ ι)
refl∼ ★ = id ★
refl∼ (A ⇒ B) = refl∼ A ↦ refl∼ B
refl∼ (`∀ A) = ∀ᶜ (refl∼ A)

------------------------------------------------------------------------
-- Mode-restricted consistency with ★
------------------------------------------------------------------------

mutual
  data To★OK {Δ : TyCtx} (μ : Env∼ Δ) : Ty Δ → Set where
    to★-X∼★ : ∀ {X}
      → μ ‼ X ≡ X∼★
      → To★OK μ (＇ X)
    to★-★∼X∼★ : ∀ {X}
      → μ ‼ X ≡ ★∼X∼★
      → To★OK μ (＇ X)
    to★-ι : ∀ {ι} → To★OK μ (‵ ι)
    to★-★ : To★OK μ ★
    to★-⇒ : ∀ {A B}
      → From★OK (flipᵐ μ) A
      → To★OK μ B
      → To★OK μ (A ⇒ B)
    to★-∀ : ∀ {A}
      → To★OK (extᵐ μ) A
      → To★OK μ (`∀ A)

  data From★OK {Δ : TyCtx} (μ : Env∼ Δ) : Ty Δ → Set where
    from★-★∼X : ∀ {X}
      → μ ‼ X ≡ ★∼X
      → From★OK μ (＇ X)
    from★-★∼X∼★ : ∀ {X}
      → μ ‼ X ≡ ★∼X∼★
      → From★OK μ (＇ X)
    from★-ι : ∀ {ι} → From★OK μ (‵ ι)
    from★-★ : From★OK μ ★
    from★-⇒ : ∀ {A B}
      → To★OK (flipᵐ μ) A
      → From★OK μ B
      → From★OK μ (A ⇒ B)
    from★-∀ : ∀ {A}
      → From★OK (extᵐ μ) A
      → From★OK μ (`∀ A)

mutual
  total-to-★ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
    → To★OK μ A
    → μ ⊢ A ∼ ★
  total-to-★ (to★-X∼★ eq) =
    _! ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ⦃ nonstar-X ⦄
  total-to-★ (to★-★∼X∼★ eq) =
    _! ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ⦃ nonstar-X ⦄
  total-to-★ to★-ι =
    _! ⦃ Gᵍ = ‵ _ ⦄ (id (‵ _)) ⦃ nonstar-ι ⦄
  total-to-★ to★-★ = id ★
  total-to-★ (to★-⇒ A-ok B-ok) =
    _! ⦃ Gᵍ = ★⇒★ ⦄ (total-from-★ A-ok ↦ total-to-★ B-ok)
      ⦃ nonstar-⇒ ⦄
  total-to-★ (to★-∀ A-ok) =
    _! ⦃ Gᵍ = ∀★ ⦄ (∀ᶜ (total-to-★ A-ok)) ⦃ nonstar-∀ ⦄

  total-from-★ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
    → From★OK μ A
    → μ ⊢ ★ ∼ A
  total-from-★ (from★-★∼X eq) =
    ？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ⦃ nonstar-X ⦄
  total-from-★ (from★-★∼X∼★ eq) =
    ？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ⦃ nonstar-X ⦄
  total-from-★ from★-ι =
    ？_ ⦃ Gᵍ = ‵ _ ⦄ (id (‵ _)) ⦃ nonstar-ι ⦄
  total-from-★ from★-★ = id ★
  total-from-★ (from★-⇒ A-ok B-ok) =
    ？_ ⦃ Gᵍ = ★⇒★ ⦄ (total-to-★ A-ok ↦ total-from-★ B-ok)
      ⦃ nonstar-⇒ ⦄
  total-from-★ (from★-∀ A-ok) =
    ？_ ⦃ Gᵍ = ∀★ ⦄
      (∀ᶜ (total-from-★ A-ok)) ⦃ nonstar-∀ ⦄

record SubstEnv∼ {Δ Δ′ : TyCtx}
    (μ : Env∼ Δ) (ν : Env∼ Δ′) (σ : Δ ⇒ˢ Δ′) : Set where
  constructor subst-env∼
  field
    self : ∀ X → ν ⊢ σ X ∼ σ X
    to-★ : ∀ X → μ ‼ X ≡ X∼★ → ν ⊢ σ X ∼ ★
    from-★ : ∀ X → μ ‼ X ≡ ★∼X → ν ⊢ ★ ∼ σ X
    cross-to-★ : ∀ X → μ ‼ X ≡ ★∼X∼★ → ν ⊢ σ X ∼ ★
    cross-from-★ : ∀ X → μ ‼ X ≡ ★∼X∼★ → ν ⊢ ★ ∼ σ X

open SubstEnv∼


ext-SubstEnv∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′}
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ (extᵐ μ) (extᵐ ν) (extsᵗ σ)
ext-SubstEnv∼
    (subst-env∼ self to-★ from-★ cross-to-★ cross-from-★) =
  subst-env∼ self′ to-★′ from-★′ cross-to-★′ cross-from-★′
  where
  self′ : ∀ X → extᵐ _ ⊢ extsᵗ _ X ∼ extsᵗ _ X
  self′ zero = id (＇ zero)
  self′ (suc X) = rename∼ suc (λ Y → refl) (self X)

  to-★′ : ∀ X
    → extᵐ _ ‼ X ≡ X∼★
    → extᵐ _ ⊢ extsᵗ _ X ∼ ★
  to-★′ zero ()
  to-★′ (suc X) eq = rename∼ suc (λ Y → refl) (to-★ X eq)

  from-★′ : ∀ X
    → extᵐ _ ‼ X ≡ ★∼X
    → extᵐ _ ⊢ ★ ∼ extsᵗ _ X
  from-★′ zero ()
  from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (from-★ X eq)

  cross-to-★′ : ∀ X
    → extᵐ _ ‼ X ≡ ★∼X∼★
    → extᵐ _ ⊢ extsᵗ _ X ∼ ★
  cross-to-★′ zero ()
  cross-to-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-to-★ X eq)

  cross-from-★′ : ∀ X
    → extᵐ _ ‼ X ≡ ★∼X∼★
    → extᵐ _ ⊢ ★ ∼ extsᵗ _ X
  cross-from-★′ zero ()
  cross-from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-from-★ X eq)

inst-SubstEnv∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′}
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ (instᵐ μ) (instᵐ ν) (extsᵗ σ)
inst-SubstEnv∼ {ν = ν}
    (subst-env∼ self to-★ from-★ cross-to-★ cross-from-★) =
  subst-env∼ self′ to-★′ from-★′ cross-to-★′ cross-from-★′
  where
  self′ : ∀ X → instᵐ _ ⊢ extsᵗ _ X ∼ extsᵗ _ X
  self′ zero = id (＇ zero)
  self′ (suc X) = rename∼ suc (λ Y → refl) (self X)

  to-★′ : ∀ X
    → instᵐ _ ‼ X ≡ X∼★
    → instᵐ _ ⊢ extsᵗ _ X ∼ ★
  to-★′ zero eq =
    _! ⦃ G∼★ = X∼★ᵍ refl ⦄ (id (＇ zero))
  to-★′ (suc X) eq = rename∼ suc (λ Y → refl) (to-★ X eq)

  from-★′ : ∀ X
    → instᵐ _ ‼ X ≡ ★∼X
    → instᵐ _ ⊢ ★ ∼ extsᵗ _ X
  from-★′ zero ()
  from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (from-★ X eq)

  cross-to-★′ : ∀ X
    → instᵐ _ ‼ X ≡ ★∼X∼★
    → instᵐ _ ⊢ extsᵗ _ X ∼ ★
  cross-to-★′ zero ()
  cross-to-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-to-★ X eq)

  cross-from-★′ : ∀ X
    → instᵐ _ ‼ X ≡ ★∼X∼★
    → instᵐ _ ⊢ ★ ∼ extsᵗ _ X
  cross-from-★′ zero ()
  cross-from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-from-★ X eq)

gen-SubstEnv∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′}
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ (genᵐ μ) (genᵐ ν) (extsᵗ σ)
gen-SubstEnv∼ {ν = ν}
    (subst-env∼ self to-★ from-★ cross-to-★ cross-from-★) =
  subst-env∼ self′ to-★′ from-★′ cross-to-★′ cross-from-★′
  where
  self′ : ∀ X → genᵐ _ ⊢ extsᵗ _ X ∼ extsᵗ _ X
  self′ zero = id (＇ zero)
  self′ (suc X) = rename∼ suc (λ Y → refl) (self X)

  to-★′ : ∀ X
    → genᵐ _ ‼ X ≡ X∼★
    → genᵐ _ ⊢ extsᵗ _ X ∼ ★
  to-★′ zero ()
  to-★′ (suc X) eq = rename∼ suc (λ Y → refl) (to-★ X eq)

  from-★′ : ∀ X
    → genᵐ _ ‼ X ≡ ★∼X
    → genᵐ _ ⊢ ★ ∼ extsᵗ _ X
  from-★′ zero eq =
    ？_ ⦃ ★∼G = ★∼Xᵍ refl ⦄ (id (＇ zero))
  from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (from-★ X eq)

  cross-to-★′ : ∀ X
    → genᵐ _ ‼ X ≡ ★∼X∼★
    → genᵐ _ ⊢ extsᵗ _ X ∼ ★
  cross-to-★′ zero ()
  cross-to-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-to-★ X eq)

  cross-from-★′ : ∀ X
    → genᵐ _ ‼ X ≡ ★∼X∼★
    → genᵐ _ ⊢ ★ ∼ extsᵗ _ X
  cross-from-★′ zero ()
  cross-from-★′ (suc X) eq =
    rename∼ suc (λ Y → refl) (cross-from-★ X eq)

flip-SubstEnv∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′}
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ (flipᵐ μ) (flipᵐ ν) σ
flip-SubstEnv∼ {μ = μ} {ν = ν} {σ = σ}
    (subst-env∼ self to-★ from-★ cross-to-★ cross-from-★) =
  subst-env∼ self′ to-★′ from-★′ cross-to-★′ cross-from-★′
  where
  self′ : ∀ X → flipᵐ ν ⊢ σ X ∼ σ X
  self′ X = sym∼ (self X)

  to-★′ : ∀ X
    → flipᵐ μ ‼ X ≡ X∼★
    → flipᵐ ν ⊢ σ X ∼ ★
  to-★′ X eq = sym∼ (from-★ X (flipVar∼-to-X∼★
      (flipᵐ-‼⁻ μ X eq)))

  from-★′ : ∀ X
    → flipᵐ μ ‼ X ≡ ★∼X
    → flipᵐ ν ⊢ ★ ∼ σ X
  from-★′ X eq = sym∼ (to-★ X (flipVar∼-to-★∼X
      (flipᵐ-‼⁻ μ X eq)))

  cross-to-★′ : ∀ X
    → flipᵐ μ ‼ X ≡ ★∼X∼★
    → flipᵐ ν ⊢ σ X ∼ ★
  cross-to-★′ X eq =
    sym∼ (cross-from-★ X (flipVar∼-to-★∼X∼★
      (flipᵐ-‼⁻ μ X eq)))

  cross-from-★′ : ∀ X
    → flipᵐ μ ‼ X ≡ ★∼X∼★
    → flipᵐ ν ⊢ ★ ∼ σ X
  cross-from-★′ X eq =
    sym∼ (cross-to-★ X (flipVar∼-to-★∼X∼★
      (flipᵐ-‼⁻ μ X eq)))

subst-∈ᵗ : ∀ {Δ Δ′} {σ : Δ ⇒ˢ Δ′} {X : TyVar Δ}
    {Y : TyVar Δ′} {A : Ty Δ}
  → X ∈ᵗ A
  → Y ∈ᵗ σ X
  → Y ∈ᵗ substᵗ σ A
subst-∈ᵗ var-∈ Y∈σX = Y∈σX
subst-∈ᵗ (∈-fun-left X∈A) Y∈σX =
  ∈-fun-left (subst-∈ᵗ X∈A Y∈σX)
subst-∈ᵗ {σ = σ} {Y = Y} {A = A ⇒ B}
    (∈-fun-right X∉A X∈B) Y∈σX
    with occurs? Y (substᵗ σ A)
subst-∈ᵗ {σ = σ} {Y = Y} {A = A ⇒ B}
    (∈-fun-right X∉A X∈B) Y∈σX
    | present Y∈A = ∈-fun-left Y∈A
subst-∈ᵗ {σ = σ} {Y = Y} {A = A ⇒ B}
    (∈-fun-right X∉A X∈B) Y∈σX
    | absent Y∉A =
  ∈-fun-right Y∉A (subst-∈ᵗ X∈B Y∈σX)
subst-∈ᵗ {σ = σ} (∈-all X∈A) Y∈σX =
  ∈-all (subst-∈ᵗ {σ = extsᵗ σ} X∈A (rename-∈ᵗ suc Y∈σX))


tag-source-nonvar-⇒ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
  → μ ⊢ A ∼ (★ ⇒ ★)
  → NonStar A
  → NonVar A
tag-source-nonvar-⇒ (c ↦ d) Ans = nonvar-fun
tag-source-nonvar-⇒
    (？_ ⦃ g ⦄ c ⦃ Gns ⦄) Ans =
  ⊥-elim (nonStar≢★ Ans refl)
tag-source-nonvar-⇒ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) Ans =
  nonvar-all

tag-source-nonvar-ι : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {ι}
  → μ ⊢ A ∼ (‵ ι)
  → NonStar A
  → NonVar A
tag-source-nonvar-ι (id (‵ ι)) Ans = nonvar-base
tag-source-nonvar-ι
    (？_ ⦃ g ⦄ c ⦃ Gns ⦄) Ans =
  ⊥-elim (nonStar≢★ Ans refl)
tag-source-nonvar-ι (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) Ans =
  nonvar-all

tag-source-nonvar-∀ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
  → μ ⊢ A ∼ (`∀ ★)
  → NonStar A
  → NonVar A
tag-source-nonvar-∀ (∀ᶜ c) Ans = nonvar-all
tag-source-nonvar-∀ (？_ ⦃ g ⦄ c ⦃ Gns ⦄) Ans =
  ⊥-elim (nonStar≢★ Ans refl)
tag-source-nonvar-∀ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) Ans =
  nonvar-all
tag-source-nonvar-∀ bot-elim Ans = nonvar-all

untag-target-nonvar-⇒ : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ}
  → μ ⊢ (★ ⇒ ★) ∼ B
  → NonStar B
  → NonVar B
untag-target-nonvar-⇒ (c ↦ d) Bns = nonvar-fun
untag-target-nonvar-⇒
    (_! ⦃ g ⦄ c ⦃ Gns ⦄) Bns =
  ⊥-elim (nonStar≢★ Bns refl)
untag-target-nonvar-⇒ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) Bns =
  nonvar-all

untag-target-nonvar-ι : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ} {ι}
  → μ ⊢ (‵ ι) ∼ B
  → NonStar B
  → NonVar B
untag-target-nonvar-ι (id (‵ ι)) Bns = nonvar-base
untag-target-nonvar-ι
    (_! ⦃ g ⦄ c ⦃ Gns ⦄) Bns =
  ⊥-elim (nonStar≢★ Bns refl)
untag-target-nonvar-ι (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) Bns =
  nonvar-all

untag-target-nonvar-∀ : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ}
  → μ ⊢ (`∀ ★) ∼ B
  → NonStar B
  → NonVar B
untag-target-nonvar-∀ (∀ᶜ c) Bns = nonvar-all
untag-target-nonvar-∀ (_! ⦃ g ⦄ c ⦃ Gns ⦄) Bns =
  ⊥-elim (nonStar≢★ Bns refl)
untag-target-nonvar-∀ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) Bns =
  nonvar-all
untag-target-nonvar-∀ bot-intro Bns = nonvar-all

nonvar-occurs-nonstar : ∀ {Δ} {X : TyVar Δ} {A : Ty Δ}
  → NonVar A
  → X ∈ᵗ A
  → NonStar A
nonvar-occurs-nonstar nonvar-base ()
nonvar-occurs-nonstar nonvar-star ()
nonvar-occurs-nonstar nonvar-fun X∈A = nonstar-⇒
nonvar-occurs-nonstar nonvar-all X∈A = nonstar-∀

nonstar-nonvar-to-var-impossible : ∀ {Δ} {μ : Env∼ Δ}
    {A : Ty Δ} {X}
  → μ ⊢ A ∼ ＇ X
  → NonVar A
  → NonStar A
  → ⊥
nonstar-nonvar-to-var-impossible (id (＇ X)) () Ans
nonstar-nonvar-to-var-impossible (？_ c ⦃ Bns ⦄) nonvar-star ()
nonstar-nonvar-to-var-impossible
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) nonvar-all Ans =
  nonstar-nonvar-to-var-impossible c Anv
    (nonvar-occurs-nonstar Anv z∈A)

var-to-nonstar-nonvar-impossible : ∀ {Δ} {μ : Env∼ Δ}
    {B : Ty Δ} {X}
  → μ ⊢ ＇ X ∼ B
  → NonVar B
  → NonStar B
  → ⊥
var-to-nonstar-nonvar-impossible (id (＇ X)) () Bns
var-to-nonstar-nonvar-impossible (_! c ⦃ Ans ⦄) nonvar-star ()
var-to-nonstar-nonvar-impossible
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) nonvar-all Bns =
  var-to-nonstar-nonvar-impossible c Bnv
    (nonvar-occurs-nonstar Bnv z∈B)

subst-to-star-var : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → SubstEnv∼ μ ν σ
  → μ ⊢ A ∼ ＇ X
  → μ ‼ X ≡ X∼★
  → NonStar A
  → ν ⊢ substᵗ σ A ∼ ★
subst-to-star-var s (id (＇ X)) eq Ans = to-★ s X eq
subst-to-star-var s (？_ c ⦃ Bns ⦄) eq ()
subst-to-star-var s c@(inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)

subst-cross-to-star-var : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → SubstEnv∼ μ ν σ
  → μ ⊢ A ∼ ＇ X
  → μ ‼ X ≡ ★∼X∼★
  → NonStar A
  → ν ⊢ substᵗ σ A ∼ ★
subst-cross-to-star-var s (id (＇ X)) eq Ans = cross-to-★ s X eq
subst-cross-to-star-var s (？_ c ⦃ Bns ⦄) eq ()
subst-cross-to-star-var
    s c@(inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)

subst-from-star-var : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → SubstEnv∼ μ ν σ
  → μ ⊢ ＇ X ∼ B
  → μ ‼ X ≡ ★∼X
  → NonStar B
  → ν ⊢ ★ ∼ substᵗ σ B
subst-from-star-var s (id (＇ X)) eq Bns = from-★ s X eq
subst-from-star-var s (_! c ⦃ Ans ⦄) eq ()
subst-from-star-var s c@(gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)

subst-cross-from-star-var : ∀ {Δ Δ′} {μ : Env∼ Δ}
    {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → SubstEnv∼ μ ν σ
  → μ ⊢ ＇ X ∼ B
  → μ ‼ X ≡ ★∼X∼★
  → NonStar B
  → ν ⊢ ★ ∼ substᵗ σ B
subst-cross-from-star-var s (id (＇ X)) eq Bns =
  cross-from-★ s X eq
subst-cross-from-star-var s (_! c ⦃ Ans ⦄) eq ()
subst-cross-from-star-var
    s c@(gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)


subst-nonvar-nonstar : ∀ {Δ Δ′} {A : Ty Δ}
  → (σ : Δ ⇒ˢ Δ′)
  → NonVar A
  → NonStar A
  → NonStar (substᵗ σ A)
subst-nonvar-nonstar σ nonvar-base Ans = nonstar-ι
subst-nonvar-nonstar σ nonvar-star ()
subst-nonvar-nonstar σ nonvar-fun Ans = nonstar-⇒
subst-nonvar-nonstar σ nonvar-all Ans = nonstar-∀

inst-to-var-occurs-impossible : ∀ {Δ} {μ : Env∼ Δ}
    {A : Ty (suc Δ)} {X}
  → instᵐ μ ⊢ A ∼ ＇ X
  → instᵐ μ ‼ X ≡ X∼★
  → NonVar A
  → X ∈ᵗ A
  → ⊥
inst-to-var-occurs-impossible (id (＇ X)) eq () X∈A
inst-to-var-occurs-impossible
    (？_ ⦃ g ⦄ c ⦃ Bns ⦄) eq nonvar-star ()
inst-to-var-occurs-impossible
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) eq nonvar-all (∈-all X∈A) =
  inst-to-var-occurs-impossible c eq Anv X∈A

gen-from-var-occurs-impossible : ∀ {Δ} {μ : Env∼ Δ}
    {B : Ty (suc Δ)} {X}
  → genᵐ μ ⊢ ＇ X ∼ B
  → genᵐ μ ‼ X ≡ ★∼X
  → NonVar B
  → X ∈ᵗ B
  → ⊥
gen-from-var-occurs-impossible (id (＇ X)) eq () X∈B
gen-from-var-occurs-impossible (_! ⦃ g ⦄ c ⦃ Ans ⦄) eq nonvar-star ()
gen-from-var-occurs-impossible
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) eq nonvar-all (∈-all X∈B) =
  gen-from-var-occurs-impossible c eq Bnv X∈B

factor-inst-star : ∀ {Δ} {μ : Env∼ Δ} {A : Ty (suc Δ)}
  → (c : instᵐ μ ⊢ A ∼ ★)
  → NonVar A
  → zero ∈ᵗ A
  → μ ⊢ (`∀ A) ∼ ★
factor-inst-star (id ★) Anv ()
factor-inst-star (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ★⇒★ ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-inst-star (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ‵ ι ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-inst-star
    (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  ⊥-elim (inst-to-var-occurs-impossible c eq Anv z∈A)
factor-inst-star
    (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᶜ () ⦄ c ⦃ Ans ⦄)
    Anv z∈A
factor-inst-star
    (_! ⦃ Gᵍ = ＇ suc X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  _! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star
    (_! ⦃ Gᵍ = ＇ suc X ⦄
        ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  _! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ∀★ ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-inst-star (？_ ⦃ g ⦄ c ⦃ Bns ⦄) Anv ()
factor-inst-star
    (inst_ ⦃ Anv′ ⦄ ⦃ z∈A′ ⦄ c ★≢★) Anv z∈A =
  ⊥-elim (★≢★ refl)

factor-gen-star : ∀ {Δ} {μ : Env∼ Δ} {B : Ty (suc Δ)}
  → (c : genᵐ μ ⊢ ★ ∼ B)
  → NonVar B
  → zero ∈ᵗ B
  → μ ⊢ ★ ∼ (`∀ B)
factor-gen-star (id ★) Bnv ()
factor-gen-star (_! ⦃ g ⦄ c ⦃ () ⦄) Bnv z∈B
factor-gen-star (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ★⇒★ ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-gen-star (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ‵ ι ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-gen-star
    (？_ ⦃ Gᵍ = ＇ zero ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ⊥-elim (gen-from-var-occurs-impossible c eq Bnv z∈B)
factor-gen-star
    (？_ ⦃ Gᵍ = ＇ zero ⦄
        ⦃ ★∼G = ★∼Xᶜ () ⦄ c ⦃ Bns ⦄)
    Bnv z∈B
factor-gen-star
    (？_ ⦃ Gᵍ = ＇ suc X ⦄
        ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star
    (？_ ⦃ Gᵍ = ＇ suc X ⦄
        ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ∀★ ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ()))
    ⦃ nonstar-∀ ⦄
factor-gen-star (gen_ ⦃ Bnv′ ⦄ ⦃ z∈B′ ⦄ c ★≢★) Bnv z∈B =
  ⊥-elim (★≢★ refl)

subst∼ : ∀ {Δ Δ′} {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A B : Ty Δ}
  → SubstEnv∼ μ ν σ
  → μ ⊢ A ∼ B
  → ν ⊢ substᵗ σ A ∼ substᵗ σ B
subst∼ s (id ★) = id ★
subst∼ s (id (‵ ι)) = id (‵ ι)
subst∼ s (id (＇ X)) = self s X
subst∼ s (c ↦ d) = subst∼ (flip-SubstEnv∼ s) c ↦ subst∼ s d
subst∼ s (∀ᶜ c) = ∀ᶜ (subst∼ (ext-SubstEnv∼ s) c)
subst∼ {σ = σ} s (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ★⇒★ ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (tag-source-nonvar-⇒ c Ans) Ans ⦄
subst∼ {σ = σ} s (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ‵ ι ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (tag-source-nonvar-ι c Ans) Ans ⦄
subst∼ s
    (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄) =
  subst-to-star-var s c eq Ans
subst∼ s
    (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄) =
  subst-cross-to-star-var s c eq Ans
subst∼ {σ = σ} s (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ∀★ ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (tag-source-nonvar-∀ c Ans) Ans ⦄
subst∼ {σ = σ} s (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ★⇒★ ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (untag-target-nonvar-⇒ c Bns) Bns ⦄
subst∼ {σ = σ} s (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ‵ ι ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (untag-target-nonvar-ι c Bns) Bns ⦄
subst∼ s
    (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄) =
  subst-from-star-var s c eq Bns
subst∼ s
    (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄) =
  subst-cross-from-star-var s c eq Bns
subst∼ {σ = σ} s (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ∀★ ⦄ (subst∼ s c)
    ⦃ subst-nonvar-nonstar σ (untag-target-nonvar-∀ c Bns) Bns ⦄
subst∼ {σ = σ} s
    (inst_ {B = B} ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄ c B≢★)
    with substᵗ σ B ≟Ty ★
subst∼ {σ = σ} s
    (inst_ {B = B} ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄ c B≢★)
    | no Bσ≢★ =
  inst_ ⦃ substNonVar (extsᵗ σ) A-nonvar ⦄
    ⦃ subst-∈ᵗ zero∈A var-∈ ⦄
    (subst-right-∼ (substᵗ-shift σ B)
      (subst∼ (inst-SubstEnv∼ s) c)) Bσ≢★
subst∼ {σ = σ} s
    (inst_ {B = B} ⦃ A-nonvar ⦄ ⦃ zero∈A ⦄ c B≢★)
    | yes Bσ≡★ =
    subst-right-∼ (sym Bσ≡★)
      (factor-inst-star
        (subst-right-∼
          (trans (substᵗ-shift σ B) (cong (renameᵗ suc) Bσ≡★))
          (subst∼ (inst-SubstEnv∼ s) c))
        (substNonVar (extsᵗ σ) A-nonvar)
        (subst-∈ᵗ zero∈A var-∈))
subst∼ {σ = σ} s
    (gen_ {A = A} ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄ c A≢★)
    with substᵗ σ A ≟Ty ★
subst∼ {σ = σ} s
    (gen_ {A = A} ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄ c A≢★)
    | no Aσ≢★ =
  gen_ ⦃ substNonVar (extsᵗ σ) B-nonvar ⦄
    ⦃ subst-∈ᵗ zero∈B var-∈ ⦄
    (subst-left-∼ (substᵗ-shift σ A)
      (subst∼ (gen-SubstEnv∼ s) c)) Aσ≢★
subst∼ {σ = σ} s
    (gen_ {A = A} ⦃ B-nonvar ⦄ ⦃ zero∈B ⦄ c A≢★)
    | yes Aσ≡★ =
    subst-left-∼ (sym Aσ≡★)
      (factor-gen-star
        (subst-left-∼
          (trans (substᵗ-shift σ A) (cong (renameᵗ suc) Aσ≡★))
          (subst∼ (gen-SubstEnv∼ s) c))
        (substNonVar (extsᵗ σ) B-nonvar)
        (subst-∈ᵗ zero∈B var-∈))
subst∼ s bot-elim = bot-elim
subst∼ s bot-intro = bot-intro

factor-inst-starᶜ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty (suc Δ)}
  → instᵐ μ ⊢ A ∼ ★
  → NonVar A
  → zero ∈ᵗ A
  → μ ⊢ (`∀ A) ∼ ★
factor-inst-starᶜ = factor-inst-star

factor-gen-starᶜ : ∀ {Δ} {μ : Env∼ Δ} {B : Ty (suc Δ)}
  → genᵐ μ ⊢ ★ ∼ B
  → NonVar B
  → zero ∈ᵗ B
  → μ ⊢ ★ ∼ (`∀ B)
factor-gen-starᶜ = factor-gen-star


close-inst-self : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → μ ⊢ singleSubᵗ ★ X ∼ singleSubᵗ ★ X
close-inst-self X = refl∼ (singleSubᵗ ★ X)

close-inst-to-★ : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → instᵐ μ ‼ X ≡ X∼★
  → μ ⊢ singleSubᵗ ★ X ∼ ★
close-inst-to-★ zero eq = id ★
close-inst-to-★ {μ = μ} (suc X) eq =
  _! ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

close-inst-from-★ : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → instᵐ μ ‼ X ≡ ★∼X
  → μ ⊢ ★ ∼ singleSubᵗ ★ X
close-inst-from-★ zero ()
close-inst-from-★ {μ = μ} (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

close-inst-cross-to-★ : ∀ {Δ} {μ : Env∼ Δ}
    (X : TyVar (suc Δ))
  → instᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ singleSubᵗ ★ X ∼ ★
close-inst-cross-to-★ zero ()
close-inst-cross-to-★ {μ = μ} (suc X) eq =
  _! ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

close-inst-cross-from-★ : ∀ {Δ} {μ : Env∼ Δ}
    (X : TyVar (suc Δ))
  → instᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ ★ ∼ singleSubᵗ ★ X
close-inst-cross-from-★ zero ()
close-inst-cross-from-★ {μ = μ} (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

close-inst-env : ∀ {Δ} {μ : Env∼ Δ}
  → SubstEnv∼ (instᵐ μ) μ (singleSubᵗ ★)
close-inst-env = subst-env∼ close-inst-self close-inst-to-★
  close-inst-from-★ close-inst-cross-to-★ close-inst-cross-from-★

close-instᶜ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
  → instᵐ μ ⊢ A ∼ ⇑ᵗ B
  → μ ⊢ A [ ★ ]ᵗ ∼ B
syntax close-instᶜ c = c [ ★/0 ]ᶜ

close-instᶜ {B = B} c =
  subst-right-∼ (shift-openᵗ B ★) (subst∼ close-inst-env c)


close-gen-self : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → μ ⊢ singleSubᵗ ★ X ∼ singleSubᵗ ★ X
close-gen-self X = refl∼ (singleSubᵗ ★ X)

close-gen-to-★ : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → genᵐ μ ‼ X ≡ X∼★
  → μ ⊢ singleSubᵗ ★ X ∼ ★
close-gen-to-★ zero ()
close-gen-to-★ {μ = μ} (suc X) eq =
  _! ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

close-gen-from-★ : ∀ {Δ} {μ : Env∼ Δ} (X : TyVar (suc Δ))
  → genᵐ μ ‼ X ≡ ★∼X
  → μ ⊢ ★ ∼ singleSubᵗ ★ X
close-gen-from-★ zero eq = id ★
close-gen-from-★ {μ = μ} (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

close-gen-cross-to-★ : ∀ {Δ} {μ : Env∼ Δ}
    (X : TyVar (suc Δ))
  → genᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ singleSubᵗ ★ X ∼ ★
close-gen-cross-to-★ zero ()
close-gen-cross-to-★ {μ = μ} (suc X) eq =
  _! ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

close-gen-cross-from-★ : ∀ {Δ} {μ : Env∼ Δ}
    (X : TyVar (suc Δ))
  → genᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ ★ ∼ singleSubᵗ ★ X
close-gen-cross-from-★ zero ()
close-gen-cross-from-★ {μ = μ} (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

close-genᶜ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
  → genᵐ μ ⊢ ⇑ᵗ A ∼ B
  → μ ⊢ A ∼ B [ ★ ]ᵗ
close-genᶜ {A = A} c =
  subst-left-∼ (shift-openᵗ A ★)
    (subst∼
      (subst-env∼ close-gen-self close-gen-to-★ close-gen-from-★
        close-gen-cross-to-★ close-gen-cross-from-★)
      c)


open-self : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
    (X : TyVar (suc Δ))
  → μ ⊢ singleSubᵗ C X ∼ singleSubᵗ C X
open-self C X = refl∼ (singleSubᵗ C X)

open-to-★ : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
    (X : TyVar (suc Δ))
  → extᵐ μ ‼ X ≡ X∼★
  → μ ⊢ singleSubᵗ C X ∼ ★
open-to-★ C zero ()
open-to-★ {μ = μ} C (suc X) eq =
  _! ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

open-from-★ : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
    (X : TyVar (suc Δ))
  → extᵐ μ ‼ X ≡ ★∼X
  → μ ⊢ ★ ∼ singleSubᵗ C X
open-from-★ C zero ()
open-from-★ {μ = μ} C (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ X))
    ⦃ nonstar-X ⦄

open-cross-to-★ : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
    (X : TyVar (suc Δ))
  → extᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ singleSubᵗ C X ∼ ★
open-cross-to-★ C zero ()
open-cross-to-★ {μ = μ} C (suc X) eq =
  _! ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

open-cross-from-★ : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
    (X : TyVar (suc Δ))
  → extᵐ μ ‼ X ≡ ★∼X∼★
  → μ ⊢ ★ ∼ singleSubᵗ C X
open-cross-from-★ C zero ()
open-cross-from-★ {μ = μ} C (suc X) eq =
  ？_ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ X)) ⦃ nonstar-X ⦄

open-env : ∀ {Δ} {μ : Env∼ Δ} (C : Ty Δ)
  → SubstEnv∼ (extᵐ μ) μ (singleSubᵗ C)
open-env {μ = μ} C =
  subst-env∼ (open-self C) (open-to-★ {μ = μ} C)
    (open-from-★ C) (open-cross-to-★ C) (open-cross-from-★ C)

infixl 8 _[_]ᶜ
_[_]ᶜ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty (suc Δ)}
  → extᵐ μ ⊢ A ∼ B
  → (C : Ty Δ)
  → μ ⊢ A [ C ]ᵗ ∼ B [ C ]ᵗ
c [ C ]ᶜ = subst∼ (open-env C) c

------------------------------------------------------------------------
-- Cross-free consistency evidence: no `★∼X∼★` variable gates a cast
------------------------------------------------------------------------

data CrossFree∼★ : ∀ {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    → μ ⊢ G ∼★ → Set where
  cf-⇒∼★ : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree∼★ (⇒∼★ {μ = μ})
  cf-ι∼★ : ∀ {Δ} {μ : Env∼ Δ} {ι}
    → CrossFree∼★ (ι∼★ {μ = μ} {ι = ι})
  cf-X∼★ᵍ : ∀ {Δ} {μ : Env∼ Δ} {X} {eq : μ ‼ X ≡ X∼★}
    → CrossFree∼★ (X∼★ᵍ {μ = μ} {X = X} eq)
  cf-∀∼★ : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree∼★ (∀∼★ {μ = μ})

data CrossFree★∼ : ∀ {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    → μ ⊢★∼ G → Set where
  cf-★∼⇒ : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree★∼ (★∼⇒ {μ = μ})
  cf-★∼ι : ∀ {Δ} {μ : Env∼ Δ} {ι}
    → CrossFree★∼ (★∼ι {μ = μ} {ι = ι})
  cf-★∼Xᵍ : ∀ {Δ} {μ : Env∼ Δ} {X} {eq : μ ‼ X ≡ ★∼X}
    → CrossFree★∼ (★∼Xᵍ {μ = μ} {X = X} eq)
  cf-★∼∀ : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree★∼ (★∼∀ {μ = μ})

data CrossFree : ∀ {Δ : TyCtx} {μ : Env∼ Δ} {A B : Ty Δ}
    → μ ⊢ A ∼ B → Set where
  cf-id : ∀ {Δ} {μ : Env∼ Δ} {A} {a : Atom A}
    → CrossFree (id {μ = μ} a)
  cf-↦ : ∀ {Δ} {μ : Env∼ Δ} {A A′ B B′}
      {c : flipᵐ μ ⊢ A′ ∼ A} {d : μ ⊢ B ∼ B′}
    → CrossFree c
    → CrossFree d
    → CrossFree (c ↦ d)
  cf-∀ᶜ : ∀ {Δ} {μ : Env∼ Δ} {A B}
      {c : extᵐ μ ⊢ A ∼ B}
    → CrossFree c
    → CrossFree (∀ᶜ c)
  cf-! : ∀ {Δ} {μ : Env∼ Δ} {A G}
      {g : Ground G} {G∼★ : μ ⊢ G ∼★}
      {c : μ ⊢ A ∼ G} {Ans : NonStar A}
    → CrossFree∼★ G∼★
    → CrossFree c
    → CrossFree (_! ⦃ g ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄)
  cf-？ : ∀ {Δ} {μ : Env∼ Δ} {G B}
      {g : Ground G} {★∼G : μ ⊢★∼ G}
      {c : μ ⊢ G ∼ B} {Bns : NonStar B}
    → CrossFree★∼ ★∼G
    → CrossFree c
    → CrossFree (？_ ⦃ g ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄)
  cf-inst : ∀ {Δ} {μ : Env∼ Δ} {A B}
      {Anv : NonVar A} {z∈A : zero ∈ᵗ A}
      {c : instᵐ μ ⊢ A ∼ ⇑ᵗ B} {B≢★ : B ≢ ★}
    → CrossFree c
    → CrossFree (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
  cf-gen : ∀ {Δ} {μ : Env∼ Δ} {A B}
      {Bnv : NonVar B} {z∈B : zero ∈ᵗ B}
      {c : genᵐ μ ⊢ ⇑ᵗ A ∼ B} {A≢★ : A ≢ ★}
    → CrossFree c
    → CrossFree (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
  cf-bot-elim : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree (bot-elim {μ = μ})
  cf-bot-intro : ∀ {Δ} {μ : Env∼ Δ}
    → CrossFree (bot-intro {μ = μ})
