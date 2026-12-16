module proof.TypeSafety.Progress where

-- File Charter:
--   * Proves progress for closed, well-typed GTSFNu terms.
--   * Supplies the canonical forms and cast classifications used by the
--     proof, for coercions (`to-ground⇝`, `from-ground⇝`) and for
--     consistency evidence (`to-ground`, `from-ground`).
--   * Depends on CastTerms typing and the store-changing Reduction relation.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (Bool)
open import Data.List using ([])
open import Data.Nat using (zero; suc)
import Data.Fin as Fin
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; cong; refl; sym; trans)
open import Relation.Nullary using (yes; no)
open import Data.Product using (Σ-syntax; ∃-syntax; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Types
open import TyStore
open import TermCtx using (TermCtx)
open import Consistency
open import Coercion
open import Primitives
open import CastTerms
open import Reduction

------------------------------------------------------------------------
-- Progress and canonical views
------------------------------------------------------------------------

data Progress {Δ : TyCtx} {Σ : TyStore Δ} (M : Term Δ) : Set where
  done : Value M → Progress {Σ = Σ} M
  step : ∀ {Δ′} {χ : StoreChange Δ Δ′} {N : Term Δ′}
    → M —→[ χ ] N
    → Progress {Σ = Σ} M
  crash : M ≡ blame → Progress {Σ = Σ} M

data FunView {Δ : TyCtx} (V : Term Δ) : Set where
  fv-ƛ : ∀ {N} → V ≡ ƛ N → FunView V
  fv-⇒ : ∀ {μ : Env∼ Δ} {W} {A A′ B B′ : Ty Δ}
      {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Value W
    → V ≡ W ⟨ c ↦ d ⟩
    → FunView V

data AllView {Δ : TyCtx} (C : Ty (suc Δ)) (V : Term Δ) : Set where
  av-Λ : ∀ {W} → Value W → V ≡ Λ W → AllView C V
  av-∀ : ∀ {μ : Env∼ Δ} {W} {A : Ty (suc Δ)}
      {c : extᵐ μ ⊢ A ⇝ C}
    → Value W → V ≡ W ⟨ ∀ᶜ c ⟩ → AllView C V
  av-ν : ∀ {μ : Env∼ Δ} {W} {A : Ty Δ}
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ C}
      ⦃ Cnv : NonVar C ⦄ ⦃ z∈C : 0 ∈ᵗ C ⦄
    → Value W
    → (A≢★ : A ≢ ★)
    → V ≡ W ⟨ (νᶜ c) A≢★ ⟩
    → AllView C V

data NatView {Δ : TyCtx} (V : Term Δ) : Set where
  nv-const : ∀ {n} → V ≡ $ (κℕ n) → NatView V

data BoolView {Δ : TyCtx} (V : Term Δ) : Set where
  bv-const : ∀ {b : Bool} → V ≡ $ (κ𝔹 b) → BoolView V

data StarView {Δ : TyCtx} (V : Term Δ) : Set where
  sv-tag : ∀ {μ : Env∼ Δ} {W G} {Gᵍ : Ground G}
      ⦃ G∼★ : μ ⊢ G ∼★ ⦄ ⦃ Gns : NonStar G ⦄
    → Value W
    → V ≡ W ⟨ _! ⦃ Gᵍ ⦄ ⌈ idᵍ {μ = μ} Gᵍ ⌉ ⟩
    → StarView V

data SealView {Δ : TyCtx} (Σ : TyStore Δ) (X : TyVar Δ)
    (V : Term Δ) : Set where
  sv-seal : ∀ {μ : Env∼ Δ} {W R} ⦃ m : μ ‼ X ≡ X♯ ⦄
    → Σ ∋ X ⦂ R
    → Value W
    → V ≡ W ⟨ _♯_ {μ = μ} X R ⦃ m ⦄ ⟩
    → SealView Σ X V

lookup-unique : ∀ {Δ} {Σ : TyStore Δ} {X A B}
  → Σ ∋ X ⦂ A
  → Σ ∋ X ⦂ B
  → A ≡ B
lookup-unique (Z∋ eq) (Z∋ eq′) = trans eq (sym eq′)
lookup-unique (S-lift∋ X∈ eq) (S-lift∋ X∈′ eq′) =
  trans eq (trans (cong ⇑ᵗ (lookup-unique X∈ X∈′)) (sym eq′))
lookup-unique (S-bind∋ X∈ eq) (S-bind∋ X∈′ eq′) =
  trans eq (trans (cong ⇑ᵗ (lookup-unique X∈ X∈′)) (sym eq′))

------------------------------------------------------------------------
-- Canonical forms
------------------------------------------------------------------------

canonical-⇒ : ∀ {Δ} {Σ : TyStore Δ} {V : Term Δ} {A B : Ty Δ}
  → Value V
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ (A ⇒ B)
  → FunView V
canonical-⇒ (ƛ N) (⊢ƛ V⊢) = fv-ƛ refl
canonical-⇒ (Λ vV) ()
canonical-⇒ ($ (κℕ n)) ()
canonical-⇒ ($ (κ𝔹 b)) ()
canonical-⇒ (vW 《 inj 》) ()
canonical-⇒ (vW 《 fun 》) (⊢⟨⟩ W⊢ c c⊢) = fv-⇒ vW refl
canonical-⇒ (vW 《 all 》) ()
canonical-⇒ (vW 《 νᵥ A≠★ safe 》) ()
canonical-⇒ (vW 《 seal 》) ()

canonical-∀ : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ}
    {V : Term Δ} {A : Ty (suc Δ)}
  → Value V
  → ⟨ Δ , Σ , Γ ⟩ ⊢ V ⦂ `∀ A
  → AllView A V
canonical-∀ (ƛ N) ()
canonical-∀ (Λ vV) (⊢Λ _ V⊢) = av-Λ vV refl
canonical-∀ ($ (κℕ n)) ()
canonical-∀ ($ (κ𝔹 b)) ()
canonical-∀ (vW 《 inj 》) ()
canonical-∀ (vW 《 fun 》) ()
canonical-∀ (vW 《 all 》) (⊢⟨⟩ W⊢ c c⊢) = av-∀ vW refl
canonical-∀ (vW 《 νᵥ A≠★ safe 》) (⊢⟨⟩ W⊢ c c⊢) = av-ν vW A≠★ refl
canonical-∀ (vW 《 seal 》) ()

canonical-ℕ : ∀ {Δ} {Σ : TyStore Δ} {V : Term Δ}
  → Value V
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ ‵ `ℕ
  → NatView V
canonical-ℕ (ƛ N) ()
canonical-ℕ (Λ vV) ()
canonical-ℕ ($ (κℕ n)) (⊢$ (κℕ .n)) = nv-const refl
canonical-ℕ ($ (κ𝔹 b)) ()
canonical-ℕ (vW 《 inj 》) ()
canonical-ℕ (vW 《 fun 》) ()
canonical-ℕ (vW 《 all 》) ()
canonical-ℕ (vW 《 νᵥ A≠★ safe 》) ()
canonical-ℕ (vW 《 seal 》) ()

canonical-𝔹 : ∀ {Δ} {Σ : TyStore Δ} {V : Term Δ}
  → Value V
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ ‵ `𝔹
  → BoolView V
canonical-𝔹 (ƛ N) ()
canonical-𝔹 (Λ vV) ()
canonical-𝔹 ($ (κℕ n)) ()
canonical-𝔹 ($ (κ𝔹 b)) (⊢$ (κ𝔹 .b)) = bv-const refl
canonical-𝔹 (vW 《 inj 》) ()
canonical-𝔹 (vW 《 fun 》) ()
canonical-𝔹 (vW 《 all 》) ()
canonical-𝔹 (vW 《 νᵥ A≠★ safe 》) ()
canonical-𝔹 (vW 《 seal 》) ()

canonical-★ : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {V : Term Δ}
  → Value V
  → ⟨ Δ , Σ , Γ ⟩ ⊢ V ⦂ ★
  → StarView V
canonical-★ (ƛ N) ()
canonical-★ (Λ vV) ()
canonical-★ ($ (κℕ n)) ()
canonical-★ ($ (κ𝔹 b)) ()
canonical-★ (vW 《 inj 》) (⊢⟨⟩ W⊢ c c⊢) =
  sv-tag vW refl
canonical-★ (vW 《 fun 》) ()
canonical-★ (vW 《 all 》) ()
canonical-★ (vW 《 νᵥ A≠★ safe 》) ()
canonical-★ (vW 《 seal 》) ()

canonical-X : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ}
    {V : Term Δ} {X : TyVar Δ}
  → Value V
  → ⟨ Δ , Σ , Γ ⟩ ⊢ V ⦂ ＇ X
  → SealView Σ X V
canonical-X (ƛ N) ()
canonical-X (Λ vV) ()
canonical-X ($ (κℕ n)) ()
canonical-X ($ (κ𝔹 b)) ()
canonical-X (vW 《 inj 》) ()
canonical-X (vW 《 fun 》) ()
canonical-X (vW 《 all 》) ()
canonical-X (vW 《 νᵥ A≠★ safe 》) ()
canonical-X (vW 《 seal 》) (⊢⟨⟩ W⊢ c (♯-seal X∈)) =
  sv-seal X∈ vW refl

------------------------------------------------------------------------
-- No value has type `∀X.X`
------------------------------------------------------------------------

-- a sealable variable is not tagged
sealed-not-tagged : ∀ {Δ} {μ : Env∼ Δ} {X}
  → μ ⊢ ＇ X ∼★ → μ ‼ X ≡ X♯ → ⊥
sealed-not-tagged (X∼★ᵍ eq) m with trans (sym eq) m
... | ()
sealed-not-tagged (X∼★ᶜ eq) m with trans (sym eq) m
... | ()

sealed-not-projected : ∀ {Δ} {μ : Env∼ Δ} {X}
  → μ ⊢★∼ ＇ X → μ ‼ X ≡ X♯ → ⊥
sealed-not-projected (★∼Xᵍ eq) m with trans (sym eq) m
... | ()
sealed-not-projected (★∼Xᶜ eq) m with trans (sym eq) m
... | ()

-- no coercion into a variable of mode `X∼X` from a type that is neither
-- a variable nor `★`
no-to-plain-var : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {Z}
  → μ ‼ Z ≡ X∼X
  → μ ⊢ A ⇝ ＇ Z
  → NonVar A
  → NonStar A
  → ⊥
no-to-plain-var eq (id (＇ Z)) () Ans
no-to-plain-var eq (？ c) Anv ()
no-to-plain-var eq (ν̅ᶜ_ ⦃ Anv′ ⦄ ⦃ z∈A ⦄ c B≢★) Anv Ans =
  no-to-plain-var eq c Anv′ (nonvar-occurs-nonstar Anv′ z∈A)
no-to-plain-var eq (_♯_ Z R ⦃ m ⦄) Anv Ans with trans (sym eq) m
... | ()
no-to-plain-var eq (_♭_ Y R) () Ans

no-zero-store-lift : ∀ {Δ} {Σ : TyStore Δ} {A : Ty (suc Δ)}
  → store-lift Σ ∋ Fin.zero ⦂ A
  → ⊥
no-zero-store-lift ()

fresh-not-shift : ∀ {Δ} (A : Ty Δ)
  → ＇ Fin.zero ≢ ⇑ᵗ A
fresh-not-shift (＇ X) ()
fresh-not-shift (‵ ι) ()
fresh-not-shift ★ ()
fresh-not-shift (A ⇒ B) ()
fresh-not-shift (`∀ A) ()

no-fresh-representation : ∀ {Δ} {Σ : TyStore Δ}
    {X : TyVar (suc Δ)}
  → store-lift Σ ∋ X ⦂ ＇ Fin.zero
  → ⊥
no-fresh-representation (S-lift∋ {A = A} X∈ eq) =
  fresh-not-shift A eq

-- a valid coercion into the fresh variable of a lifted store
coercion-to-fresh : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ}
    {A : Ty (suc Δ)} {c : extᵐ μ ⊢ A ⇝ ＇ Fin.zero}
  → store-lift Σ ⊢♯ c
  → A ≡ ＇ Fin.zero
coercion-to-fresh {c = id (＇ Fin.zero)} c⊢ = refl
coercion-to-fresh
    {c = ？_ ⦃ Gᵍ = ＇ Fin.zero ⦄ ⦃ ★∼G = ★∼Xᵍ () ⦄ c} c⊢
coercion-to-fresh
    {c = ？_ ⦃ Gᵍ = ＇ Fin.zero ⦄ ⦃ ★∼G = ★∼Xᶜ () ⦄ c} c⊢
coercion-to-fresh
    {c = ？_ ⦃ Gᵍ = ＇ Fin.suc Y ⦄ (_♭_ (Fin.suc Y) R)}
    (♯-？ (♯-unseal X∈)) =
  ⊥-elim (no-fresh-representation X∈)
coercion-to-fresh
    {c = ？_ ⦃ Gᵍ = ＇ Fin.suc Y ⦄ (_♯_ Fin.zero R ⦃ () ⦄)} c⊢
coercion-to-fresh {c = ？_ ⦃ Gᵍ = ★⇒★ ⦄ c} c⊢ =
  ⊥-elim (no-to-plain-var refl c nonvar-fun nonstar-⇒)
coercion-to-fresh {c = ？_ ⦃ Gᵍ = ‵ ι ⦄ c} c⊢ =
  ⊥-elim (no-to-plain-var refl c nonvar-base nonstar-ι)
coercion-to-fresh {c = ？_ ⦃ Gᵍ = ∀★ ⦄ c} c⊢ =
  ⊥-elim (no-to-plain-var refl c nonvar-all nonstar-∀)
coercion-to-fresh {c = c@((ν̅ᶜ d) B≢★)} c⊢ =
  ⊥-elim (no-to-plain-var refl c nonvar-all nonstar-∀)
coercion-to-fresh {c = _♯_ Fin.zero R ⦃ () ⦄} c⊢
coercion-to-fresh {c = _♭_ X R} (♯-unseal X∈) =
  ⊥-elim (no-fresh-representation X∈)

no-fresh-value : ∀ {Δ} {Σ : TyStore Δ}
    {Γ : TermCtx (suc Δ)} {V : Term (suc Δ)}
  → Value V
  → ⟨ suc Δ , store-lift Σ , Γ ⟩ ⊢ V ⦂ ＇ Fin.zero
  → ⊥
no-fresh-value (ƛ N) ()
no-fresh-value (Λ vV) ()
no-fresh-value ($ (κℕ n)) ()
no-fresh-value ($ (κ𝔹 b)) ()
no-fresh-value (vW 《 inj 》) ()
no-fresh-value (vW 《 fun 》) ()
no-fresh-value (vW 《 all 》) ()
no-fresh-value (vW 《 νᵥ A≠★ safe 》) ()
no-fresh-value (vW 《 seal 》) (⊢⟨⟩ W⊢ c (♯-seal X∈)) =
  no-zero-store-lift X∈

no-bot-value : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ}
    {V : Term Δ}
  → Value V
  → ⟨ Δ , Σ , Γ ⟩ ⊢ V ⦂ `∀ (＇ Fin.zero)
  → ⊥
no-bot-value (Λ vV) (⊢Λ _ V⊢) = no-fresh-value vV V⊢
no-bot-value ($ (κℕ n)) ()
no-bot-value ($ (κ𝔹 b)) ()
no-bot-value (vW 《 all 》) (⊢⟨⟩ W⊢ (∀ᶜ c) (♯-∀ c⊢))
    with coercion-to-fresh c⊢
no-bot-value (vW 《 all 》) (⊢⟨⟩ W⊢ (∀ᶜ c) (♯-∀ c⊢)) | refl =
  no-bot-value vW W⊢

------------------------------------------------------------------------
-- Ground-cast classification, for coercions
------------------------------------------------------------------------

occurs-star-impossible : ∀ {Δ} {X : TyVar Δ} → X ∈ᵗ ★ → ⊥
occurs-star-impossible ()

data ToStar⇝ {Δ : TyCtx} {μ : Env∼ Δ} : ∀ {A : Ty Δ}
    → (c : μ ⊢ A ⇝ ★) → Set where
  same : ToStar⇝ (id ★)
  other : ∀ {A : Ty Δ} {c : μ ⊢ A ⇝ ★}
    → A ≢ ★ → ToStar⇝ c

to-star⇝ : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
  → (c : μ ⊢ A ⇝ ★) → ToStar⇝ c
to-star⇝ (id ★) = same
to-star⇝ (_! c ⦃ Ans ⦄) = other (nonStar≢★ Ans)
to-star⇝ (？_ c ⦃ () ⦄)
to-star⇝ ((ν̅ᶜ c) B≢★) = ⊥-elim (B≢★ refl)
to-star⇝ (_♭_ X R) = other (λ ())

data FromStar⇝ {Δ : TyCtx} {μ : Env∼ Δ} : ∀ {B : Ty Δ}
    → (c : μ ⊢ ★ ⇝ B) → Set where
  same : FromStar⇝ (id ★)
  other : ∀ {B : Ty Δ} {c : μ ⊢ ★ ⇝ B}
    → B ≢ ★ → FromStar⇝ c

from-star⇝ : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ}
  → (c : μ ⊢ ★ ⇝ B) → FromStar⇝ c
from-star⇝ (id ★) = same
from-star⇝ (_! c ⦃ () ⦄)
from-star⇝ (？_ c ⦃ Bns ⦄) = other (nonStar≢★ Bns)
from-star⇝ ((νᶜ c) A≢★) = ⊥-elim (A≢★ refl)
from-star⇝ (_♯_ X R) = other (λ ())

data ToGround⇝ {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    (Gᵍ : Ground G) :
    ∀ {A : Ty Δ} → μ ⊢ A ⇝ G → Set where
  same : ToGround⇝ Gᵍ ⌈ idᵍ Gᵍ ⌉
  other : ∀ {A : Ty Δ} {c : μ ⊢ A ⇝ G}
    → A ≢ G → ToGround⇝ Gᵍ c

to-ground⇝ : ∀ {Δ} {μ : Env∼ Δ} {A G : Ty Δ}
  → (Gᵍ : Ground G)
  → μ ⊢ G ∼★
  → (c : μ ⊢ A ⇝ G)
  → ToGround⇝ Gᵍ c
to-ground⇝ (‵ ι) g (id (‵ ι)) = same
to-ground⇝ (‵ ι) g (？ c) = other (λ ())
to-ground⇝ (‵ ι) g ((ν̅ᶜ c) B≢★) = other (λ ())
to-ground⇝ (‵ ι) g (_♭_ X R) = other (λ ())
to-ground⇝ ★⇒★ g (？ c) = other (λ ())
to-ground⇝ ★⇒★ g (c ↦ d) with from-star⇝ c | to-star⇝ d
to-ground⇝ ★⇒★ g (.(id ★) ↦ .(id ★)) | same | same = same
to-ground⇝ ★⇒★ g (c ↦ d) | same | other B≠★ =
  other (λ { refl → B≠★ refl })
to-ground⇝ ★⇒★ g (c ↦ d) | other A≠★ | _ =
  other (λ { refl → A≠★ refl })
to-ground⇝ ★⇒★ g ((ν̅ᶜ c) B≢★) = other (λ ())
to-ground⇝ ★⇒★ g (_♭_ X R) = other (λ ())
to-ground⇝ (＇ X) g (id (＇ X)) = same
to-ground⇝ (＇ X) g (？ c) = other (λ ())
to-ground⇝ (＇ X) g ((ν̅ᶜ c) B≢★) = other (λ ())
to-ground⇝ (＇ X) g (_♯_ X R ⦃ m ⦄) = ⊥-elim (sealed-not-tagged g m)
to-ground⇝ (＇ X) g (_♭_ Y (＇ X) ⦃ m ⦄) with Y ≟ X
... | yes refl = ⊥-elim (sealed-not-tagged g m)
... | no Y≢X = other (λ { refl → Y≢X refl })
to-ground⇝ ∀★ g (∀ᶜ c) with to-star⇝ c
to-ground⇝ ∀★ g (∀ᶜ .(id ★)) | same = same
to-ground⇝ ∀★ g (∀ᶜ c) | other A≠★ =
  other (λ { refl → A≠★ refl })
to-ground⇝ ∀★ g (？ c) = other (λ ())
to-ground⇝ ∀★ g ((νᶜ_ ⦃ z∈B = () ⦄ c) A≢★)
to-ground⇝ ∀★ g ((ν̅ᶜ_ ⦃ z∈A = z∈A ⦄ c) B≢★) =
  other (λ { refl → occurs-star-impossible z∈A })
to-ground⇝ ∀★ g bot-elim = other (λ ())
to-ground⇝ ∀★ g (_♭_ X R) = other (λ ())

data FromGround⇝ {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    (Gᵍ : Ground G) :
    ∀ {B : Ty Δ} → μ ⊢ G ⇝ B → Set where
  same : FromGround⇝ Gᵍ ⌈ idᵍ Gᵍ ⌉
  other : ∀ {B : Ty Δ} {c : μ ⊢ G ⇝ B}
    → B ≢ G → FromGround⇝ Gᵍ c

from-ground⇝ : ∀ {Δ} {μ : Env∼ Δ} {G B : Ty Δ}
  → (Gᵍ : Ground G)
  → μ ⊢★∼ G
  → (c : μ ⊢ G ⇝ B)
  → FromGround⇝ Gᵍ c
from-ground⇝ (‵ ι) g (id (‵ ι)) = same
from-ground⇝ (‵ ι) g (c !) = other (λ ())
from-ground⇝ (‵ ι) g ((νᶜ c) A≢★) = other (λ ())
from-ground⇝ (‵ ι) g (_♯_ X R) = other (λ ())
from-ground⇝ ★⇒★ g (c !) = other (λ ())
from-ground⇝ ★⇒★ g (c ↦ d) with to-star⇝ c | from-star⇝ d
from-ground⇝ ★⇒★ g (.(id ★) ↦ .(id ★)) | same | same = same
from-ground⇝ ★⇒★ g (c ↦ d) | same | other B≠★ =
  other (λ { refl → B≠★ refl })
from-ground⇝ ★⇒★ g (c ↦ d) | other A≠★ | _ =
  other (λ { refl → A≠★ refl })
from-ground⇝ ★⇒★ g ((νᶜ c) A≢★) = other (λ ())
from-ground⇝ ★⇒★ g (_♯_ X R) = other (λ ())
from-ground⇝ (＇ X) g (id (＇ X)) = same
from-ground⇝ (＇ X) g (c !) = other (λ ())
from-ground⇝ (＇ X) g ((νᶜ c) A≢★) = other (λ ())
from-ground⇝ (＇ X) g (_♭_ X R ⦃ m ⦄) =
  ⊥-elim (sealed-not-projected g m)
from-ground⇝ (＇ X) g (_♯_ Y (＇ X) ⦃ m ⦄) with Y ≟ X
... | yes refl = ⊥-elim (sealed-not-projected g m)
... | no Y≢X = other (λ { refl → Y≢X refl })
from-ground⇝ ∀★ g (∀ᶜ c) with from-star⇝ c
from-ground⇝ ∀★ g (∀ᶜ .(id ★)) | same = same
from-ground⇝ ∀★ g (∀ᶜ c) | other B≠★ =
  other (λ { refl → B≠★ refl })
from-ground⇝ ∀★ g (c !) = other (λ ())
from-ground⇝ ∀★ g ((ν̅ᶜ_ ⦃ z∈A = () ⦄ c) B≢★)
from-ground⇝ ∀★ g ((νᶜ_ ⦃ z∈B = z∈B ⦄ c) A≢★) =
  other (λ { refl → occurs-star-impossible z∈B })
from-ground⇝ ∀★ g bot-intro = other (λ ())
from-ground⇝ ∀★ g (_♯_ X R) = other (λ ())

------------------------------------------------------------------------
-- Ground-cast classification, for consistency evidence
------------------------------------------------------------------------

data ToStar {Δ : TyCtx} {μ : Env∼ Δ} : ∀ {A : Ty Δ}
    → (c : μ ⊢ A ∼ ★) → Set where
  same : ToStar (id ★)
  other : ∀ {A : Ty Δ} {c : μ ⊢ A ∼ ★}
    → A ≢ ★ → ToStar c

to-star : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ}
  → (c : μ ⊢ A ∼ ★) → ToStar c
to-star (id ★) = same
to-star (_! ⦃ g ⦄ c ⦃ Ans ⦄) = other (nonStar≢★ Ans)
to-star (？_ ⦃ g ⦄ c ⦃ () ⦄)
to-star (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) = other (λ ())

data FromStar {Δ : TyCtx} {μ : Env∼ Δ} : ∀ {B : Ty Δ}
    → (c : μ ⊢ ★ ∼ B) → Set where
  same : FromStar (id ★)
  other : ∀ {B : Ty Δ} {c : μ ⊢ ★ ∼ B}
    → B ≢ ★ → FromStar c

from-star : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ}
  → (c : μ ⊢ ★ ∼ B) → FromStar c
from-star (id ★) = same
from-star (_! ⦃ g ⦄ c ⦃ () ⦄)
from-star (？_ ⦃ g ⦄ c ⦃ Bns ⦄) =
  other (nonStar≢★ Bns)
from-star (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) = other (λ ())

data ToGround {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    (Gᵍ : Ground G) :
    ∀ {A : Ty Δ} → μ ⊢ A ∼ G → Set where
  same : ToGround Gᵍ (idᵍ Gᵍ)
  other : ∀ {A : Ty Δ} {c : μ ⊢ A ∼ G}
    → A ≢ G → ToGround Gᵍ c

to-ground : ∀ {Δ} {μ : Env∼ Δ} {A G : Ty Δ}
  → (Gᵍ : Ground G)
  → (c : μ ⊢ A ∼ G)
  → ToGround Gᵍ c
to-ground (‵ ι) (id (‵ ι)) = same
to-ground (‵ ι) (？_ ⦃ g ⦄ c ⦃ Bns ⦄) = other (λ ())
to-ground (‵ ι) (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) = other (λ ())
to-ground ★⇒★ (？_ ⦃ g ⦄ c ⦃ Bns ⦄) = other (λ ())
to-ground ★⇒★ (c ↦ d) with from-star c | to-star d
to-ground ★⇒★ (.(id ★) ↦ .(id ★)) | same | same = same
to-ground ★⇒★ (c ↦ d) | same | other B≠★ =
  other (λ { refl → B≠★ refl })
to-ground ★⇒★ (c ↦ d) | other A≠★ | same =
  other (λ { refl → A≠★ refl })
to-ground ★⇒★ (c ↦ d) | other A≠★ | other B≠★ =
  other (λ { refl → A≠★ refl })
to-ground ★⇒★ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) = other (λ ())
to-ground (＇ X) (id (＇ X)) = same
to-ground (＇ X) (？_ ⦃ g ⦄ c ⦃ Bns ⦄) = other (λ ())
to-ground (＇ X) (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) = other (λ ())
to-ground ∀★ (∀ᶜ c) with to-star c
to-ground ∀★ (∀ᶜ (id ★)) | same = same
to-ground ∀★ (∀ᶜ c) | other A≠★ =
  other (λ { refl → A≠★ refl })
to-ground ∀★ (？_ ⦃ g ⦄ c ⦃ Bns ⦄) = other (λ ())
to-ground ∀★ (gen_ ⦃ Bnv ⦄ ⦃ () ⦄ c A≢★)
to-ground ∀★ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  other (λ { refl → occurs-star-impossible z∈A })
to-ground ∀★ bot-elim = other (λ ())

data FromGround {Δ : TyCtx} {μ : Env∼ Δ} {G : Ty Δ}
    (Gᵍ : Ground G) :
    ∀ {B : Ty Δ} → μ ⊢ G ∼ B → Set where
  same : FromGround Gᵍ (idᵍ Gᵍ)
  other : ∀ {B : Ty Δ} {c : μ ⊢ G ∼ B}
    → B ≢ G → FromGround Gᵍ c

from-ground : ∀ {Δ} {μ : Env∼ Δ} {G B : Ty Δ}
  → (Gᵍ : Ground G)
  → (c : μ ⊢ G ∼ B)
  → FromGround Gᵍ c
from-ground (‵ ι) (id (‵ ι)) = same
from-ground (‵ ι) (_! ⦃ g ⦄ c ⦃ Ans ⦄) = other (λ ())
from-ground (‵ ι) (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) = other (λ ())
from-ground ★⇒★ (_! ⦃ g ⦄ c ⦃ Ans ⦄) = other (λ ())
from-ground ★⇒★ (c ↦ d) with to-star c | from-star d
from-ground ★⇒★ (.(id ★) ↦ .(id ★)) | same | same = same
from-ground ★⇒★ (c ↦ d) | same | other B≠★ =
  other (λ { refl → B≠★ refl })
from-ground ★⇒★ (c ↦ d) | other A≠★ | same =
  other (λ { refl → A≠★ refl })
from-ground ★⇒★ (c ↦ d) | other A≠★ | other B≠★ =
  other (λ { refl → A≠★ refl })
from-ground ★⇒★ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) = other (λ ())
from-ground (＇ X) (id (＇ X)) = same
from-ground (＇ X) (_! ⦃ g ⦄ c ⦃ Ans ⦄) = other (λ ())
from-ground (＇ X) (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) = other (λ ())
from-ground ∀★ (∀ᶜ c) with from-star c
from-ground ∀★ (∀ᶜ (id ★)) | same = same
from-ground ∀★ (∀ᶜ c) | other B≠★ =
  other (λ { refl → B≠★ refl })
from-ground ∀★ (_! ⦃ g ⦄ c ⦃ Ans ⦄) = other (λ ())
from-ground ∀★ (inst_ ⦃ Anv ⦄ ⦃ () ⦄ c B≢★)
from-ground ∀★ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  other (λ { refl → occurs-star-impossible z∈B })
from-ground ∀★ bot-intro = other (λ ())

no-to-base : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {X : TyVar Δ} {ι}
  → μ ⊢ A ∼ ‵ ι
  → X ∈ᵗ A
  → ⊥
no-to-base (id (‵ ι)) ()
no-to-base (？_ ⦃ g ⦄ c ⦃ Bns ⦄) ()
no-to-base (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) (∈-all X∈A) =
  no-to-base c X∈A

no-from-base : ∀ {Δ} {μ : Env∼ Δ} {B : Ty Δ} {X : TyVar Δ} {ι}
  → μ ⊢ ‵ ι ∼ B
  → X ∈ᵗ B
  → ⊥
no-from-base (id (‵ ι)) ()
no-from-base (_! ⦃ g ⦄ c ⦃ Ans ⦄) ()
no-from-base (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) (∈-all X∈B) =
  no-from-base c X∈B

occurrence-nonstar : ∀ {Δ} {X : TyVar Δ} {A : Ty Δ}
  → X ∈ᵗ A
  → NonStar A
occurrence-nonstar var-∈ = nonstar-X
occurrence-nonstar (∈-fun-left X∈A) = nonstar-⇒
occurrence-nonstar (∈-fun-right X∉A X∈B) = nonstar-⇒
occurrence-nonstar (∈-all X∈A) = nonstar-∀

------------------------------------------------------------------------
-- Progress for values under casts
------------------------------------------------------------------------

cast-value-progress : ∀ {Δ} {Σ : TyStore Δ} {V : Term Δ}
    {A B : Ty Δ} {μ : Env∼ Δ} {c : μ ⊢ A ⇝ B}
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ A
  → Value V
  → Σ ⊢♯ c
  → Progress {Σ = Σ} (V ⟨ c ⟩)
cast-value-progress V⊢ vV ♯-id = step (pure-step (β-id vV))
cast-value-progress V⊢ vV (♯-↦ c⊢ d⊢) = done (vV 《 fun 》)
cast-value-progress V⊢ vV (♯-∀ c⊢) = done (vV 《 all 》)
cast-value-progress V⊢ vV
    (♯-! {G = G} ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ {c = c} ⦃ Ans ⦄ c⊢)
    with to-ground⇝ Gᵍ G∼★ c
... | same =
  done (vV 《 inj ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ ⦃ Gns = Ans ⦄ 》)
... | other A≠G =
  step (pure-step
    (ground ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄
      ⦃ Ans = Ans ⦄ ⦃ Gns = ground-nonstar Gᵍ ⦄ vV A≠G))
cast-value-progress V⊢ vV
    (♯-？ {G = G} ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ {c = c} ⦃ Bns ⦄ c⊢)
    with from-ground⇝ Gᵍ ★∼G c
... | other B≠G =
  step (pure-step
    (expand ⦃ Gᵍ = Gᵍ ⦄ ⦃ ★∼G = ★∼G ⦄
      ⦃ Bns = Bns ⦄ ⦃ Gns = ground-nonstar Gᵍ ⦄
      vV (λ G≡B → B≠G (sym G≡B))))
... | same with canonical-★ vV V⊢
... | sv-tag {G = H} {Gᵍ = Hᵍ} ⦃ G∼★ = H∼★ ⦄ ⦃ Gns ⦄ vW refl
    with H ≟Ty G
... | yes refl rewrite nonStar-unique Bns Gns
                     | ground-unique Gᵍ Hᵍ =
  step (pure-step
    (tag-untag ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄
      ⦃ ★∼G = ★∼G ⦄ ⦃ Gns = Gns ⦄ vW))
... | no H≠G =
  step (pure-step
    (tag-untag-bad ⦃ Gᵍ = Hᵍ ⦄ ⦃ Hᵍ = Gᵍ ⦄
      ⦃ G∼★ = H∼★ ⦄ ⦃ ★∼H = ★∼G ⦄
      ⦃ Gns = Gns ⦄ ⦃ Hns = Bns ⦄ vW H≠G))
cast-value-progress V⊢ vV (♯-ν̅ {B≢★ = B≢★} c⊢) =
  step (pure-step (β-ν̅ vV B≢★))
cast-value-progress V⊢ vV (♯-ν {A≢★ = A≢★} safe c⊢) =
  done (vV 《 νᵥ A≢★ safe 》)
cast-value-progress V⊢ vV ♯-bot-elim = ⊥-elim (no-bot-value vV V⊢)
cast-value-progress V⊢ vV ♯-bot-intro =
  step (pure-step (blame-bot-intro vV))
cast-value-progress V⊢ vV (♯-seal {m = m} X∈) =
  done (vV 《 seal ⦃ m = m ⦄ 》)
cast-value-progress V⊢ vV (♯-unseal X∈) with canonical-X vV V⊢
cast-value-progress V⊢ vV (♯-unseal {m = m′} X∈)
    | sv-seal ⦃ m = m ⦄ X∈′ vW refl
    rewrite lookup-unique X∈′ X∈ =
  step (pure-step (seal-unseal ⦃ m = m ⦄ ⦃ m′ = m′ ⦄ vW))

------------------------------------------------------------------------
-- Progress
------------------------------------------------------------------------

progress : ∀ {Δ} {Σ : TyStore Δ} {M : Term Δ} {A : Ty Δ}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → Progress {Σ = Σ} M
progress (⊢` ())
progress (⊢ƛ M⊢) = done (ƛ _)
progress (⊢· L⊢ M⊢) with progress L⊢
progress (⊢· L⊢ M⊢) | step L→L′ =
  step (ξ-·₁ L→L′ refl)
progress (⊢· L⊢ M⊢) | crash refl =
  step (pure-step blame-·₁)
progress (⊢· L⊢ M⊢) | done vL with progress M⊢
progress (⊢· L⊢ M⊢) | done vL | step M→M′ =
  step (ξ-·₂ vL M→M′ refl)
progress (⊢· L⊢ M⊢) | done vL | crash refl =
  step (pure-step (blame-·₂ vL))
progress (⊢· L⊢ M⊢) | done vL | done vM
    with canonical-⇒ vL L⊢
progress (⊢· L⊢ M⊢) | done vL | done vM | fv-ƛ refl =
  step (pure-step (β vM))
progress (⊢· L⊢ M⊢) | done vL | done vM
    | fv-⇒ vW refl =
  step (pure-step (β-⇒ vW vM))
progress (⊢Λ vM M⊢) = done (Λ vM)
progress (⊢ν L⊢ c eq c⊢) with progress L⊢
progress (⊢ν L⊢ c eq c⊢) | step L→L′ = step (ξ-ν L→L′ refl refl)
progress (⊢ν L⊢ c eq c⊢) | crash refl = step (pure-step blame-ν)
progress (⊢ν L⊢ c eq c⊢) | done vL = step (ν-step vL)
progress (⊢• V⊢ vV) with canonical-∀ vV V⊢
progress (⊢• V⊢ vV) | av-Λ vW refl = step (pure-step β-Λ•)
progress (⊢• V⊢ vV) | av-∀ vW refl = step (pure-step (β-∀• vW))
progress (⊢• V⊢ vV) | av-ν vW A≠★ refl =
  step (pure-step (β-ν• vW A≠★))
progress (⊢$ κ) = done ($ κ)
progress (⊢⊕ addℕ L⊢ M⊢) with progress L⊢
progress (⊢⊕ addℕ L⊢ M⊢) | step L→L′ =
  step (ξ-⊕₁ L→L′ refl)
progress (⊢⊕ addℕ L⊢ M⊢) | crash refl =
  step (pure-step blame-⊕₁)
progress (⊢⊕ addℕ L⊢ M⊢) | done vL with progress M⊢
progress (⊢⊕ addℕ L⊢ M⊢) | done vL | step M→M′ =
  step (ξ-⊕₂ vL M→M′ refl)
progress (⊢⊕ addℕ L⊢ M⊢) | done vL | crash refl =
  step (pure-step (blame-⊕₂ vL))
progress (⊢⊕ addℕ L⊢ M⊢) | done vL | done vM
    with canonical-ℕ vL L⊢ | canonical-ℕ vM M⊢
progress (⊢⊕ addℕ L⊢ M⊢) | done vL | done vM
    | nv-const refl | nv-const refl =
  step (pure-step (δ-⊕ δ-add))
progress (⊢⊕ and𝔹 L⊢ M⊢) with progress L⊢
progress (⊢⊕ and𝔹 L⊢ M⊢) | step L→L′ =
  step (ξ-⊕₁ L→L′ refl)
progress (⊢⊕ and𝔹 L⊢ M⊢) | crash refl =
  step (pure-step blame-⊕₁)
progress (⊢⊕ and𝔹 L⊢ M⊢) | done vL with progress M⊢
progress (⊢⊕ and𝔹 L⊢ M⊢) | done vL | step M→M′ =
  step (ξ-⊕₂ vL M→M′ refl)
progress (⊢⊕ and𝔹 L⊢ M⊢) | done vL | crash refl =
  step (pure-step (blame-⊕₂ vL))
progress (⊢⊕ and𝔹 L⊢ M⊢) | done vL | done vM
    with canonical-𝔹 vL L⊢ | canonical-𝔹 vM M⊢
progress (⊢⊕ and𝔹 L⊢ M⊢) | done vL | done vM
    | bv-const refl | bv-const refl =
  step (pure-step (δ-⊕ δ-and))
progress (⊢⟨⟩ M⊢ c c⊢) with progress M⊢
progress (⊢⟨⟩ M⊢ c c⊢) | step M→M′ =
  step (ξ-⟨⟩ M→M′ refl)
progress (⊢⟨⟩ M⊢ c c⊢) | crash refl =
  step (pure-step blame-⟨⟩)
progress (⊢⟨⟩ M⊢ c c⊢) | done vM = cast-value-progress M⊢ vM c⊢
progress ⊢blame = crash refl

-- progress as a disjunction (the statement of `TypeSafety.progress`)
progress-⊎ : ∀ {Δ} {Σ : TyStore Δ} {M : Term Δ} {A : Ty Δ}
  → ⟨ Δ , Σ , [] ⟩ ⊢ M ⦂ A
  → Value M
    ⊎ (∃[ Δ′ ] Σ[ χ ∈ StoreChange Δ Δ′ ] ∃[ N ] (M —→[ χ ] N))
    ⊎ (M ≡ blame)
progress-⊎ M⊢ with progress {Σ = _} M⊢
progress-⊎ M⊢ | done v = inj₁ v
progress-⊎ M⊢ | step s = inj₂ (inj₁ (_ , _ , _ , s))
progress-⊎ M⊢ | crash eq = inj₂ (inj₂ eq)
