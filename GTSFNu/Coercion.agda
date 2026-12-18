module Coercion where

-- File Charter:
--   * Coercions `μ ⊢ A ⇝ B`, the casts of the cast calculus: identity
--     at atoms, `↦`, `∀ᶜ`, the fused tag `c !` and projection `？ c`,
--     c26's `ν̅X. c` (`ν̅ᶜ_`) and `νX. c` (`νᶜ_`), `bot-elim`, `bot-intro`,
--     and the seals `X ♯ R : R ⇝ X` and `X ♭ R : X ⇝ R` (c26's `α♯`,
--     `α♭`) at a variable of mode `X♯`.  The body of `ν̅X. c` binds X at
--     `X♯` (GTSF's `instᵈ`): it seals at X, with representation `★`.
--   * The embedding `⌈_⌉` of consistency evidence.  It is the identity
--     on constructors except inside an `inst` body, whose tags and
--     projections at the bound variable become seals at `★` (`⌈_⌉ˢ`,
--     over a relation `SealEnv` between the evidence's modes and the
--     coercion's).
--   * Renaming, and `GenSafe`: the body of a suspended `νX. c` starts
--     with `↦`, `∀ᶜ` or a `GenSafe` `ν`.
--   * Validity (`Σ ⊢♯ c`): every seal in `c` records the representation
--     the store gives its variable, and every `ν` body is `GenSafe`.
--     Under `∀ᶜ` and `ν` the bound variable has no store entry; under
--     `ν̅` it is bound to `★`.
--   * Generation of the reveal `〖 X , R ↑ B 〗 : B ⇝ B[X := R]` and the
--     conceal `makeConceal X R B : B[X := R] ⇝ B` (GTSF's `reveal`,
--     `conceal`; c26's `B[α♯]`), from `id`, `↦`, `∀ᶜ` and the seals
--     at X.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (zero; suc)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Types
open import TyStore
open import Consistency

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Coercions
------------------------------------------------------------------------

-- the body of `ν̅X. c`: X may be sealed, not tagged
ν̅ᵐ : Env∼ Δ → Env∼ (suc Δ)
ν̅ᵐ μ = X♯ ∷ μ

infix 4 _⊢_⇝_
infixr 7 _↦_
infix 8 _! ？_
infix 9 _♯_ _♭_

data _⊢_⇝_ {Δ : TyCtx} (μ : Env∼ Δ) : Ty Δ → Ty Δ → Set where

  id : ∀ {A}
    → Atom A
      ---------
    → μ ⊢ A ⇝ A

  _↦_ : ∀ {A A′ B B′}
    → flipᵐ μ ⊢ A′ ⇝ A
    → μ ⊢ B ⇝ B′
      ---------------------------
    → μ ⊢ (A ⇒ B) ⇝ (A′ ⇒ B′)

  ∀ᶜ_ : ∀ {A B}
    → extᵐ μ ⊢ A ⇝ B
      -----------------------
    → μ ⊢ (`∀ A) ⇝ (`∀ B)

  _! : ∀ {A G}
    → ⦃ Gᵍ : Ground G ⦄
    → ⦃ G∼★ : μ ⊢ G ∼★ ⦄
    → μ ⊢ A ⇝ G
    → ⦃ Ans : NonStar A ⦄
      -----------
    → μ ⊢ A ⇝ ★

  ？_ : ∀ {G B}
    → ⦃ Gᵍ : Ground G ⦄
    → ⦃ ★∼G : μ ⊢★∼ G ⦄
    → μ ⊢ G ⇝ B
    → ⦃ Bns : NonStar B ⦄
      -----------
    → μ ⊢ ★ ⇝ B

  -- c26's `ν̅α.c[α]`
  ν̅ᶜ_ : ∀ {A B}
    → ⦃ Anv : NonVar A ⦄
    → ⦃ z∈A : zero ∈ᵗ A ⦄
    → ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B
    → B ≢ ★
      ---------------------------
    → μ ⊢ (`∀ A) ⇝ B

  -- c26's `να.c[α]`
  νᶜ_ : ∀ {A B}
    → ⦃ Bnv : NonVar B ⦄
    → ⦃ z∈B : zero ∈ᵗ B ⦄
    → genᵐ μ ⊢ ⇑ᵗ A ⇝ B
    → A ≢ ★
      ---------------------------
    → μ ⊢ A ⇝ (`∀ B)

  bot-elim :
      --------------------------------
    μ ⊢ (`∀ (＇ zero)) ⇝ (`∀ ★)

  bot-intro :
      --------------------------------
    μ ⊢ (`∀ ★) ⇝ (`∀ (＇ zero))

  -- seal (c26's `α♯`): R is the representation of X
  _♯_ : (X : TyVar Δ) (R : Ty Δ)
    → ⦃ m : μ ‼ X ≡ X♯ ⦄
      -----------------
    → μ ⊢ R ⇝ ＇ X

  -- unseal (c26's `α♭`)
  _♭_ : (X : TyVar Δ) (R : Ty Δ)
    → ⦃ m : μ ‼ X ≡ X♯ ⦄
      -----------------
    → μ ⊢ ＇ X ⇝ R

------------------------------------------------------------------------
-- The embedding of consistency evidence
------------------------------------------------------------------------

-- a variable's mode in the evidence and in the coercion: kept, or the
-- variable is bound by `inst`, whose tags become seals at `★`
data Sealed : Var∼ → Var∼ → Set where
  kept : ∀ {v} → Sealed v v
  sealed⁺ : Sealed X∼★ X♯
  sealed⁻ : Sealed ★∼X X♯

-- `none` keeps every variable, so that `⌈_⌉` (at `none`) is the
-- identity on constructors by computation
data SealEnv : ∀ {Δ} → Env∼ Δ → Env∼ Δ → Set where
  none : ∀ {Δ} {μ : Env∼ Δ} → SealEnv μ μ
  _∷_ : ∀ {Δ u v} {μ ν : Env∼ Δ}
    → Sealed u v → SealEnv μ ν → SealEnv (u ∷ μ) (v ∷ ν)

_‼ˢ_ : ∀ {μ ν : Env∼ Δ} → SealEnv μ ν → ∀ X → Sealed (μ ‼ X) (ν ‼ X)
none ‼ˢ X = kept
(s ∷ ss) ‼ˢ zero = s
(s ∷ ss) ‼ˢ suc X = ss ‼ˢ X

flipSealed : ∀ {u v} → Sealed u v → Sealed (flipVar∼ u) (flipVar∼ v)
flipSealed kept = kept
flipSealed sealed⁺ = sealed⁻
flipSealed sealed⁻ = sealed⁺

flipˢ : ∀ {μ ν : Env∼ Δ} → SealEnv μ ν → SealEnv (flipᵐ μ) (flipᵐ ν)
flipˢ none = none
flipˢ (s ∷ ss) = flipSealed s ∷ flipˢ ss

-- under `∀ᶜ` and `gen` the bound variable is kept
keepˢ : ∀ {μ ν : Env∼ Δ} {v} → SealEnv μ ν → SealEnv (v ∷ μ) (v ∷ ν)
keepˢ none = none
keepˢ (s ∷ ss) = kept ∷ (s ∷ ss)

-- a cross-mode variable is never sealed
sealed-cross : ∀ {u v} → Sealed u v → u ≡ ★∼X∼★ → v ≡ ★∼X∼★
sealed-cross kept eq = eq
sealed-cross sealed⁺ ()
sealed-cross sealed⁻ ()

-- evidence into a variable from a type that is neither `★` nor a
-- variable does not exist (and out of one, to such a type)
ev-var-target : ∀ {μ : Env∼ Δ} {A X}
  → μ ⊢ A ∼ ＇ X → NonStar A → NonVar A → ⊥
ev-var-target (id (＇ X)) Ans ()
ev-var-target (？ c) () Anv
ev-var-target (inst_ ⦃ Anv′ ⦄ ⦃ z∈A ⦄ c B≢★) Ans Anv =
  ev-var-target c (nonvar-occurs-nonstar Anv′ z∈A) Anv′

ev-var-source : ∀ {μ : Env∼ Δ} {B X}
  → μ ⊢ ＇ X ∼ B → NonStar B → NonVar B → ⊥
ev-var-source (id (＇ X)) Bns ()
ev-var-source (c !) () Bnv
ev-var-source (gen_ ⦃ Bnv′ ⦄ ⦃ z∈B ⦄ c A≢★) Bns Bnv =
  ev-var-source c (nonvar-occurs-nonstar Bnv′ z∈B) Bnv′

mutual
  ⌈_⌉ˢ : ∀ {μ ν : Env∼ Δ} {A B}
    → μ ⊢ A ∼ B → SealEnv μ ν → ν ⊢ A ⇝ B
  ⌈ id a ⌉ˢ s = id a
  ⌈ c ↦ d ⌉ˢ s = ⌈ c ⌉ˢ (flipˢ s) ↦ ⌈ d ⌉ˢ s
  ⌈ ∀ᶜ c ⌉ˢ s = ∀ᶜ ⌈ c ⌉ˢ (keepˢ s)
  ⌈ _! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ c ⦃ Ans ⦄ ⌉ˢ s =
    _! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ (⌈ c ⌉ˢ s) ⦃ Ans ⦄
  ⌈ _! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ c ⦃ Ans ⦄ ⌉ˢ s =
    _! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ (⌈ c ⌉ˢ s) ⦃ Ans ⦄
  ⌈ _! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ c ⦃ Ans ⦄ ⌉ˢ s =
    _! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ (⌈ c ⌉ˢ s) ⦃ Ans ⦄
  ⌈ _! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ {X = X} eq ⦄ c ⦃ Ans ⦄ ⌉ˢ s =
    _! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ (sealed-cross (s ‼ˢ X) eq) ⦄ (⌈ c ⌉ˢ s) ⦃ Ans ⦄
  ⌈ _! ⦃ Gᵍ ⦄ ⦃ X∼★ᵍ {X = X} eq ⦄ c ⦃ Ans ⦄ ⌉ˢ s =
    tagVar s (s ‼ˢ X) eq refl c Ans
  ⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ c ⦃ Bns ⦄ ⌉ˢ s =
    ？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ (⌈ c ⌉ˢ s) ⦃ Bns ⦄
  ⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ c ⦃ Bns ⦄ ⌉ˢ s =
    ？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ (⌈ c ⌉ˢ s) ⦃ Bns ⦄
  ⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ c ⦃ Bns ⦄ ⌉ˢ s =
    ？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ (⌈ c ⌉ˢ s) ⦃ Bns ⦄
  ⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ {X = X} eq ⦄ c ⦃ Bns ⦄ ⌉ˢ s =
    ？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ (sealed-cross (s ‼ˢ X) eq) ⦄ (⌈ c ⌉ˢ s) ⦃ Bns ⦄
  ⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᵍ {X = X} eq ⦄ c ⦃ Bns ⦄ ⌉ˢ s =
    projVar s (s ‼ˢ X) eq refl c Bns
  ⌈ inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★ ⌉ˢ s =
    ν̅ᶜ_ ⦃ Anv ⦄ ⦃ z∈A ⦄ (⌈ c ⌉ˢ (sealed⁺ ∷ s)) B≢★
  ⌈ gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★ ⌉ˢ s =
    νᶜ_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ (⌈ c ⌉ˢ (keepˢ s)) A≢★
  ⌈ bot-elim ⌉ˢ s = bot-elim
  ⌈ bot-intro ⌉ˢ s = bot-intro

  -- a tag at a variable of mode `X∼★`: kept, or an unseal at `★`
  tagVar : ∀ {μ ν : Env∼ Δ} {A X u v}
    → SealEnv μ ν → Sealed u v → u ≡ X∼★ → ν ‼ X ≡ v
    → μ ⊢ A ∼ ＇ X → NonStar A → ν ⊢ A ⇝ ★
  tagVar {X = X} s kept eq νX c Ans =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (trans νX eq) ⦄ (⌈ c ⌉ˢ s) ⦃ Ans ⦄
  tagVar {X = X} s sealed⁺ eq νX (id (＇ X)) Ans = _♭_ X ★ ⦃ νX ⦄
  tagVar s sealed⁺ eq νX (？ c) ()
  tagVar s sealed⁺ eq νX c@(inst_ d B≢★) Ans =
    ⊥-elim (ev-var-target c Ans nonvar-all)
  tagVar s sealed⁻ () νX c Ans

  -- a projection at a variable of mode `★∼X`: kept, or a seal at `★`
  projVar : ∀ {μ ν : Env∼ Δ} {B X u v}
    → SealEnv μ ν → Sealed u v → u ≡ ★∼X → ν ‼ X ≡ v
    → μ ⊢ ＇ X ∼ B → NonStar B → ν ⊢ ★ ⇝ B
  projVar {X = X} s kept eq νX c Bns =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ (trans νX eq) ⦄ (⌈ c ⌉ˢ s) ⦃ Bns ⦄
  projVar {X = X} s sealed⁻ eq νX (id (＇ X)) Bns = _♯_ X ★ ⦃ νX ⦄
  projVar s sealed⁻ eq νX (c !) ()
  projVar s sealed⁻ eq νX c@(gen_ d A≢★) Bns =
    ⊥-elim (ev-var-source c Bns nonvar-all)
  projVar s sealed⁺ () νX c Bns

⌈_⌉ : ∀ {μ : Env∼ Δ} {A B} → μ ⊢ A ∼ B → μ ⊢ A ⇝ B
⌈ c ⌉ = ⌈ c ⌉ˢ none

------------------------------------------------------------------------
-- Seal modes
------------------------------------------------------------------------

-- every variable may be sealed: the mode of the generated coercions
sealᵐ : ∀ {Δ} → Env∼ Δ
sealᵐ {zero} = []
sealᵐ {suc Δ} = X♯ ∷ sealᵐ

sealᵐ-‼ : ∀ {Δ} (X : TyVar Δ) → sealᵐ ‼ X ≡ X♯
sealᵐ-‼ zero = refl
sealᵐ-‼ (suc X) = sealᵐ-‼ X

flip-X♯ : ∀ (μ : Env∼ Δ) X → μ ‼ X ≡ X♯ → flipᵐ μ ‼ X ≡ X♯
flip-X♯ μ X m = trans (flipᵐ-‼ μ X) (cong flipVar∼ m)

------------------------------------------------------------------------
-- Transport and renaming
------------------------------------------------------------------------

subst-left-⇝ : ∀ {μ : Env∼ Δ} {A A′ B : Ty Δ}
  → A ≡ A′
  → μ ⊢ A ⇝ B
  → μ ⊢ A′ ⇝ B
subst-left-⇝ refl c = c

subst-right-⇝ : ∀ {μ : Env∼ Δ} {A B B′ : Ty Δ}
  → B ≡ B′
  → μ ⊢ A ⇝ B
  → μ ⊢ A ⇝ B′
subst-right-⇝ refl c = c

ν̅ᵐ-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → ∀ X → ν̅ᵐ μ′ ‼ (extᵗ ρ X) ≡ ν̅ᵐ μ ‼ X
ν̅ᵐ-rename ρ eq zero = refl
ν̅ᵐ-rename ρ eq (suc X) = eq X

rename⇝ : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → μ ⊢ A ⇝ B
  → μ′ ⊢ renameᵗ ρ A ⇝ renameᵗ ρ B
rename⇝ ρ eq (id ★) = id ★
rename⇝ ρ eq (id (‵ ι)) = id (‵ ι)
rename⇝ ρ eq (id (＇ X)) = id (＇ (ρ X))
rename⇝ {μ = μ} {μ′ = μ′} ρ eq (c ↦ d) =
  rename⇝ {μ = flipᵐ μ} {μ′ = flipᵐ μ′} ρ
    (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) c ↦
  rename⇝ ρ eq d
rename⇝ ρ eq (∀ᶜ c) = ∀ᶜ (rename⇝ (extᵗ ρ) (extᵐ-rename ρ eq) c)
rename⇝ ρ eq (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ renameGround ρ Gᵍ ⦄ ⦃ rename∼★ ρ eq G∼★ ⦄
    (rename⇝ ρ eq c) ⦃ renameNonStar ρ Ans ⦄
rename⇝ ρ eq (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ renameGround ρ Gᵍ ⦄ ⦃ rename★∼ ρ eq ★∼G ⦄
    (rename⇝ ρ eq c) ⦃ renameNonStar ρ Bns ⦄
rename⇝ ρ eq (ν̅ᶜ_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  ν̅ᶜ_ ⦃ renameNonVar (extᵗ ρ) Anv ⦄ ⦃ rename-∈ᵗ (extᵗ ρ) z∈A ⦄
    (subst-right-⇝ (renameᵗ-shift ρ B)
      (rename⇝ (extᵗ ρ) (ν̅ᵐ-rename ρ eq) c))
    (rename-≢★ ρ B≢★)
rename⇝ ρ eq (νᶜ_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  νᶜ_ ⦃ renameNonVar (extᵗ ρ) Bnv ⦄ ⦃ rename-∈ᵗ (extᵗ ρ) z∈B ⦄
    (subst-left-⇝ (renameᵗ-shift ρ A)
      (rename⇝ (extᵗ ρ) (genᵐ-rename ρ eq) c))
    (rename-≢★ ρ A≢★)
rename⇝ ρ eq bot-elim = bot-elim
rename⇝ ρ eq bot-intro = bot-intro
rename⇝ ρ eq (_♯_ X R ⦃ m ⦄) =
  _♯_ (ρ X) (renameᵗ ρ R) ⦃ trans (eq X) m ⦄
rename⇝ ρ eq (_♭_ X R ⦃ m ⦄) =
  _♭_ (ρ X) (renameᵗ ρ R) ⦃ trans (eq X) m ⦄

renameᵐ⇝ : ∀ {μ : Env∼ Δ} {A B : Ty Δ}
  → (ρ : Δ ↪ᵗ Δ′)
  → μ ⊢ A ⇝ B
  → renameEnv∼ ρ μ
      ⊢ renameᵗ (toRenameᵗ ρ) A ⇝ renameᵗ (toRenameᵗ ρ) B
renameᵐ⇝ {μ = μ} ρ c =
  rename⇝ (toRenameᵗ ρ) (renameEnv∼-preserves ρ μ) c

↑⇝_ : ∀ {μ : Env∼ Δ} {A B : Ty Δ}
  → μ ⊢ A ⇝ B
  → renameEnv∼ wk↪ᵗ μ
      ⊢ renameᵗ (toRenameᵗ wk↪ᵗ) A ⇝ renameᵗ (toRenameᵗ wk↪ᵗ) B
↑⇝ c = renameᵐ⇝ wk↪ᵗ c

------------------------------------------------------------------------
-- GenSafe
------------------------------------------------------------------------

-- the body of a suspended `νX. c` (plan.md, "Departures"): it starts
-- with `↦`, `∀ᶜ` or a `GenSafe` `ν`, so it holds no check that can
-- fail at its head and does not start with `ν̅`
data GenSafe : ∀ {Δ : TyCtx} {μ : Env∼ Δ} {A B : Ty Δ}
    → μ ⊢ A ⇝ B → Set where
  safe-⇒ : ∀ {Δ μ} {A A′ B B′ : Ty Δ}
      {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → GenSafe (c ↦ d)

  safe-∀ : ∀ {Δ μ} {A B : Ty (suc Δ)}
      {c : extᵐ μ ⊢ A ⇝ B}
    → GenSafe (∀ᶜ c)

  safe-ν : ∀ {Δ μ} {A : Ty Δ} {B : Ty (suc Δ)}
      ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : zero ∈ᵗ B ⦄
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★}
    → GenSafe c
    → GenSafe ((νᶜ_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c) A≢★)

------------------------------------------------------------------------
-- Validity
------------------------------------------------------------------------

infix 4 _⊢♯_

data _⊢♯_ {Δ : TyCtx} (Σ : TyStore Δ) :
    ∀ {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set where

  ♯-id : ∀ {μ : Env∼ Δ} {A} {a : Atom A}
    → Σ ⊢♯ id {μ = μ} a

  ♯-↦ : ∀ {μ : Env∼ Δ} {A A′ B B′}
      {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Σ ⊢♯ c
    → Σ ⊢♯ d
    → Σ ⊢♯ c ↦ d

  ♯-∀ : ∀ {μ : Env∼ Δ} {A B} {c : extᵐ μ ⊢ A ⇝ B}
    → store-lift Σ ⊢♯ c
    → Σ ⊢♯ ∀ᶜ c

  ♯-! : ∀ {μ : Env∼ Δ} {A G}
      ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : μ ⊢ G ∼★ ⦄ {c : μ ⊢ A ⇝ G}
      ⦃ Ans : NonStar A ⦄
    → Σ ⊢♯ c
    → Σ ⊢♯ _! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄

  ♯-？ : ∀ {μ : Env∼ Δ} {G B}
      ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : μ ⊢★∼ G ⦄ {c : μ ⊢ G ⇝ B}
      ⦃ Bns : NonStar B ⦄
    → Σ ⊢♯ c
    → Σ ⊢♯ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄

  ♯-ν̅ : ∀ {μ : Env∼ Δ} {A B}
      ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
    → store-bind Σ ★ ⊢♯ c
    → Σ ⊢♯ (ν̅ᶜ_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c) B≢★

  ♯-ν : ∀ {μ : Env∼ Δ} {A B}
      ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : zero ∈ᵗ B ⦄
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★}
    → GenSafe c
    → store-lift Σ ⊢♯ c
    → Σ ⊢♯ (νᶜ_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c) A≢★

  ♯-bot-elim : ∀ {μ : Env∼ Δ}
    → Σ ⊢♯ bot-elim {μ = μ}

  ♯-bot-intro : ∀ {μ : Env∼ Δ}
    → Σ ⊢♯ bot-intro {μ = μ}

  ♯-seal : ∀ {μ : Env∼ Δ} {X R} {m : μ ‼ X ≡ X♯}
    → Σ ∋ X ⦂ R
    → Σ ⊢♯ _♯_ {μ = μ} X R ⦃ m ⦄

  ♯-unseal : ∀ {μ : Env∼ Δ} {X R} {m : μ ‼ X ≡ X♯}
    → Σ ∋ X ⦂ R
    → Σ ⊢♯ _♭_ {μ = μ} X R ⦃ m ⦄

------------------------------------------------------------------------
-- Generated reveal and conceal coercions
------------------------------------------------------------------------

-- replacing one abstract type by its representation
replaceTy : TyVar Δ → Ty Δ → Ty Δ → Ty Δ
replaceTy X R (＇ Y) with X ≟ Y
replaceTy X R (＇ .X) | yes refl = R
replaceTy X R (＇ Y) | no X≠Y = ＇ Y
replaceTy X R (‵ ι) = ‵ ι
replaceTy X R ★ = ★
replaceTy X R (A ⇒ B) = replaceTy X R A ⇒ replaceTy X R B
replaceTy X R (`∀ A) = `∀ (replaceTy (suc X) (⇑ᵗ R) A)

mutual
  〖_,_↑_〗 : ∀ {μ : Env∼ Δ} (X : TyVar Δ) (R B : Ty Δ)
    → ⦃ m : μ ‼ X ≡ X♯ ⦄
    → μ ⊢ B ⇝ replaceTy X R B
  〖 X , R ↑ ＇ Y 〗 ⦃ m ⦄ with X ≟ Y
  〖 X , R ↑ ＇ .X 〗 ⦃ m ⦄ | yes refl = _♭_ X R ⦃ m ⦄
  〖 X , R ↑ ＇ Y 〗 ⦃ m ⦄ | no X≠Y = id (＇ Y)
  〖 X , R ↑ ‵ ι 〗 = id (‵ ι)
  〖 X , R ↑ ★ 〗 = id ★
  〖_,_↑_〗 {μ = μ} X R (A ⇒ B) ⦃ m ⦄ =
    makeConceal X R A ⦃ flip-X♯ μ X m ⦄ ↦ 〖 X , R ↑ B 〗 ⦃ m ⦄
  〖 X , R ↑ `∀ A 〗 ⦃ m ⦄ = ∀ᶜ (〖 suc X , ⇑ᵗ R ↑ A 〗 ⦃ m ⦄)

  makeConceal : ∀ {μ : Env∼ Δ} (X : TyVar Δ) (R B : Ty Δ)
    → ⦃ m : μ ‼ X ≡ X♯ ⦄
    → μ ⊢ replaceTy X R B ⇝ B
  makeConceal X R (＇ Y) ⦃ m ⦄ with X ≟ Y
  makeConceal X R (＇ .X) ⦃ m ⦄ | yes refl = _♯_ X R ⦃ m ⦄
  makeConceal X R (＇ Y) ⦃ m ⦄ | no X≠Y = id (＇ Y)
  makeConceal X R (‵ ι) = id (‵ ι)
  makeConceal X R ★ = id ★
  makeConceal {μ = μ} X R (A ⇒ B) ⦃ m ⦄ =
    〖 X , R ↑ A 〗 ⦃ flip-X♯ μ X m ⦄ ↦ makeConceal X R B ⦃ m ⦄
  makeConceal X R (`∀ A) ⦃ m ⦄ =
    ∀ᶜ (makeConceal (suc X) (⇑ᵗ R) A ⦃ m ⦄)

-- the generated reveal at the mode `sealᵐ`
〖_,_↑_〗♯ : (X : TyVar Δ) (R B : Ty Δ)
  → sealᵐ ⊢ B ⇝ replaceTy X R B
〖 X , R ↑ B 〗♯ = 〖 X , R ↑ B 〗 ⦃ sealᵐ-‼ X ⦄
