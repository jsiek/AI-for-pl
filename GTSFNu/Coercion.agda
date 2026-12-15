module Coercion where

-- File Charter:
--   * Coercions `μ ⊢ A ⇝ B`, the casts of the cast calculus: the
--     constructors of consistency evidence (`Consistency`), plus the
--     seals `X ♯ R : R ⇝ X` and `X ♭ R : X ⇝ R` (c26's `α♯`, `α♭`) at a
--     variable of mode `X♯`, and `∀♯`, the generated `∀` of a reveal or
--     conceal.  `∀♯` has the typing of `∀ᶜ` and keeps GTSFImp's
--     allocating rule (`β-∀♯`); it is temporary (Step 2 removes it).
--   * The embedding `⌈_⌉` of consistency evidence, the identity on
--     constructors.  Its image is the seal-free coercions.
--   * Renaming, symmetry, and the two substitutions the cast calculus
--     performs: opening a `∀` (`c [ C ]⇝`) and closing an instantiation
--     at `★` (`c [ ★/0 ]⇝`).  `proof.Coercion` shows that `⌈_⌉`
--     commutes with them.
--   * Store validity (`Σ ⊢♯ c`): every seal in `c` records the
--     representation the store gives its variable.
--   * Generation of the reveal `〖 X , R ↑ B 〗 : B ⇝ B[X := R]` and the
--     conceal `makeConceal X R B : B[X := R] ⇝ B` (GTSF's `reveal`,
--     `conceal`), from `id`, `↦`, `∀♯` and the seals at X.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_; yes; no)

open import Types
open import TyStore
open import Consistency
open SubstEnv∼ using (self; to-★; from-★; cross-to-★; cross-from-★)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Coercions
------------------------------------------------------------------------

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

  inst_ : ∀ {A B}
    → ⦃ Anv : NonVar A ⦄
    → ⦃ z∈A : zero ∈ᵗ A ⦄
    → instᵐ μ ⊢ A ⇝ ⇑ᵗ B
    → B ≢ ★
      ---------------------------
    → μ ⊢ (`∀ A) ⇝ B

  gen_ : ∀ {A B}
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

  -- the generated `∀` of a reveal or conceal (temporary, see above)
  ∀♯_ : ∀ {A B}
    → extᵐ μ ⊢ A ⇝ B
      -----------------------
    → μ ⊢ (`∀ A) ⇝ (`∀ B)

------------------------------------------------------------------------
-- The embedding of consistency evidence
------------------------------------------------------------------------

⌈_⌉ : ∀ {μ : Env∼ Δ} {A B} → μ ⊢ A ∼ B → μ ⊢ A ⇝ B
⌈ id a ⌉ = id a
⌈ c ↦ d ⌉ = ⌈ c ⌉ ↦ ⌈ d ⌉
⌈ ∀ᶜ c ⌉ = ∀ᶜ ⌈ c ⌉
⌈ _! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄ ⌉ = _! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ ⌈ c ⌉ ⦃ Ans ⦄
⌈ ？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄ ⌉ = ？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ ⌈ c ⌉ ⦃ Bns ⦄
⌈ inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★ ⌉ = inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ ⌈ c ⌉ B≢★
⌈ gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★ ⌉ = gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ ⌈ c ⌉ A≢★
⌈ bot-elim ⌉ = bot-elim
⌈ bot-intro ⌉ = bot-intro

------------------------------------------------------------------------
-- Seal modes
------------------------------------------------------------------------

-- every variable may be sealed: the mode of the generated coercions
-- that reduction wraps
sealᵐ : ∀ {Δ} → Env∼ Δ
sealᵐ {zero} = []
sealᵐ {suc Δ} = X♯ ∷ sealᵐ

sealᵐ-‼ : ∀ {Δ} (X : TyVar Δ) → sealᵐ ‼ X ≡ X♯
sealᵐ-‼ zero = refl
sealᵐ-‼ (suc X) = sealᵐ-‼ X

flip-X♯ : ∀ (μ : Env∼ Δ) X → μ ‼ X ≡ X♯ → flipᵐ μ ‼ X ≡ X♯
flip-X♯ μ X m = trans (flipᵐ-‼ μ X) (cong flipVar∼ m)

unflip-X♯ : ∀ (μ : Env∼ Δ) X → flipᵐ μ ‼ X ≡ X♯ → μ ‼ X ≡ X♯
unflip-X♯ μ X m = flipVar∼-to-X♯ (flipᵐ-‼⁻ μ X m)

-- a variable has one mode
mode-clash : ∀ {u v w : Var∼}
  → u ≡ v
  → u ≡ w
  → v ≢ w
  → ⊥
mode-clash p q v≢w = v≢w (trans (sym p) q)

------------------------------------------------------------------------
-- Transport, symmetry and renaming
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

transport-env⇝ : ∀ {μ ν : Env∼ Δ} {A B : Ty Δ}
  → Env∼Eq μ ν
  → μ ⊢ A ⇝ B
  → ν ⊢ A ⇝ B
transport-env⇝ eq (id a) = id a
transport-env⇝ eq (c ↦ d) =
  transport-env⇝ (flipEnv∼Eq eq) c ↦ transport-env⇝ eq d
transport-env⇝ eq (∀ᶜ c) = ∀ᶜ (transport-env⇝ (extEnv∼Eq eq) c)
transport-env⇝ eq (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ ⦄ ⦃ transport-∼★ eq G∼★ ⦄ (transport-env⇝ eq c) ⦃ Ans ⦄
transport-env⇝ eq (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ ⦄ ⦃ transport-★∼ eq ★∼G ⦄ (transport-env⇝ eq c) ⦃ Bns ⦄
transport-env⇝ eq (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ (transport-env⇝ (instEnv∼Eq eq) c) B≢★
transport-env⇝ eq (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ (transport-env⇝ (genEnv∼Eq eq) c) A≢★
transport-env⇝ eq bot-elim = bot-elim
transport-env⇝ eq bot-intro = bot-intro
transport-env⇝ eq (_♯_ X R ⦃ m ⦄) =
  _♯_ X R ⦃ trans (sym (pointwise eq X)) m ⦄
transport-env⇝ eq (_♭_ X R ⦃ m ⦄) =
  _♭_ X R ⦃ trans (sym (pointwise eq X)) m ⦄
transport-env⇝ eq (∀♯ c) = ∀♯ (transport-env⇝ (extEnv∼Eq eq) c)

sym⇝ : ∀ {μ : Env∼ Δ} {A B : Ty Δ}
  → μ ⊢ A ⇝ B
  → flipᵐ μ ⊢ B ⇝ A
sym⇝ (id a) = id a
sym⇝ (c ↦ d) = sym⇝ c ↦ sym⇝ d
sym⇝ (∀ᶜ c) = ∀ᶜ (transport-env⇝ flip-extᵐ (sym⇝ c))
sym⇝ (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  ？_ ⦃ Gᵍ ⦄ ⦃ flip-∼★ G∼★ ⦄ (sym⇝ c) ⦃ Ans ⦄
sym⇝ (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  _! ⦃ Gᵍ ⦄ ⦃ flip-★∼ ★∼G ⦄ (sym⇝ c) ⦃ Bns ⦄
sym⇝ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  gen_ ⦃ Anv ⦄ ⦃ z∈A ⦄ (transport-env⇝ flip-instᵐ (sym⇝ c)) B≢★
sym⇝ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  inst_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ (transport-env⇝ flip-genᵐ (sym⇝ c)) A≢★
sym⇝ bot-elim = bot-intro
sym⇝ bot-intro = bot-elim
sym⇝ {μ = μ} (_♯_ X R ⦃ m ⦄) = _♭_ X R ⦃ flip-X♯ μ X m ⦄
sym⇝ {μ = μ} (_♭_ X R ⦃ m ⦄) = _♯_ X R ⦃ flip-X♯ μ X m ⦄
sym⇝ (∀♯ c) = ∀♯ (transport-env⇝ flip-extᵐ (sym⇝ c))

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
rename⇝ ρ eq (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  inst_ ⦃ renameNonVar (extᵗ ρ) Anv ⦄ ⦃ rename-∈ᵗ (extᵗ ρ) z∈A ⦄
    (subst-right-⇝ (renameᵗ-shift ρ B)
      (rename⇝ (extᵗ ρ) (instᵐ-rename ρ eq) c))
    (rename-≢★ ρ B≢★)
rename⇝ ρ eq (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  gen_ ⦃ renameNonVar (extᵗ ρ) Bnv ⦄ ⦃ rename-∈ᵗ (extᵗ ρ) z∈B ⦄
    (subst-left-⇝ (renameᵗ-shift ρ A)
      (rename⇝ (extᵗ ρ) (genᵐ-rename ρ eq) c))
    (rename-≢★ ρ A≢★)
rename⇝ ρ eq bot-elim = bot-elim
rename⇝ ρ eq bot-intro = bot-intro
rename⇝ ρ eq (_♯_ X R ⦃ m ⦄) =
  _♯_ (ρ X) (renameᵗ ρ R) ⦃ trans (eq X) m ⦄
rename⇝ ρ eq (_♭_ X R ⦃ m ⦄) =
  _♭_ (ρ X) (renameᵗ ρ R) ⦃ trans (eq X) m ⦄
rename⇝ ρ eq (∀♯ c) = ∀♯ (rename⇝ (extᵗ ρ) (extᵐ-rename ρ eq) c)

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
-- Substitution
------------------------------------------------------------------------

-- A substitution environment for coercions extends one for consistency
-- (`base`): a variable that may be sealed goes to a variable that may
-- be sealed, and four fields give the composite of an unseal at Z into
-- a tagged variable X with X's substituted tag (and of a projection
-- with a seal), which has no constructor of its own.
record SubstEnv⇝ {Δ Δ′ : TyCtx}
    (μ : Env∼ Δ) (ν : Env∼ Δ′) (σ : Δ ⇒ˢ Δ′) : Set where
  constructor subst-env⇝
  field
    base : SubstEnv∼ μ ν σ
    seal-var : ∀ X → μ ‼ X ≡ X♯
      → Σ[ Y ∈ TyVar Δ′ ] (σ X ≡ ＇ Y × ν ‼ Y ≡ X♯)
    unseal-to-★ : ∀ X → μ ‼ X ≡ X∼★ → ∀ Z → μ ‼ Z ≡ X♯
      → ν ⊢ σ Z ⇝ ★
    unseal-cross-to-★ : ∀ X → μ ‼ X ≡ ★∼X∼★ → ∀ Z → μ ‼ Z ≡ X♯
      → ν ⊢ σ Z ⇝ ★
    from-★-seal : ∀ X → μ ‼ X ≡ ★∼X → ∀ Z → μ ‼ Z ≡ X♯
      → ν ⊢ ★ ⇝ σ Z
    cross-from-★-seal : ∀ X → μ ‼ X ≡ ★∼X∼★ → ∀ Z → μ ‼ Z ≡ X♯
      → ν ⊢ ★ ⇝ σ Z

open SubstEnv⇝

-- the seal and unseal at the image of a sealed variable
sealAt : ∀ {ν : Env∼ Δ′} {T : Ty Δ′}
  → Σ[ Y ∈ TyVar Δ′ ] (T ≡ ＇ Y × ν ‼ Y ≡ X♯)
  → (R : Ty Δ′)
  → ν ⊢ R ⇝ T
sealAt (Y , refl , m) R = _♯_ Y R ⦃ m ⦄

unsealAt : ∀ {ν : Env∼ Δ′} {T : Ty Δ′}
  → Σ[ Y ∈ TyVar Δ′ ] (T ≡ ＇ Y × ν ‼ Y ≡ X♯)
  → (R : Ty Δ′)
  → ν ⊢ T ⇝ R
unsealAt (Y , refl , m) R = _♭_ Y R ⦃ m ⦄

-- the composites at a new tagged variable zero
unseal-tag-zero : ∀ {ν : Env∼ Δ′} {T : Ty Δ′}
  → Σ[ Y ∈ TyVar Δ′ ] (T ≡ ＇ Y × ν ‼ Y ≡ X♯)
  → instᵐ ν ⊢ ⇑ᵗ T ⇝ ★
unseal-tag-zero (Y , refl , m) =
  _! ⦃ ＇ zero ⦄ ⦃ X∼★ᵍ refl ⦄ (_♭_ (suc Y) (＇ zero) ⦃ m ⦄) ⦃ nonstar-X ⦄

project-seal-zero : ∀ {ν : Env∼ Δ′} {T : Ty Δ′}
  → Σ[ Y ∈ TyVar Δ′ ] (T ≡ ＇ Y × ν ‼ Y ≡ X♯)
  → genᵐ ν ⊢ ★ ⇝ ⇑ᵗ T
project-seal-zero (Y , refl , m) =
  ？_ ⦃ ＇ zero ⦄ ⦃ ★∼Xᵍ refl ⦄ (_♯_ (suc Y) (＇ zero) ⦃ m ⦄) ⦃ nonstar-X ⦄

shift-seal-var : ∀ {ν : Env∼ Δ′} {T : Ty Δ′} {v}
  → Σ[ Y ∈ TyVar Δ′ ] (T ≡ ＇ Y × ν ‼ Y ≡ X♯)
  → Σ[ Y ∈ TyVar (suc Δ′) ] (⇑ᵗ T ≡ ＇ Y × (v ∷ ν) ‼ Y ≡ X♯)
shift-seal-var (Y , eq , m) = suc Y , cong ⇑ᵗ eq , m

ext⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
  → SubstEnv⇝ μ ν σ
  → SubstEnv⇝ (extᵐ μ) (extᵐ ν) (extsᵗ σ)
ext⇝ s = subst-env⇝ (ext-SubstEnv∼ (base s)) sv ut uc fs cf
  where
  sv : ∀ X → extᵐ _ ‼ X ≡ X♯ → _
  sv zero ()
  sv (suc X) m = shift-seal-var (seal-var s X m)

  ut : ∀ X → extᵐ _ ‼ X ≡ X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  ut zero () Z m
  ut (suc X) eq zero ()
  ut (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-to-★ s X eq Z m)

  uc : ∀ X → extᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  uc zero () Z m
  uc (suc X) eq zero ()
  uc (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-cross-to-★ s X eq Z m)

  fs : ∀ X → extᵐ _ ‼ X ≡ ★∼X → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  fs zero () Z m
  fs (suc X) eq zero ()
  fs (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (from-★-seal s X eq Z m)

  cf : ∀ X → extᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  cf zero () Z m
  cf (suc X) eq zero ()
  cf (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (cross-from-★-seal s X eq Z m)

inst⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
  → SubstEnv⇝ μ ν σ
  → SubstEnv⇝ (instᵐ μ) (instᵐ ν) (extsᵗ σ)
inst⇝ s = subst-env⇝ (inst-SubstEnv∼ (base s)) sv ut uc fs cf
  where
  sv : ∀ X → instᵐ _ ‼ X ≡ X♯ → _
  sv zero ()
  sv (suc X) m = shift-seal-var (seal-var s X m)

  ut : ∀ X → instᵐ _ ‼ X ≡ X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  ut X eq zero ()
  ut zero eq (suc Z) m = unseal-tag-zero (seal-var s Z m)
  ut (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-to-★ s X eq Z m)

  uc : ∀ X → instᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  uc zero () Z m
  uc (suc X) eq zero ()
  uc (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-cross-to-★ s X eq Z m)

  fs : ∀ X → instᵐ _ ‼ X ≡ ★∼X → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  fs zero () Z m
  fs (suc X) eq zero ()
  fs (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (from-★-seal s X eq Z m)

  cf : ∀ X → instᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  cf zero () Z m
  cf (suc X) eq zero ()
  cf (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (cross-from-★-seal s X eq Z m)

gen⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
  → SubstEnv⇝ μ ν σ
  → SubstEnv⇝ (genᵐ μ) (genᵐ ν) (extsᵗ σ)
gen⇝ s = subst-env⇝ (gen-SubstEnv∼ (base s)) sv ut uc fs cf
  where
  sv : ∀ X → genᵐ _ ‼ X ≡ X♯ → _
  sv zero ()
  sv (suc X) m = shift-seal-var (seal-var s X m)

  ut : ∀ X → genᵐ _ ‼ X ≡ X∼★ → ∀ Z → genᵐ _ ‼ Z ≡ X♯ → _
  ut zero () Z m
  ut (suc X) eq zero ()
  ut (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-to-★ s X eq Z m)

  uc : ∀ X → genᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → genᵐ _ ‼ Z ≡ X♯ → _
  uc zero () Z m
  uc (suc X) eq zero ()
  uc (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (unseal-cross-to-★ s X eq Z m)

  fs : ∀ X → genᵐ _ ‼ X ≡ ★∼X → ∀ Z → genᵐ _ ‼ Z ≡ X♯ → _
  fs X eq zero ()
  fs zero eq (suc Z) m = project-seal-zero (seal-var s Z m)
  fs (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (from-★-seal s X eq Z m)

  cf : ∀ X → genᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → genᵐ _ ‼ Z ≡ X♯ → _
  cf zero () Z m
  cf (suc X) eq zero ()
  cf (suc X) eq (suc Z) m =
    rename⇝ suc (λ Y → refl) (cross-from-★-seal s X eq Z m)

flip⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
  → SubstEnv⇝ μ ν σ
  → SubstEnv⇝ (flipᵐ μ) (flipᵐ ν) σ
flip⇝ {μ = μ} {ν = ν} s =
  subst-env⇝ (flip-SubstEnv∼ (base s)) sv ut uc fs cf
  where
  sv : ∀ X → flipᵐ μ ‼ X ≡ X♯ → _
  sv X m with seal-var s X (unflip-X♯ μ X m)
  sv X m | Y , eq , m′ = Y , eq , flip-X♯ ν Y m′

  ut : ∀ X → flipᵐ μ ‼ X ≡ X∼★ → ∀ Z → flipᵐ μ ‼ Z ≡ X♯ → _
  ut X eq Z m = sym⇝ (from-★-seal s X
    (flipVar∼-to-X∼★ (flipᵐ-‼⁻ μ X eq)) Z (unflip-X♯ μ Z m))

  uc : ∀ X → flipᵐ μ ‼ X ≡ ★∼X∼★ → ∀ Z → flipᵐ μ ‼ Z ≡ X♯ → _
  uc X eq Z m = sym⇝ (cross-from-★-seal s X
    (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X eq)) Z (unflip-X♯ μ Z m))

  fs : ∀ X → flipᵐ μ ‼ X ≡ ★∼X → ∀ Z → flipᵐ μ ‼ Z ≡ X♯ → _
  fs X eq Z m = sym⇝ (unseal-to-★ s X
    (flipVar∼-to-★∼X (flipᵐ-‼⁻ μ X eq)) Z (unflip-X♯ μ Z m))

  cf : ∀ X → flipᵐ μ ‼ X ≡ ★∼X∼★ → ∀ Z → flipᵐ μ ‼ Z ≡ X♯ → _
  cf X eq Z m = sym⇝ (unseal-cross-to-★ s X
    (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X eq)) Z (unflip-X♯ μ Z m))

-- Impossible coercions: into or out of an unsealable variable from a
-- type that is neither a variable nor `★`
nonstar-nonvar-to-var-impossible⇝ : ∀ {μ : Env∼ Δ} {A : Ty Δ} {X}
  → μ ⊢ A ⇝ ＇ X
  → ¬ (μ ‼ X ≡ X♯)
  → NonVar A
  → NonStar A
  → ⊥
nonstar-nonvar-to-var-impossible⇝ (id (＇ X)) ns () Ans
nonstar-nonvar-to-var-impossible⇝ (？_ c) ns nonvar-star ()
nonstar-nonvar-to-var-impossible⇝ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) ns
    nonvar-all Ans =
  nonstar-nonvar-to-var-impossible⇝ c ns Anv (nonvar-occurs-nonstar Anv z∈A)
nonstar-nonvar-to-var-impossible⇝ (_♯_ X R ⦃ m ⦄) ns Anv Ans = ns m
nonstar-nonvar-to-var-impossible⇝ (_♭_ Z R) ns () Ans

var-to-nonstar-nonvar-impossible⇝ : ∀ {μ : Env∼ Δ} {B : Ty Δ} {X}
  → μ ⊢ ＇ X ⇝ B
  → ¬ (μ ‼ X ≡ X♯)
  → NonVar B
  → NonStar B
  → ⊥
var-to-nonstar-nonvar-impossible⇝ (id (＇ X)) ns () Bns
var-to-nonstar-nonvar-impossible⇝ (_! c) ns nonvar-star ()
var-to-nonstar-nonvar-impossible⇝ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) ns
    nonvar-all Bns =
  var-to-nonstar-nonvar-impossible⇝ c ns Bnv (nonvar-occurs-nonstar Bnv z∈B)
var-to-nonstar-nonvar-impossible⇝ (_♯_ Z R) ns () Bns
var-to-nonstar-nonvar-impossible⇝ (_♭_ X R ⦃ m ⦄) ns Bnv Bns = ns m

inst-to-var-occurs-impossible⇝ : ∀ {μ : Env∼ Δ} {A : Ty (suc Δ)} {X}
  → instᵐ μ ⊢ A ⇝ ＇ X
  → instᵐ μ ‼ X ≡ X∼★
  → NonVar A
  → X ∈ᵗ A
  → ⊥
inst-to-var-occurs-impossible⇝ (id (＇ X)) eq () X∈A
inst-to-var-occurs-impossible⇝ (？_ c) eq nonvar-star ()
inst-to-var-occurs-impossible⇝ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) eq nonvar-all
    (∈-all X∈A) =
  inst-to-var-occurs-impossible⇝ c eq Anv X∈A
inst-to-var-occurs-impossible⇝ (_♯_ X R ⦃ m ⦄) eq Anv X∈A =
  mode-clash eq m (λ ())
inst-to-var-occurs-impossible⇝ (_♭_ Z R) eq () X∈A

gen-from-var-occurs-impossible⇝ : ∀ {μ : Env∼ Δ} {B : Ty (suc Δ)} {X}
  → genᵐ μ ⊢ ＇ X ⇝ B
  → genᵐ μ ‼ X ≡ ★∼X
  → NonVar B
  → X ∈ᵗ B
  → ⊥
gen-from-var-occurs-impossible⇝ (id (＇ X)) eq () X∈B
gen-from-var-occurs-impossible⇝ (_! c) eq nonvar-star ()
gen-from-var-occurs-impossible⇝ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) eq nonvar-all
    (∈-all X∈B) =
  gen-from-var-occurs-impossible⇝ c eq Bnv X∈B
gen-from-var-occurs-impossible⇝ (_♯_ Z R) eq () X∈B
gen-from-var-occurs-impossible⇝ (_♭_ X R ⦃ m ⦄) eq Bnv X∈B =
  mode-clash eq m (λ ())

-- the source of a tag at a ground that is not a variable, and the
-- target of such a projection, stay non-`★` under a substitution
tag-source-nonstar⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
    {A G : Ty Δ}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ A ⇝ G
  → Ground G
  → NonVar G
  → NonStar A
  → NonStar (substᵗ σ A)
tag-source-nonstar⇝ s c g Gnv nonstar-ι = nonstar-ι
tag-source-nonstar⇝ s c g Gnv nonstar-⇒ = nonstar-⇒
tag-source-nonstar⇝ s c g Gnv nonstar-∀ = nonstar-∀
tag-source-nonstar⇝ s (id (＇ X)) g () nonstar-X
tag-source-nonstar⇝ s (_! c) () Gnv nonstar-X
tag-source-nonstar⇝ s (gen_ ⦃ z∈B = () ⦄ c A≢★) ∀★ Gnv nonstar-X
tag-source-nonstar⇝ s (_♯_ Z R) g () nonstar-X
tag-source-nonstar⇝ s (_♭_ X R ⦃ m ⦄) g Gnv nonstar-X with seal-var s X m
tag-source-nonstar⇝ s (_♭_ X R ⦃ m ⦄) g Gnv nonstar-X | Y , eq , m′
  rewrite eq = nonstar-X

untag-target-nonstar⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′}
    {G B : Ty Δ}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ G ⇝ B
  → Ground G
  → NonVar G
  → NonStar B
  → NonStar (substᵗ σ B)
untag-target-nonstar⇝ s c g Gnv nonstar-ι = nonstar-ι
untag-target-nonstar⇝ s c g Gnv nonstar-⇒ = nonstar-⇒
untag-target-nonstar⇝ s c g Gnv nonstar-∀ = nonstar-∀
untag-target-nonstar⇝ s (id (＇ X)) g () nonstar-X
untag-target-nonstar⇝ s (？_ c) () Gnv nonstar-X
untag-target-nonstar⇝ s (inst_ ⦃ z∈A = () ⦄ c B≢★) ∀★ Gnv nonstar-X
untag-target-nonstar⇝ s (_♭_ Z R) g () nonstar-X
untag-target-nonstar⇝ s (_♯_ X R ⦃ m ⦄) g Gnv nonstar-X with seal-var s X m
untag-target-nonstar⇝ s (_♯_ X R ⦃ m ⦄) g Gnv nonstar-X | Y , eq , m′
  rewrite eq = nonstar-X

subst-to-star-var⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ A ⇝ ＇ X
  → μ ‼ X ≡ X∼★
  → NonStar A
  → ν ⊢ substᵗ σ A ⇝ ★
subst-to-star-var⇝ s (id (＇ X)) eq Ans = ⌈ to-★ (base s) X eq ⌉
subst-to-star-var⇝ s (？_ c) eq ()
subst-to-star-var⇝ s c@(inst_ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible⇝ c
    (λ m → mode-clash eq m (λ ())) nonvar-all Ans)
subst-to-star-var⇝ s (_♯_ X R ⦃ m ⦄) eq Ans = ⊥-elim (mode-clash eq m (λ ()))
subst-to-star-var⇝ s (_♭_ Z R ⦃ m ⦄) eq Ans = unseal-to-★ s _ eq Z m

subst-cross-to-star-var⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ A ⇝ ＇ X
  → μ ‼ X ≡ ★∼X∼★
  → NonStar A
  → ν ⊢ substᵗ σ A ⇝ ★
subst-cross-to-star-var⇝ s (id (＇ X)) eq Ans = ⌈ cross-to-★ (base s) X eq ⌉
subst-cross-to-star-var⇝ s (？_ c) eq ()
subst-cross-to-star-var⇝ s c@(inst_ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible⇝ c
    (λ m → mode-clash eq m (λ ())) nonvar-all Ans)
subst-cross-to-star-var⇝ s (_♯_ X R ⦃ m ⦄) eq Ans =
  ⊥-elim (mode-clash eq m (λ ()))
subst-cross-to-star-var⇝ s (_♭_ Z R ⦃ m ⦄) eq Ans =
  unseal-cross-to-★ s _ eq Z m

subst-from-star-var⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ ＇ X ⇝ B
  → μ ‼ X ≡ ★∼X
  → NonStar B
  → ν ⊢ ★ ⇝ substᵗ σ B
subst-from-star-var⇝ s (id (＇ X)) eq Bns = ⌈ from-★ (base s) X eq ⌉
subst-from-star-var⇝ s (_! c) eq ()
subst-from-star-var⇝ s c@(gen_ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible⇝ c
    (λ m → mode-clash eq m (λ ())) nonvar-all Bns)
subst-from-star-var⇝ s (_♭_ X R ⦃ m ⦄) eq Bns =
  ⊥-elim (mode-clash eq m (λ ()))
subst-from-star-var⇝ s (_♯_ Z R ⦃ m ⦄) eq Bns = from-★-seal s _ eq Z m

subst-cross-from-star-var⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ ＇ X ⇝ B
  → μ ‼ X ≡ ★∼X∼★
  → NonStar B
  → ν ⊢ ★ ⇝ substᵗ σ B
subst-cross-from-star-var⇝ s (id (＇ X)) eq Bns =
  ⌈ cross-from-★ (base s) X eq ⌉
subst-cross-from-star-var⇝ s (_! c) eq ()
subst-cross-from-star-var⇝ s c@(gen_ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible⇝ c
    (λ m → mode-clash eq m (λ ())) nonvar-all Bns)
subst-cross-from-star-var⇝ s (_♭_ X R ⦃ m ⦄) eq Bns =
  ⊥-elim (mode-clash eq m (λ ()))
subst-cross-from-star-var⇝ s (_♯_ Z R ⦃ m ⦄) eq Bns =
  cross-from-★-seal s _ eq Z m

factor-inst-star⇝ : ∀ {μ : Env∼ Δ} {A : Ty (suc Δ)}
  → (c : instᵐ μ ⊢ A ⇝ ★)
  → NonVar A
  → zero ∈ᵗ A
  → μ ⊢ (`∀ A) ⇝ ★
factor-inst-star⇝ (id ★) Anv ()
factor-inst-star⇝ (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ★⇒★ ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star⇝ (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ‵ ι ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star⇝ (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  ⊥-elim (inst-to-var-occurs-impossible⇝ c eq Anv z∈A)
factor-inst-star⇝ (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᶜ () ⦄ c ⦃ Ans ⦄)
    Anv z∈A
factor-inst-star⇝ (_! ⦃ Gᵍ = ＇ suc X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  _! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star⇝ (_! ⦃ Gᵍ = ＇ suc X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  _! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄
    (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star⇝ (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) Anv z∈A =
  _! ⦃ Gᵍ = ∀★ ⦄ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-inst-star⇝ (？_ c) Anv ()
factor-inst-star⇝ (inst_ c ★≢★) Anv z∈A = ⊥-elim (★≢★ refl)
factor-inst-star⇝ (_♭_ Z ★) () z∈A

factor-gen-star⇝ : ∀ {μ : Env∼ Δ} {B : Ty (suc Δ)}
  → (c : genᵐ μ ⊢ ★ ⇝ B)
  → NonVar B
  → zero ∈ᵗ B
  → μ ⊢ ★ ⇝ (`∀ B)
factor-gen-star⇝ (id ★) Bnv ()
factor-gen-star⇝ (_! c ⦃ () ⦄) Bnv z∈B
factor-gen-star⇝ (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ★⇒★ ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star⇝ (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ‵ ι ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star⇝ (？_ ⦃ Gᵍ = ＇ zero ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ⊥-elim (gen-from-var-occurs-impossible⇝ c eq Bnv z∈B)
factor-gen-star⇝ (？_ ⦃ Gᵍ = ＇ zero ⦄ ⦃ ★∼G = ★∼Xᶜ () ⦄ c ⦃ Bns ⦄)
    Bnv z∈B
factor-gen-star⇝ (？_ ⦃ Gᵍ = ＇ suc X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star⇝ (？_ ⦃ Gᵍ = ＇ suc X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄
    (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star⇝ (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) Bnv z∈B =
  ？_ ⦃ Gᵍ = ∀★ ⦄ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c (λ ())) ⦃ nonstar-∀ ⦄
factor-gen-star⇝ (gen_ c ★≢★) Bnv z∈B = ⊥-elim (★≢★ refl)
factor-gen-star⇝ (_♯_ Z ★) () z∈B

subst⇝ : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A B : Ty Δ}
  → SubstEnv⇝ μ ν σ
  → μ ⊢ A ⇝ B
  → ν ⊢ substᵗ σ A ⇝ substᵗ σ B
subst⇝ s (id ★) = id ★
subst⇝ s (id (‵ ι)) = id (‵ ι)
subst⇝ s (id (＇ X)) = ⌈ self (base s) X ⌉
subst⇝ s (c ↦ d) = subst⇝ (flip⇝ s) c ↦ subst⇝ s d
subst⇝ s (∀ᶜ c) = ∀ᶜ (subst⇝ (ext⇝ s) c)
subst⇝ s (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ★⇒★ ⦄ (subst⇝ s c)
    ⦃ tag-source-nonstar⇝ s c ★⇒★ nonvar-fun Ans ⦄
subst⇝ s (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ‵ ι ⦄ (subst⇝ s c)
    ⦃ tag-source-nonstar⇝ s c (‵ ι) nonvar-base Ans ⦄
subst⇝ s (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄) =
  subst-to-star-var⇝ s c eq Ans
subst⇝ s (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄) =
  subst-cross-to-star-var⇝ s c eq Ans
subst⇝ s (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) =
  _! ⦃ Gᵍ = ∀★ ⦄ (subst⇝ s c)
    ⦃ tag-source-nonstar⇝ s c ∀★ nonvar-all Ans ⦄
subst⇝ s (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ★⇒★ ⦄ (subst⇝ s c)
    ⦃ untag-target-nonstar⇝ s c ★⇒★ nonvar-fun Bns ⦄
subst⇝ s (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ‵ ι ⦄ (subst⇝ s c)
    ⦃ untag-target-nonstar⇝ s c (‵ ι) nonvar-base Bns ⦄
subst⇝ s (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄) =
  subst-from-star-var⇝ s c eq Bns
subst⇝ s (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄) =
  subst-cross-from-star-var⇝ s c eq Bns
subst⇝ s (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) =
  ？_ ⦃ Gᵍ = ∀★ ⦄ (subst⇝ s c)
    ⦃ untag-target-nonstar⇝ s c ∀★ nonvar-all Bns ⦄
subst⇝ {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    with substᵗ σ B ≟Ty ★
subst⇝ {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    | no Bσ≢★ =
  inst_ ⦃ substNonVar (extsᵗ σ) Anv ⦄ ⦃ subst-∈ᵗ z∈A var-∈ ⦄
    (subst-right-⇝ (substᵗ-shift σ B) (subst⇝ (inst⇝ s) c)) Bσ≢★
subst⇝ {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    | yes Bσ≡★ =
  subst-right-⇝ (sym Bσ≡★)
    (factor-inst-star⇝
      (subst-right-⇝
        (trans (substᵗ-shift σ B) (cong (renameᵗ suc) Bσ≡★))
        (subst⇝ (inst⇝ s) c))
      (substNonVar (extsᵗ σ) Anv)
      (subst-∈ᵗ z∈A var-∈))
subst⇝ {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    with substᵗ σ A ≟Ty ★
subst⇝ {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    | no Aσ≢★ =
  gen_ ⦃ substNonVar (extsᵗ σ) Bnv ⦄ ⦃ subst-∈ᵗ z∈B var-∈ ⦄
    (subst-left-⇝ (substᵗ-shift σ A) (subst⇝ (gen⇝ s) c)) Aσ≢★
subst⇝ {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    | yes Aσ≡★ =
  subst-left-⇝ (sym Aσ≡★)
    (factor-gen-star⇝
      (subst-left-⇝
        (trans (substᵗ-shift σ A) (cong (renameᵗ suc) Aσ≡★))
        (subst⇝ (gen⇝ s) c))
      (substNonVar (extsᵗ σ) Bnv)
      (subst-∈ᵗ z∈B var-∈))
subst⇝ s bot-elim = bot-elim
subst⇝ s bot-intro = bot-intro
subst⇝ {σ = σ} s (_♯_ X R ⦃ m ⦄) = sealAt (seal-var s X m) (substᵗ σ R)
subst⇝ {σ = σ} s (_♭_ X R ⦃ m ⦄) = unsealAt (seal-var s X m) (substᵗ σ R)
subst⇝ s (∀♯ c) = ∀♯ (subst⇝ (ext⇝ s) c)

-- opening a `∀` at C: the bound variable has mode `X∼X`, so it is
-- never sealed or tagged
open-env⇝ : ∀ {μ : Env∼ Δ} (C : Ty Δ)
  → SubstEnv⇝ (extᵐ μ) μ (singleSubᵗ C)
open-env⇝ C = subst-env⇝ (open-env C) sv ut uc fs cf
  where
  sv : ∀ X → extᵐ _ ‼ X ≡ X♯ → _
  sv zero ()
  sv (suc X) m = X , refl , m

  ut : ∀ X → extᵐ _ ‼ X ≡ X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  ut zero () Z m
  ut (suc X) eq zero ()
  ut (suc X) eq (suc Z) m =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ eq ⦄ (_♭_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  uc : ∀ X → extᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  uc zero () Z m
  uc (suc X) eq zero ()
  uc (suc X) eq (suc Z) m =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᶜ eq ⦄ (_♭_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  fs : ∀ X → extᵐ _ ‼ X ≡ ★∼X → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  fs zero () Z m
  fs (suc X) eq zero ()
  fs (suc X) eq (suc Z) m =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ eq ⦄ (_♯_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  cf : ∀ X → extᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → extᵐ _ ‼ Z ≡ X♯ → _
  cf zero () Z m
  cf (suc X) eq zero ()
  cf (suc X) eq (suc Z) m =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᶜ eq ⦄ (_♯_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

infixl 8 _[_]⇝
_[_]⇝ : ∀ {μ : Env∼ Δ} {A B : Ty (suc Δ)}
  → extᵐ μ ⊢ A ⇝ B
  → (C : Ty Δ)
  → μ ⊢ A [ C ]ᵗ ⇝ B [ C ]ᵗ
c [ C ]⇝ = subst⇝ (open-env⇝ C) c

-- closing an instantiation at `★`: the bound variable has mode `X∼★`
close-inst-env⇝ : ∀ {μ : Env∼ Δ}
  → SubstEnv⇝ (instᵐ μ) μ (singleSubᵗ ★)
close-inst-env⇝ = subst-env⇝ close-inst-env sv ut uc fs cf
  where
  sv : ∀ X → instᵐ _ ‼ X ≡ X♯ → _
  sv zero ()
  sv (suc X) m = X , refl , m

  ut : ∀ X → instᵐ _ ‼ X ≡ X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  ut X eq zero ()
  ut zero eq (suc Z) m = _♭_ Z ★ ⦃ m ⦄
  ut (suc X) eq (suc Z) m =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ eq ⦄ (_♭_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  uc : ∀ X → instᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  uc zero () Z m
  uc (suc X) eq zero ()
  uc (suc X) eq (suc Z) m =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᶜ eq ⦄ (_♭_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  fs : ∀ X → instᵐ _ ‼ X ≡ ★∼X → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  fs zero () Z m
  fs (suc X) eq zero ()
  fs (suc X) eq (suc Z) m =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ eq ⦄ (_♯_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

  cf : ∀ X → instᵐ _ ‼ X ≡ ★∼X∼★ → ∀ Z → instᵐ _ ‼ Z ≡ X♯ → _
  cf zero () Z m
  cf (suc X) eq zero ()
  cf (suc X) eq (suc Z) m =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᶜ eq ⦄ (_♯_ Z (＇ X) ⦃ m ⦄) ⦃ nonstar-X ⦄

close-inst⇝ : ∀ {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
  → instᵐ μ ⊢ A ⇝ ⇑ᵗ B
  → μ ⊢ A [ ★ ]ᵗ ⇝ B
syntax close-inst⇝ c = c [ ★/0 ]⇝

close-inst⇝ {B = B} c =
  subst-right-⇝ (shift-openᵗ B ★) (subst⇝ close-inst-env⇝ c)

------------------------------------------------------------------------
-- Store validity
------------------------------------------------------------------------

-- every seal in the coercion records its variable's representation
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
      {g : Ground G} {G∼★ : μ ⊢ G ∼★} {c : μ ⊢ A ⇝ G} {Ans : NonStar A}
    → Σ ⊢♯ c
    → Σ ⊢♯ _! ⦃ g ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄

  ♯-？ : ∀ {μ : Env∼ Δ} {G B}
      {g : Ground G} {★∼G : μ ⊢★∼ G} {c : μ ⊢ G ⇝ B} {Bns : NonStar B}
    → Σ ⊢♯ c
    → Σ ⊢♯ ？_ ⦃ g ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄

  ♯-inst : ∀ {μ : Env∼ Δ} {A B}
      {Anv : NonVar A} {z∈A : zero ∈ᵗ A}
      {c : instᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
    → store-lift Σ ⊢♯ c
    → Σ ⊢♯ inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★

  ♯-gen : ∀ {μ : Env∼ Δ} {A B}
      {Bnv : NonVar B} {z∈B : zero ∈ᵗ B}
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★}
    → store-lift Σ ⊢♯ c
    → Σ ⊢♯ gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★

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

  ♯-∀♯ : ∀ {μ : Env∼ Δ} {A B} {c : extᵐ μ ⊢ A ⇝ B}
    → store-lift Σ ⊢♯ c
    → Σ ⊢♯ ∀♯ c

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
  〖 X , R ↑ `∀ A 〗 ⦃ m ⦄ = ∀♯ (〖 suc X , ⇑ᵗ R ↑ A 〗 ⦃ m ⦄)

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
    ∀♯ (makeConceal (suc X) (⇑ᵗ R) A ⦃ m ⦄)
