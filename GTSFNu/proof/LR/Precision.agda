module proof.LR.Precision where

-- File Charter:
--   * Two-context type precision for the logical-relation proof of the
--     dynamic gradual guarantee (notes/logrel-dgg.md; designed in
--     notes/denotational-dgg.md, Section 7a).
--     The left (more precise) type lives in Δ and the right one in Δ′.
--   * `Corr Δ Δ′` marks each left variable as
--       pair  paired with a right variable (X ⊑ Y),
--       only  left-only (X ⊑ ★), bound by a left-only `Λ` or `∀⊑`,
--       dead  occurring nowhere, bound by `∀⊑★`,
--       link  linked to an existing right variable Y (`rvar`), bound by
--             `∀⊑ᴸ`: read as paired with Y.
--     A right variable bound by `rvar` stands for a right name that
--     already exists (notes/step2-q-check.md, option Q); no right `∀`
--     binds it, and left binders may be linked to it.  Every other
--     right variable is paired with exactly one left variable.
--   * The rules are `Imprecision`'s, except that `X ⊑ Y` needs a pair,
--     `X ⊑ ★` needs a left-only variable, and `∀⊑` does not shift the
--     right type.  The single-context relation `Imprecision` allows
--     `X ⊑ X` for every variable; that is what admits the `Catchup`
--     counterexample (notes, Section 8, risk 4).
--   * `∀⊑★` has no `NonStar` premise, and there is no separate rule for
--     `∀X.★ ⊑ ★`: it is `∀⊑★ ★⊑★`.  (`Imprecision` splits the two.)
--   * `∀⊑ᴸ` is `∀⊑` with the bound variable linked to an `rvar` Y
--     instead of compared with `★` (notes/step2-q-check.md).
--   * How it sits inside `Imprecision` is in `proof.LR.PrecisionImp`
--     (for correspondences without `rvar`).
--   * `NoRv Φ`: Φ has no `rvar` or `link`; elaboration, `PrecisionImp`
--     and the reveal of a type application work under it.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.Unit using (⊤)
open import Data.Nat using (ℕ) renaming (zero to zeroℕ; suc to sucℕ)

open import Types

------------------------------------------------------------------------
-- Variable correspondences
------------------------------------------------------------------------

data Corr : TyCtx → TyCtx → Set where
  []   : Corr zeroℕ zeroℕ
  pair : ∀ {Δ Δ′} → Corr Δ Δ′ → Corr (sucℕ Δ) (sucℕ Δ′)
  only : ∀ {Δ Δ′} → Corr Δ Δ′ → Corr (sucℕ Δ) Δ′
  dead : ∀ {Δ Δ′} → Corr Δ Δ′ → Corr (sucℕ Δ) Δ′
  -- X left-only against a right variable that nothing pairs: the
  -- source of the cast lemma's case 7, where Y is bound by the right's
  -- `gen` (notes/logrel-dgg.md, "The cast lemma over two
  -- correspondences"); no precision rule binds it
  gonly : ∀ {Δ Δ′} → Corr Δ Δ′ → Corr (sucℕ Δ) (sucℕ Δ′)
  -- a right variable bound to a right name that already exists
  rvar : ∀ {Δ Δ′} → Corr Δ Δ′ → Corr Δ (sucℕ Δ′)
  -- a left variable linked to the existing right variable Y
  link : ∀ {Δ Δ′} → TyVar Δ′ → Corr Δ Δ′ → Corr (sucℕ Δ) Δ′

infix 4 _∋_↔_ _∋_only

-- X is paired with Y
data _∋_↔_ : ∀ {Δ Δ′} → Corr Δ Δ′ → TyVar Δ → TyVar Δ′ → Set where
  ↔-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → pair Φ ∋ zero ↔ zero
  ↔-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X ↔ Y → pair Φ ∋ suc X ↔ suc Y
  ↔-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X ↔ Y → only Φ ∋ suc X ↔ Y
  ↔-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X ↔ Y → dead Φ ∋ suc X ↔ Y
  ↔-gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X ↔ Y → gonly Φ ∋ suc X ↔ suc Y
  ↔-rvar : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X ↔ Y → rvar Φ ∋ X ↔ suc Y
  ↔-link-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y} → link Y Φ ∋ zero ↔ Y
  ↔-link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y Y′}
    → Φ ∋ X ↔ Y → link Y′ Φ ∋ suc X ↔ Y

-- X is left-only
data _∋_only : ∀ {Δ Δ′} → Corr Δ Δ′ → TyVar Δ → Set where
  only-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → only Φ ∋ zero only
  only-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X only → pair Φ ∋ suc X only
  only-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X only → only Φ ∋ suc X only
  only-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X only → dead Φ ∋ suc X only
  only-gonly-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → gonly Φ ∋ zero only
  only-gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X only → gonly Φ ∋ suc X only
  only-rvar : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X only → rvar Φ ∋ X only
  only-link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
    → Φ ∋ X only → link Y Φ ∋ suc X only

infix 4 _∋_orphan _∋_rv

-- Y is paired with nothing (bound by `gonly`)
data _∋_orphan : ∀ {Δ Δ′} → Corr Δ Δ′ → TyVar Δ′ → Set where
  orph-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → gonly Φ ∋ zero orphan
  orph-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y orphan → pair Φ ∋ suc Y orphan
  orph-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y orphan → only Φ ∋ Y orphan
  orph-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y orphan → dead Φ ∋ Y orphan
  orph-gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y orphan → gonly Φ ∋ suc Y orphan
  orph-rvar : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y orphan → rvar Φ ∋ suc Y orphan
  orph-link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y Y′}
    → Φ ∋ Y orphan → link Y′ Φ ∋ Y orphan

-- Y is bound by `rvar`: a left `∀` may be linked to it
data _∋_rv : ∀ {Δ Δ′} → Corr Δ Δ′ → TyVar Δ′ → Set where
  rv-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → rvar Φ ∋ zero rv
  rv-rvar : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y rv → rvar Φ ∋ suc Y rv
  rv-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y rv → pair Φ ∋ suc Y rv
  rv-gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y rv → gonly Φ ∋ suc Y rv
  rv-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y rv → only Φ ∋ Y rv
  rv-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y}
    → Φ ∋ Y rv → dead Φ ∋ Y rv
  rv-link : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y Y′}
    → Φ ∋ Y rv → link Y′ Φ ∋ Y rv

-- a correspondence without `rvar` or `link`; it computes, so for a
-- concrete correspondence it is `⊤` or `⊥`
NoRv : ∀ {Δ Δ′} → Corr Δ Δ′ → Set
NoRv [] = ⊤
NoRv (pair Φ) = NoRv Φ
NoRv (only Φ) = NoRv Φ
NoRv (dead Φ) = NoRv Φ
NoRv (gonly Φ) = NoRv Φ
NoRv (rvar Φ) = ⊥
NoRv (link Y Φ) = ⊥

rv-noRv : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y} → ⦃ NoRv Φ ⦄ → Φ ∋ Y rv → ⊥
rv-noRv ⦃ () ⦄ rv-here
rv-noRv ⦃ () ⦄ (rv-rvar y)
rv-noRv (rv-pair y) = rv-noRv y
rv-noRv (rv-gonly y) = rv-noRv y
rv-noRv (rv-only y) = rv-noRv y
rv-noRv (rv-dead y) = rv-noRv y
rv-noRv ⦃ () ⦄ (rv-link y)

------------------------------------------------------------------------
-- Two-context type precision
------------------------------------------------------------------------

infix 4 _⊢_⊑_

data _⊢_⊑_ {Δ Δ′ : TyCtx} (Φ : Corr Δ Δ′) : Ty Δ → Ty Δ′ → Set where

  ★⊑★ :
      -------------
      Φ ⊢ ★ ⊑ ★

  ι⊑ι : ∀ {ι}
      ---------------------
    → Φ ⊢ ‵ ι ⊑ ‵ ι

  X⊑Y : ∀ {X Y}
    → Φ ∋ X ↔ Y
      -------------------
    → Φ ⊢ ＇ X ⊑ ＇ Y

  ⇒⊑⇒ : ∀ {A A′ B B′}
    → Φ ⊢ A ⊑ A′
    → Φ ⊢ B ⊑ B′
      ---------------------------
    → Φ ⊢ A ⇒ B ⊑ A′ ⇒ B′

  ∀⊑∀ : ∀ {A B}
    → pair Φ ⊢ A ⊑ B
      -----------------------
    → Φ ⊢ `∀ A ⊑ `∀ B

  ⇒⊑★ : ∀ {A B}
    → Φ ⊢ A ⊑ ★
    → Φ ⊢ B ⊑ ★
      -----------------
    → Φ ⊢ A ⇒ B ⊑ ★

  ι⊑★ : ∀ {ι}
      ---------------
    → Φ ⊢ ‵ ι ⊑ ★

  X⊑★ : ∀ {X}
    → Φ ∋ X only
      ----------------
    → Φ ⊢ ＇ X ⊑ ★

  ∀⊑ : ∀ {A B}
    → NonVar A
    → zero ∈ᵗ A
    → only Φ ⊢ A ⊑ B
      ---------------------------
    → Φ ⊢ `∀ A ⊑ B

  -- the bound variable linked to the existing right variable Y
  ∀⊑ᴸ : ∀ {A B Y}
    → Φ ∋ Y rv
    → NonVar A
    → zero ∈ᵗ A
    → link Y Φ ⊢ A ⊑ B
      ---------------------------
    → Φ ⊢ `∀ A ⊑ B

  ∀⊑★ : ∀ {A}
    → dead Φ ⊢ A ⊑ ★
      -----------------
    → Φ ⊢ `∀ A ⊑ ★

  bot-elim :
      --------------------------------
      Φ ⊢ `∀ (＇ zero) ⊑ `∀ ★

  bot⊑★ :
      ---------------------------
      Φ ⊢ `∀ (＇ zero) ⊑ ★
