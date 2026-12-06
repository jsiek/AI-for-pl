module proof.LR.Precision where

-- File Charter:
--   * Two-context type precision for the logical-relation proof of the
--     dynamic gradual guarantee (notes/logrel-dgg.md; designed in
--     notes/denotational-dgg.md, Section 7a).
--     The left (more precise) type lives in Δ and the right one in Δ′.
--   * `Corr Δ Δ′` marks each left variable as
--       pair  paired with a right variable (X ⊑ Y),
--       only  left-only (X ⊑ ★), bound by a left-only `Λ` or `∀⊑`,
--       dead  occurring nowhere, bound by `∀⊑★`.
--     Every right variable is paired with exactly one left variable.
--   * The rules are `Imprecision`'s, except that `X ⊑ Y` needs a pair,
--     `X ⊑ ★` needs a left-only variable, and `∀⊑` does not shift the
--     right type.  The single-context relation `Imprecision` allows
--     `X ⊑ X` for every variable; that is what admits the `Catchup`
--     counterexample (notes, Section 8, risk 4).
--   * `embedᶜ Φ` embeds the right context into the left one, and
--     `impEnvᶜ Φ` is the single-context environment that `Φ` refines.
--   * Two-context precision is contained in `Imprecision`: `forget`
--     maps a derivation of `Φ ⊢ A ⊑ B` to one of
--     `impEnvᶜ Φ ⊢ A ⊑ B′`, where `B′` is `B` embedded into the left
--     context.  Every rule maps to the `Imprecision` rule of the same
--     name; `X ⊑ Y` maps to `X⊑X`.
--   * The converse, for right types that avoid the left-only variables,
--     is what elaboration uses (`proof.LR.Elaboration`).
--   * Also: `Imprecision` is invariant under pointwise-equal
--     environments.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ) renaming (zero to zeroℕ; suc to sucℕ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency using (_↪ᵗ_; empty; keep; skip; toRenameᵗ)
open import Imprecision using (ImpEnv; VarImp; X⊑X; X⊑★)
import Imprecision as I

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

infix 4 _∋_orphan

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

-- the embedding of the right context into the left one
embedᶜ : ∀ {Δ Δ′} → Corr Δ Δ′ → Δ′ ↪ᵗ Δ
embedᶜ [] = empty
embedᶜ (pair Φ) = keep (embedᶜ Φ)
embedᶜ (only Φ) = skip (embedᶜ Φ)
embedᶜ (dead Φ) = skip (embedᶜ Φ)
embedᶜ (gonly Φ) = keep (embedᶜ Φ)

-- the single-context environment that Φ refines
impEnvᶜ : ∀ {Δ Δ′} → Corr Δ Δ′ → ImpEnv Δ
impEnvᶜ (pair Φ) zero = X⊑X
impEnvᶜ (pair Φ) (suc X) = impEnvᶜ Φ X
impEnvᶜ (only Φ) zero = X⊑★
impEnvᶜ (only Φ) (suc X) = impEnvᶜ Φ X
impEnvᶜ (dead Φ) zero = X⊑X
impEnvᶜ (dead Φ) (suc X) = impEnvᶜ Φ X
impEnvᶜ (gonly Φ) zero = X⊑★
impEnvᶜ (gonly Φ) (suc X) = impEnvᶜ Φ X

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

  ∀★⊑★ :
      ------------------
      Φ ⊢ `∀ ★ ⊑ ★

  ∀⊑★ : ∀ {A}
    → NonStar A
    → dead Φ ⊢ A ⊑ ★
      -----------------
    → Φ ⊢ `∀ A ⊑ ★

  bot-elim :
      --------------------------------
      Φ ⊢ `∀ (＇ zero) ⊑ `∀ ★

  bot⊑★ :
      ---------------------------
      Φ ⊢ `∀ (＇ zero) ⊑ ★

------------------------------------------------------------------------
-- Environment transport for Imprecision
------------------------------------------------------------------------

private
  ext-pointwise : ∀ {Δ} {μ ν : I.ImpEnv Δ} (v : I.VarImp)
    → (∀ X → μ X ≡ ν X)
    → ∀ X → I.extendᵐ v μ X ≡ I.extendᵐ v ν X
  ext-pointwise v eq zero = refl
  ext-pointwise v eq (suc X) = eq X

imp-transport : ∀ {Δ} {μ ν : I.ImpEnv Δ} {A B : Ty Δ}
  → (∀ X → μ X ≡ ν X)
  → μ I.⊢ A ⊑ B → ν I.⊢ A ⊑ B
imp-transport eq I.★⊑★ = I.★⊑★
imp-transport eq I.ι⊑ι = I.ι⊑ι
imp-transport eq I.X⊑X = I.X⊑X
imp-transport eq (I.⇒⊑⇒ p q) = I.⇒⊑⇒ (imp-transport eq p) (imp-transport eq q)
imp-transport eq (I.∀⊑∀ p) = I.∀⊑∀ (imp-transport (ext-pointwise I.X⊑X eq) p)
imp-transport eq (I.⇒⊑★ p q) = I.⇒⊑★ (imp-transport eq p) (imp-transport eq q)
imp-transport eq I.ι⊑★ = I.ι⊑★
imp-transport eq (I.X⊑★ {X = X} e) = I.X⊑★ (trans (sym (eq X)) e)
imp-transport eq (I.∀⊑ Anv z p) =
  I.∀⊑ Anv z (imp-transport (ext-pointwise I.X⊑★ eq) p)
imp-transport eq I.∀★⊑★ = I.∀★⊑★
imp-transport eq (I.∀⊑★ Ans p) =
  I.∀⊑★ Ans (imp-transport (ext-pointwise I.X⊑X eq) p)
imp-transport eq I.bot-elim = I.bot-elim
imp-transport eq I.bot⊑★ = I.bot⊑★

------------------------------------------------------------------------
-- The correspondence and its embedding
------------------------------------------------------------------------

embed : ∀ {Δ Δ′} → Corr Δ Δ′ → Δ′ ⇒ʳ Δ
embed Φ = toRenameᵗ (embedᶜ Φ)

embed-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
  → Φ ∋ X ↔ Y → embed Φ Y ≡ X
embed-pair ↔-here = refl
embed-pair (↔-pair x) = cong suc (embed-pair x)
embed-pair (↔-only x) = cong suc (embed-pair x)
embed-pair (↔-dead x) = cong suc (embed-pair x)
embed-pair (↔-gonly x) = cong suc (embed-pair x)

impEnv-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
  → Φ ∋ X only → impEnvᶜ Φ X ≡ I.X⊑★
impEnv-only only-here = refl
impEnv-only (only-pair x) = impEnv-only x
impEnv-only (only-only x) = impEnv-only x
impEnv-only (only-dead x) = impEnv-only x
impEnv-only only-gonly-here = refl
impEnv-only (only-gonly x) = impEnv-only x

impEnv-pair : ∀ {Δ Δ′} (Φ : Corr Δ Δ′)
  → ∀ X → impEnvᶜ (pair Φ) X ≡ I.extᵐ (impEnvᶜ Φ) X
impEnv-pair Φ zero = refl
impEnv-pair Φ (suc X) = refl

impEnv-only-ext : ∀ {Δ Δ′} (Φ : Corr Δ Δ′)
  → ∀ X → impEnvᶜ (only Φ) X ≡ I.instᵐ (impEnvᶜ Φ) X
impEnv-only-ext Φ zero = refl
impEnv-only-ext Φ (suc X) = refl

impEnv-dead : ∀ {Δ Δ′} (Φ : Corr Δ Δ′)
  → ∀ X → impEnvᶜ (dead Φ) X ≡ I.extᵐ (impEnvᶜ Φ) X
impEnv-dead Φ zero = refl
impEnv-dead Φ (suc X) = refl

embed-keep : ∀ {Δ Δ′} (Φ : Corr Δ Δ′) (B : Ty (sucℕ Δ′))
  → renameᵗ (embed (pair Φ)) B ≡ renameᵗ (extᵗ (embed Φ)) B
embed-keep Φ B = renameᵗ-cong B pointwise
  where
  pointwise : ∀ X → embed (pair Φ) X ≡ extᵗ (embed Φ) X
  pointwise zero = refl
  pointwise (suc X) = refl

------------------------------------------------------------------------
-- Containment
------------------------------------------------------------------------

forget : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty Δ} {B : Ty Δ′}
  → Φ ⊢ A ⊑ B
  → impEnvᶜ Φ I.⊢ A ⊑ renameᵗ (embed Φ) B
forget ★⊑★ = I.★⊑★
forget ι⊑ι = I.ι⊑ι
forget (X⊑Y x) rewrite embed-pair x = I.X⊑X
forget (⇒⊑⇒ p q) = I.⇒⊑⇒ (forget p) (forget q)
forget {Φ = Φ} {B = `∀ B} (∀⊑∀ p) =
  I.∀⊑∀ (subst (λ T → _ I.⊢ _ ⊑ T) (embed-keep Φ B)
    (imp-transport (impEnv-pair Φ) (forget p)))
forget (⇒⊑★ p q) = I.⇒⊑★ (forget p) (forget q)
forget ι⊑★ = I.ι⊑★
forget (X⊑★ x) = I.X⊑★ (impEnv-only x)
forget {Φ = Φ} {B = B} (∀⊑ Anv z p) =
  I.∀⊑ Anv z (subst (λ T → _ I.⊢ _ ⊑ T)
    (trans (renameᵗ-cong B (λ X → refl))
      (sym (renameᵗ-comp (embed Φ) suc B)))
    (imp-transport (impEnv-only-ext Φ) (forget p)))
forget ∀★⊑★ = I.∀★⊑★
forget {Φ = Φ} (∀⊑★ Ans p) =
  I.∀⊑★ Ans (imp-transport (impEnv-dead Φ) (forget p))
forget bot-elim = I.bot-elim
forget bot⊑★ = I.bot⊑★

------------------------------------------------------------------------
-- The converse
------------------------------------------------------------------------

-- The right type is the embedding of a type B″ of the right context, so
-- it never mentions a left-only variable.  `back` reads an Imprecision
-- derivation as a two-context one, rule by rule.  Its structural clauses
-- use the equation only through projections, so they compute on any
-- equation proof.

-- an environment that a correspondence refines, the correspondence
-- having no right variable that nothing pairs (`gonly` belongs to the
-- cast lemma, not to elaboration)
record EnvOf {Δ Δ′} (μ : I.ImpEnv Δ) (Φ : Corr Δ Δ′) : Set where
  constructor envOf
  field
    atX : ∀ X → μ X ≡ impEnvᶜ Φ X
    noOrph : ∀ {Y} → Φ ∋ Y orphan → ⊥

open EnvOf public

pair-from-embed : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y}
  → (∀ {Y} → Φ ∋ Y orphan → ⊥) → embed Φ Y ≡ X → Φ ∋ X ↔ Y
pair-from-embed {Φ = pair Φ} {Y = zero} no refl = ↔-here
pair-from-embed {Φ = pair Φ} {Y = suc Y} no refl =
  ↔-pair (pair-from-embed (λ o → no (orph-pair o)) refl)
pair-from-embed {Φ = only Φ} no refl =
  ↔-only (pair-from-embed (λ o → no (orph-only o)) refl)
pair-from-embed {Φ = dead Φ} no refl =
  ↔-dead (pair-from-embed (λ o → no (orph-dead o)) refl)
pair-from-embed {Φ = gonly Φ} {Y = zero} no refl = ⊥-elim (no orph-here)
pair-from-embed {Φ = gonly Φ} {Y = suc Y} no refl =
  ↔-gonly (pair-from-embed (λ o → no (orph-gonly o)) refl)

only-from-env : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
  → impEnvᶜ Φ X ≡ I.X⊑★ → Φ ∋ X only
only-from-env {Φ = pair Φ} {X = zero} ()
only-from-env {Φ = pair Φ} {X = suc X} e = only-pair (only-from-env e)
only-from-env {Φ = only Φ} {X = zero} e = only-here
only-from-env {Φ = only Φ} {X = suc X} e = only-only (only-from-env e)
only-from-env {Φ = dead Φ} {X = zero} ()
only-from-env {Φ = dead Φ} {X = suc X} e = only-dead (only-from-env e)
only-from-env {Φ = gonly Φ} {X = zero} e = only-gonly-here
only-from-env {Φ = gonly Φ} {X = suc X} e = only-gonly (only-from-env e)

ty-⇒-inj₁ : ∀ {Δ} {A B A′ B′ : Ty Δ} → A ⇒ B ≡ A′ ⇒ B′ → A ≡ A′
ty-⇒-inj₁ refl = refl

ty-⇒-inj₂ : ∀ {Δ} {A B A′ B′ : Ty Δ} → A ⇒ B ≡ A′ ⇒ B′ → B ≡ B′
ty-⇒-inj₂ refl = refl

ty-var-inj : ∀ {Δ} {X Y : TyVar Δ} → _≡_ {A = Ty Δ} (＇ X) (＇ Y) → X ≡ Y
ty-var-inj refl = refl

ty-∀-inj : ∀ {Δ} {A B : Ty (sucℕ Δ)} → `∀ A ≡ `∀ B → A ≡ B
ty-∀-inj refl = refl

-- equations for the embedding under binders
embed-under-pair : ∀ {Δ Δ′} (Φ : Corr Δ Δ′) {B : Ty (sucℕ Δ)}
    (B″ : Ty (sucℕ Δ′))
  → `∀ B ≡ renameᵗ (embed Φ) (`∀ B″)
  → B ≡ renameᵗ (embed (pair Φ)) B″
embed-under-pair Φ B″ eq = trans (ty-∀-inj eq) (sym (embed-keep Φ B″))

embed-under-only : ∀ {Δ Δ′} (Φ : Corr Δ Δ′) {B : Ty Δ} (B″ : Ty Δ′)
  → B ≡ renameᵗ (embed Φ) B″
  → ⇑ᵗ B ≡ renameᵗ (embed (only Φ)) B″
embed-under-only Φ B″ eq =
  trans (cong ⇑ᵗ eq)
    (trans (renameᵗ-comp (embed Φ) suc B″)
      (renameᵗ-cong B″ (λ X → refl)))

env-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {μ : I.ImpEnv Δ}
  → EnvOf μ Φ → EnvOf (I.extᵐ μ) (pair Φ)
atX (env-pair eqμ) zero = refl
atX (env-pair eqμ) (suc X) = atX eqμ X
noOrph (env-pair eqμ) (orph-pair o) = noOrph eqμ o

env-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {μ : I.ImpEnv Δ}
  → EnvOf μ Φ → EnvOf (I.instᵐ μ) (only Φ)
atX (env-only eqμ) zero = refl
atX (env-only eqμ) (suc X) = atX eqμ X
noOrph (env-only eqμ) (orph-only o) = noOrph eqμ o

env-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {μ : I.ImpEnv Δ}
  → EnvOf μ Φ → EnvOf (I.extᵐ μ) (dead Φ)
atX (env-dead eqμ) zero = refl
atX (env-dead eqμ) (suc X) = atX eqμ X
noOrph (env-dead eqμ) (orph-dead o) = noOrph eqμ o

back : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {μ : I.ImpEnv Δ} {A B : Ty Δ}
  → EnvOf μ Φ
  → μ I.⊢ A ⊑ B
  → (B″ : Ty Δ′)
  → B ≡ renameᵗ (embed Φ) B″
  → Φ ⊢ A ⊑ B″
back eqμ I.★⊑★ ★ eq = ★⊑★
back eqμ I.★⊑★ (＇ Y) ()
back eqμ I.★⊑★ (‵ ι) ()
back eqμ I.★⊑★ (B₁ ⇒ B₂) ()
back eqμ I.★⊑★ (`∀ B₀) ()
back eqμ I.ι⊑ι (‵ ι) refl = ι⊑ι
back eqμ I.ι⊑ι (＇ Y) ()
back eqμ I.ι⊑ι ★ ()
back eqμ I.ι⊑ι (B₁ ⇒ B₂) ()
back eqμ I.ι⊑ι (`∀ B₀) ()
back eqμ I.X⊑X (＇ Y) eq =
  X⊑Y (pair-from-embed (noOrph eqμ) (sym (ty-var-inj eq)))
back eqμ I.X⊑X (‵ ι) ()
back eqμ I.X⊑X ★ ()
back eqμ I.X⊑X (B₁ ⇒ B₂) ()
back eqμ I.X⊑X (`∀ B₀) ()
back eqμ (I.⇒⊑⇒ p q) (B₁ ⇒ B₂) eq =
  ⇒⊑⇒ (back eqμ p B₁ (ty-⇒-inj₁ eq)) (back eqμ q B₂ (ty-⇒-inj₂ eq))
back eqμ (I.⇒⊑⇒ p q) (＇ Y) ()
back eqμ (I.⇒⊑⇒ p q) (‵ ι) ()
back eqμ (I.⇒⊑⇒ p q) ★ ()
back eqμ (I.⇒⊑⇒ p q) (`∀ B₀) ()
back {Φ = Φ} eqμ (I.∀⊑∀ p) (`∀ B₀) eq =
  ∀⊑∀ (back (env-pair eqμ) p B₀ (embed-under-pair Φ B₀ eq))
back eqμ (I.∀⊑∀ p) (＇ Y) ()
back eqμ (I.∀⊑∀ p) (‵ ι) ()
back eqμ (I.∀⊑∀ p) ★ ()
back eqμ (I.∀⊑∀ p) (B₁ ⇒ B₂) ()
back eqμ (I.⇒⊑★ p q) ★ eq = ⇒⊑★ (back eqμ p ★ refl) (back eqμ q ★ refl)
back eqμ (I.⇒⊑★ p q) (＇ Y) ()
back eqμ (I.⇒⊑★ p q) (‵ ι) ()
back eqμ (I.⇒⊑★ p q) (B₁ ⇒ B₂) ()
back eqμ (I.⇒⊑★ p q) (`∀ B₀) ()
back eqμ I.ι⊑★ ★ eq = ι⊑★
back eqμ I.ι⊑★ (＇ Y) ()
back eqμ I.ι⊑★ (‵ ι) ()
back eqμ I.ι⊑★ (B₁ ⇒ B₂) ()
back eqμ I.ι⊑★ (`∀ B₀) ()
back eqμ (I.X⊑★ {X = X} e) ★ eq =
  X⊑★ (only-from-env (trans (sym (atX eqμ X)) e))
back eqμ (I.X⊑★ e) (＇ Y) ()
back eqμ (I.X⊑★ e) (‵ ι) ()
back eqμ (I.X⊑★ e) (B₁ ⇒ B₂) ()
back eqμ (I.X⊑★ e) (`∀ B₀) ()
back {Φ = Φ} eqμ (I.∀⊑ Anv z p) B″ eq =
  ∀⊑ Anv z (back (env-only eqμ) p B″ (embed-under-only Φ B″ eq))
back eqμ I.∀★⊑★ ★ eq = ∀★⊑★
back eqμ I.∀★⊑★ (＇ Y) ()
back eqμ I.∀★⊑★ (‵ ι) ()
back eqμ I.∀★⊑★ (B₁ ⇒ B₂) ()
back eqμ I.∀★⊑★ (`∀ B₀) ()
back eqμ (I.∀⊑★ Ans p) ★ eq = ∀⊑★ Ans (back (env-dead eqμ) p ★ refl)
back eqμ (I.∀⊑★ Ans p) (＇ Y) ()
back eqμ (I.∀⊑★ Ans p) (‵ ι) ()
back eqμ (I.∀⊑★ Ans p) (B₁ ⇒ B₂) ()
back eqμ (I.∀⊑★ Ans p) (`∀ B₀) ()
back eqμ I.bot-elim (`∀ ★) eq = bot-elim
back eqμ I.bot-elim (`∀ (＇ Y)) ()
back eqμ I.bot-elim (`∀ (‵ ι)) ()
back eqμ I.bot-elim (`∀ (B₁ ⇒ B₂)) ()
back eqμ I.bot-elim (`∀ (`∀ B₀)) ()
back eqμ I.bot-elim (＇ Y) ()
back eqμ I.bot-elim (‵ ι) ()
back eqμ I.bot-elim ★ ()
back eqμ I.bot-elim (B₁ ⇒ B₂) ()
back eqμ I.bot⊑★ ★ eq = bot⊑★
back eqμ I.bot⊑★ (＇ Y) ()
back eqμ I.bot⊑★ (‵ ι) ()
back eqμ I.bot⊑★ (B₁ ⇒ B₂) ()
back eqμ I.bot⊑★ (`∀ B₀) ()

------------------------------------------------------------------------
-- Reflexive precision
------------------------------------------------------------------------

-- every type variable paired with itself
diag : (Δ : TyCtx) → Corr Δ Δ
diag zeroℕ = []
diag (sucℕ Δ) = pair (diag Δ)

diag∋ : ∀ {Δ} (X : TyVar Δ) → diag Δ ∋ X ↔ X
diag∋ {sucℕ Δ} zero = ↔-here
diag∋ {sucℕ Δ} (suc X) = ↔-pair (diag∋ X)

-- the reflexive derivation
reflᵖ : ∀ {Δ} (A : Ty Δ) → diag Δ ⊢ A ⊑ A
reflᵖ (＇ X) = X⊑Y (diag∋ X)
reflᵖ (‵ ι) = ι⊑ι
reflᵖ ★ = ★⊑★
reflᵖ (A ⇒ B) = ⇒⊑⇒ (reflᵖ A) (reflᵖ B)
reflᵖ (`∀ A) = ∀⊑∀ (reflᵖ A)
