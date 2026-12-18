module proof.LR.PrecisionUnique where

-- File Charter:
--   * Two-context precision derivations are unique (notes/logrel-dgg.md,
--     Section 6.9, item 4).  The rules `•⊑•` and `•⊑` of
--     `proof.LR.CastPrecision` carry a derivation of the substituted types as
--     a premise; the substitution lemma produces a particular one, and
--     uniqueness says it is the premise.
--   * The proof is by induction on both derivations.  The four `∀` rules
--     `∀⊑∀`, `∀⊑`, `∀⊑ᴸ` and `∀⊑★` can derive the same types; each such
--     pair is refuted by the position of the binder, which occurs in the
--     left body.  Example: `∀X.X→X ⊑ ∀Y.Y→Y` by `∀⊑∀` puts the right
--     binder at the domain, where `∀⊑` would need a `★`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong)

open import Types
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (only★; ∀⊑ᴸ★⊥)
open import proof.LR.Positions using (∈→at; at★; unall; at-unique; pair→;
  only⊑; at-all)
import proof.Imprecision as PI

↔-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y} (x y : Φ ∋ X ↔ Y) → x ≡ y
↔-unique ↔-here ↔-here = refl
↔-unique (↔-pair x) (↔-pair y) = cong ↔-pair (↔-unique x y)
↔-unique (↔-only x) (↔-only y) = cong ↔-only (↔-unique x y)
↔-unique (↔-dead x) (↔-dead y) = cong ↔-dead (↔-unique x y)
↔-unique (↔-gonly x) (↔-gonly y) = cong ↔-gonly (↔-unique x y)
↔-unique (↔-rvar x) (↔-rvar y) = cong ↔-rvar (↔-unique x y)
↔-unique ↔-link-here ↔-link-here = refl
↔-unique (↔-link x) (↔-link y) = cong ↔-link (↔-unique x y)

only-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X} (x y : Φ ∋ X only) → x ≡ y
only-unique only-here only-here = refl
only-unique (only-pair x) (only-pair y) = cong only-pair (only-unique x y)
only-unique (only-only x) (only-only y) = cong only-only (only-unique x y)
only-unique (only-dead x) (only-dead y) = cong only-dead (only-unique x y)
only-unique only-gonly-here only-gonly-here = refl
only-unique (only-gonly x) (only-gonly y) = cong only-gonly (only-unique x y)
only-unique (only-rvar x) (only-rvar y) = cong only-rvar (only-unique x y)
only-unique (only-link x) (only-link y) = cong only-link (only-unique x y)

rv-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {Y} (x y : Φ ∋ Y rv) → x ≡ y
rv-unique rv-here rv-here = refl
rv-unique (rv-rvar x) (rv-rvar y) = cong rv-rvar (rv-unique x y)
rv-unique (rv-pair x) (rv-pair y) = cong rv-pair (rv-unique x y)
rv-unique (rv-gonly x) (rv-gonly y) = cong rv-gonly (rv-unique x y)
rv-unique (rv-only x) (rv-only y) = cong rv-only (rv-unique x y)
rv-unique (rv-dead x) (rv-dead y) = cong rv-dead (rv-unique x y)
rv-unique (rv-link x) (rv-link y) = cong rv-link (rv-unique x y)

-- the binder's position, read through each `∀` rule
private
  variable
    Δ Δ′ : TyCtx

  -- `∀⊑∀` puts the right binder there, `∀⊑` a `★`
  pairOnly : ∀ {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B → only Φ ⊢ A ⊑ `∀ B → zero ∈ᵗ A → ⊥
  pairOnly p q z with ∈→at z
  pairOnly p q z | π , i = at★ (pair→ p ↔-here i) (unall (only⊑ q only-here i))

  -- `∀⊑∀` puts the right binder there, `∀⊑ᴸ` its link
  pairLink : ∀ {Φ : Corr Δ Δ′} {A B Y}
    → pair Φ ⊢ A ⊑ B → link Y Φ ⊢ A ⊑ `∀ B → zero ∈ᵗ A → ⊥
  pairLink p q z with ∈→at z
  pairLink p q z | π , i with pair→ q ↔-link-here i
  pairLink p q z | π , i | at-all j with at-unique (pair→ p ↔-here i) j
  pairLink p q z | π , i | at-all j | ()

  -- `∀⊑` puts a `★` there, `∀⊑ᴸ` the link
  onlyLink : ∀ {Φ : Corr Δ Δ′} {A B Y}
    → only Φ ⊢ A ⊑ B → link Y Φ ⊢ A ⊑ B → zero ∈ᵗ A → ⊥
  onlyLink p q z with ∈→at z
  onlyLink p q z | π , i = at★ (pair→ q ↔-link-here i) (only⊑ p only-here i)

  -- two links put their targets there
  linkLink : ∀ {Φ : Corr Δ Δ′} {A B Y Y′}
    → link Y Φ ⊢ A ⊑ B → link Y′ Φ ⊢ A ⊑ B → zero ∈ᵗ A → Y ≡ Y′
  linkLink p q z with ∈→at z
  linkLink p q z | π , i =
    at-unique (pair→ p ↔-link-here i) (pair→ q ↔-link-here i)

  -- a dead binder does not occur
  deadIn : ∀ {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → zero ∈ᵗ A → ⊥
  deadIn q z with only★ q z
  deadIn q z | ()

⊑-unique : ∀ {Φ : Corr Δ Δ′} {A B} (p q : Φ ⊢ A ⊑ B) → p ≡ q
⊑-unique ★⊑★ ★⊑★ = refl
⊑-unique ι⊑ι ι⊑ι = refl
⊑-unique (X⊑Y x) (X⊑Y y) = cong X⊑Y (↔-unique x y)
⊑-unique (⇒⊑⇒ p q) (⇒⊑⇒ p′ q′)
    rewrite ⊑-unique p p′
          | ⊑-unique q q′ =
  refl
⊑-unique (∀⊑∀ p) (∀⊑∀ p′) = cong ∀⊑∀ (⊑-unique p p′)
⊑-unique (∀⊑∀ p) (∀⊑ a z q) = ⊥-elim (pairOnly p q z)
⊑-unique (∀⊑∀ p) (∀⊑ᴸ y a z q) = ⊥-elim (pairLink p q z)
⊑-unique (∀⊑∀ (X⊑★ ())) bot-elim
⊑-unique (⇒⊑★ p q) (⇒⊑★ p′ q′)
    rewrite ⊑-unique p p′
          | ⊑-unique q q′ =
  refl
⊑-unique ι⊑★ ι⊑★ = refl
⊑-unique (X⊑★ x) (X⊑★ y) = cong X⊑★ (only-unique x y)
⊑-unique (∀⊑ a z p) (∀⊑∀ q) = ⊥-elim (pairOnly q p z)
⊑-unique (∀⊑ a z p) (∀⊑ a′ z′ p′)
    rewrite nonVar-unique a a′
          | PI.∈ᵗ-unique z z′
          | ⊑-unique p p′ =
  refl
⊑-unique (∀⊑ a z p) (∀⊑ᴸ y a′ z′ q) = ⊥-elim (onlyLink p q z)
⊑-unique (∀⊑ a z p) (∀⊑★ q) = ⊥-elim (deadIn q z)
⊑-unique (∀⊑ () z p) bot-elim
⊑-unique (∀⊑ () z p) bot⊑★
⊑-unique (∀⊑ᴸ y a z p) (∀⊑∀ q) = ⊥-elim (pairLink q p z)
⊑-unique (∀⊑ᴸ y a z p) (∀⊑ a′ z′ q) = ⊥-elim (onlyLink q p z)
⊑-unique (∀⊑ᴸ {Y = Y} y a z p) (∀⊑ᴸ {Y = Y′} y′ a′ z′ p′)
    with linkLink p p′ z
⊑-unique (∀⊑ᴸ {Y = Y} y a z p) (∀⊑ᴸ {Y = Y} y′ a′ z′ p′) | refl
    rewrite nonVar-unique a a′
          | PI.∈ᵗ-unique z z′
          | rv-unique y y′
          | ⊑-unique p p′ =
  refl
⊑-unique (∀⊑ᴸ y a z p) (∀⊑★ q) = ⊥-elim (∀⊑ᴸ★⊥ z p)
⊑-unique (∀⊑ᴸ y () z p) bot-elim
⊑-unique (∀⊑ᴸ y () z p) bot⊑★
⊑-unique (∀⊑★ p) (∀⊑ a z q) = ⊥-elim (deadIn p z)
⊑-unique (∀⊑★ p) (∀⊑ᴸ y a z q) = ⊥-elim (∀⊑ᴸ★⊥ z q)
⊑-unique (∀⊑★ p) (∀⊑★ p′) = cong ∀⊑★ (⊑-unique p p′)
⊑-unique (∀⊑★ (X⊑★ ())) bot⊑★
⊑-unique bot-elim (∀⊑∀ (X⊑★ ()))
⊑-unique bot-elim (∀⊑ () z q)
⊑-unique bot-elim (∀⊑ᴸ y () z q)
⊑-unique bot-elim bot-elim = refl
⊑-unique bot⊑★ (∀⊑ () z q)
⊑-unique bot⊑★ (∀⊑ᴸ y () z q)
⊑-unique bot⊑★ (∀⊑★ (X⊑★ ()))
⊑-unique bot⊑★ bot⊑★ = refl
