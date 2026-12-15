module proof.LR.PrecisionUnique where

-- File Charter:
--   * Two-context precision derivations are unique (notes/logrel-dgg.md,
--     Section 6.9, item 4).  The rules `•⊑•` and `•⊑` of
--     `proof.LR.CastPrecision` carry a derivation of the substituted types as
--     a premise; the substitution lemma produces a particular one, and
--     uniqueness says it is the premise.
--   * The proof is by induction on both derivations.  Two pairs of rules
--     can derive the same types: `∀⊑∀` and `∀⊑` (when the right type is
--     a `∀`), and `∀⊑` and `∀⊑★` (when it is `★`).  Those cases are
--     refuted by `forget`: their images in `Imprecision` start with
--     different rules, and `Imprecision`'s derivations are unique.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong)

open import Types
open import proof.LR.Precision
open import proof.LR.PrecisionImp using (forget)
import proof.Imprecision as PI

↔-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X Y} (x y : Φ ∋ X ↔ Y) → x ≡ y
↔-unique ↔-here ↔-here = refl
↔-unique (↔-pair x) (↔-pair y) = cong ↔-pair (↔-unique x y)
↔-unique (↔-only x) (↔-only y) = cong ↔-only (↔-unique x y)
↔-unique (↔-dead x) (↔-dead y) = cong ↔-dead (↔-unique x y)
↔-unique (↔-gonly x) (↔-gonly y) = cong ↔-gonly (↔-unique x y)

only-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X} (x y : Φ ∋ X only) → x ≡ y
only-unique only-here only-here = refl
only-unique (only-pair x) (only-pair y) = cong only-pair (only-unique x y)
only-unique (only-only x) (only-only y) = cong only-only (only-unique x y)
only-unique (only-dead x) (only-dead y) = cong only-dead (only-unique x y)
only-unique only-gonly-here only-gonly-here = refl
only-unique (only-gonly x) (only-gonly y) = cong only-gonly (only-unique x y)

-- the images of `∀⊑` and `∀⊑★` start with different rules
private
  ∀⊑≢∀⊑★ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} {a : NonVar A} {z : zero ∈ᵗ A}
      (p : only Φ ⊢ A ⊑ ★) (q : dead Φ ⊢ A ⊑ ★)
    → forget (∀⊑ a z p) ≡ forget (∀⊑★ q) → ⊥
  ∀⊑≢∀⊑★ p ★⊑★ ()
  ∀⊑≢∀⊑★ p (⇒⊑★ q₁ q₂) ()
  ∀⊑≢∀⊑★ p ι⊑★ ()
  ∀⊑≢∀⊑★ p (X⊑★ x) ()
  ∀⊑≢∀⊑★ p (∀⊑ a z q) ()
  ∀⊑≢∀⊑★ p (∀⊑★ q) ()
  ∀⊑≢∀⊑★ p bot⊑★ ()

⊑-unique : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p q : Φ ⊢ A ⊑ B) → p ≡ q
⊑-unique ★⊑★ ★⊑★ = refl
⊑-unique ι⊑ι ι⊑ι = refl
⊑-unique (X⊑Y x) (X⊑Y y) = cong X⊑Y (↔-unique x y)
⊑-unique (⇒⊑⇒ p q) (⇒⊑⇒ p′ q′)
    rewrite ⊑-unique p p′
          | ⊑-unique q q′ =
  refl
⊑-unique (∀⊑∀ p) (∀⊑∀ p′) = cong ∀⊑∀ (⊑-unique p p′)
⊑-unique (∀⊑∀ p) (∀⊑ a z q)
    with PI.⊑-unique (forget (∀⊑∀ p)) (forget (∀⊑ a z q))
⊑-unique (∀⊑∀ p) (∀⊑ a z q) | ()
⊑-unique (∀⊑∀ (X⊑★ ())) bot-elim
⊑-unique (⇒⊑★ p q) (⇒⊑★ p′ q′)
    rewrite ⊑-unique p p′
          | ⊑-unique q q′ =
  refl
⊑-unique ι⊑★ ι⊑★ = refl
⊑-unique (X⊑★ x) (X⊑★ y) = cong X⊑★ (only-unique x y)
⊑-unique (∀⊑ a z p) (∀⊑∀ q)
    with PI.⊑-unique (forget (∀⊑ a z p)) (forget (∀⊑∀ q))
⊑-unique (∀⊑ a z p) (∀⊑∀ q) | ()
⊑-unique (∀⊑ a z p) (∀⊑ a′ z′ p′)
    rewrite nonVar-unique a a′
          | PI.∈ᵗ-unique z z′
          | ⊑-unique p p′ =
  refl
⊑-unique (∀⊑ a z p) (∀⊑★ q) =
  ⊥-elim (∀⊑≢∀⊑★ {a = a} {z = z} p q (PI.⊑-unique _ _))
⊑-unique (∀⊑ () z p) bot-elim
⊑-unique (∀⊑ () z p) bot⊑★
⊑-unique (∀⊑★ p) (∀⊑ a z q) =
  ⊥-elim (∀⊑≢∀⊑★ {a = a} {z = z} q p (sym (PI.⊑-unique _ _)))
⊑-unique (∀⊑★ p) (∀⊑★ p′) = cong ∀⊑★ (⊑-unique p p′)
⊑-unique (∀⊑★ (X⊑★ ())) bot⊑★
⊑-unique bot-elim (∀⊑∀ (X⊑★ ()))
⊑-unique bot-elim (∀⊑ () z q)
⊑-unique bot-elim bot-elim = refl
⊑-unique bot⊑★ (∀⊑ () z q)
⊑-unique bot⊑★ (∀⊑★ (X⊑★ ()))
⊑-unique bot⊑★ bot⊑★ = refl
