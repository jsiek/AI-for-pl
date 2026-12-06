module proof.LR.CaseRGen where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `gen`
--     (`genR`), by the shapes of the two derivations:
--       - `∀⊑` to `∀⊑` (X left-only on both sides): `proof.LR.CaseROnly`,
--         `MainOR`, the right's `gen` a value (`proof.LR.Case7`,
--         `genValue`), with the lemma at the same cast and the bodies
--         (recursion on the derivation);
--       - `∀⊑` to `∀⊑∀` (case 7 without the left `∀ᶜ`): a parameter
--         (`GenPairR`), proved in `proof.LR.CaseRGenPair`;
--       - a source `∀⊑∀` is impossible: into `∀⊑∀` the `gen`'s variable
--         sits where the source pairs X, below a `★` of the source
--         (`genPairR`); into `∀⊑` the `gen` keeps the source's binder
--         where the target puts `★` (`genOnlyR`, `allKeep`);
--       - a source into `★` contradicts `A ≢ ★`; a left `∀X.X` is not
--         below a `gen`'s target, whose body is not a variable.
--   * Shapes, by example.  Right `gen (id ★ ↦ ？Y)` from `★→★` to
--     `∀Y.★→Y`, left type `∀X.∀Y.X→Y`: X is left-only on both sides
--     (`MainOR`), and its bodies `∀Y.X→Y` go from `⊑ ★→★` to
--     `⊑ ∀Y.★→Y`, Y paired in the target: the `GenPairR` row, whose
--     smallest instance is left `Λ ƛ x` against
--     `(ƛ y) ⟨gen ((Y!) ↦ (？Y))⟩` from `∀X.X→X ⊑ ★→★` to
--     `∀X.X→X ⊑ ∀Y.Y→Y`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)

open import Types
open import Consistency
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager)
open import proof.Consistency using (castSize)
open import proof.LR.Case7 using (genValue)
open import proof.LR.Positions using (at★; ∈→at; pair→; pair←; only⊑;
  unall; at-ren; fresh→; zero∉⇑; allKeep; nvVar)
open import proof.LR.CaseRStatement
open import proof.LR.CaseROnly using (module MainOR)

------------------------------------------------------------------------
-- The impossible shapes
------------------------------------------------------------------------

-- source `∀⊑∀`, target `∀⊑∀`: the `gen`'s variable sits where the
-- target pairs X, so the source pairs X there too, but the `gen`'s
-- source lacks the variable and has `★` above that position
genPairR : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C₀ D : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → genᵐ ν′ ⊢ ⇑ᵗ (`∀ C₀) ∼ D → zero ∈ᵗ D
  → pair Φs ⊢ A ⊑ C₀ → pair Φt ⊢ A ⊑ D → ⊥
genPairR {C₀ = C₀} c zD p₁ r₁ with ∈→at zD
genPairR {C₀ = C₀} c zD p₁ r₁ | π , y =
  at★ (at-ren (extᵗ suc) (pair→ p₁ ↔-here (pair← r₁ ↔-here y)))
    (unall (fresh→ c (zero∉⇑ (`∀ C₀)) y))

-- source `∀⊑∀`, target `∀⊑`: the `gen` keeps the source's binder, where
-- the target has `★`
genOnlyR : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C₀ : Ty (suc Δ′)}
    {D : Ty (suc Δ′)} ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    {Φs Φt : Corr Δ Δ′}
    (c : genᵐ ν′ ⊢ ⇑ᵗ (`∀ C₀) ∼ D) (C≢★ : `∀ C₀ ≢ ★)
  → Eager ((gen c) C≢★) → NonVar A → zero ∈ᵗ A
  → pair Φs ⊢ A ⊑ C₀ → only Φt ⊢ A ⊑ `∀ D → ⊥
genOnlyR c C≢★ e a z p₁ r₁ with ∈→at z
genOnlyR c C≢★ e a z p₁ r₁ | π , x
    with allKeep ((gen c) C≢★) e _ (λ ()) (pair→ p₁ ↔-here x)
genOnlyR c C≢★ e a z p₁ r₁ | π , x | inj₁ refl = nvVar a p₁
genOnlyR c C≢★ e a z p₁ r₁ | π , x | inj₂ f = f (only⊑ r₁ only-here x)

-- a body is not a variable
nonVarVar : ∀ {Δ} {X : TyVar Δ} → NonVar (＇ X) → ⊥
nonVarVar ()

------------------------------------------------------------------------
-- A right `gen`, by the shapes
------------------------------------------------------------------------

-- the row of `proof.LR.CaseRGenPair`: case 7 without the left `∀ᶜ`
GenPairR : Set₁
GenPairR = ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → Eager ((gen c) C≢★)
  → (∀ {Δ″} {ν″ : Env∼ Δ″} {S T : Ty Δ″} (c″ : ν″ ⊢ S ∼ T) → Eager c″
       → castSize c″ Data.Nat.< castSize ((gen c) C≢★) → CastCaseR c″)
  → ∀ {Δ} dr n {Φs Φt : Corr Δ Δ′} {A : Ty (suc Δ)}
      (a : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (r₁ : pair Φt ⊢ A ⊑ D)
  → CaseAtR ((gen c) C≢★) dr n (∀⊑ a z p₁) (∀⊑∀ r₁)

genR : GenPairR
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
      ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
      (c : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → (e : Eager ((gen c) C≢★))
  → (ih : ∀ {Δ″} {ν″ : Env∼ Δ″} {S T : Ty Δ″} (c″ : ν″ ⊢ S ∼ T)
       → Eager c″ → castSize c″ Data.Nat.< castSize ((gen c) C≢★)
       → CastCaseR c″)
  → ∀ {Δ} dr n {Φs Φt : Corr Δ Δ′} {A : Ty Δ}
      (p : Φs ⊢ A ⊑ C′) (r : Φt ⊢ A ⊑ `∀ D)
  → CaseAtR ((gen c) C≢★) dr n p r
-- into `∀⊑∀`
genR gp c C≢★ e ih dr n (∀⊑ a z p₁) (∀⊑∀ r₁) =
  gp c C≢★ e ih dr n a z p₁ r₁
genR gp ⦃ zD = zD ⦄ c C≢★ e ih dr n (∀⊑∀ p₁) (∀⊑∀ r₁) w h pC pA vl vr
    hyp = ⊥-elim (genPairR c zD p₁ r₁)
genR gp ⦃ Dnv = Dnv ⦄ c C≢★ e ih dr n bot-elim (∀⊑∀ (X⊑Y ↔-here)) w h pC
    pA vl vr hyp = ⊥-elim (nonVarVar Dnv)
genR gp c C≢★ e ih dr n bot-elim (∀⊑∀ (X⊑★ ())) w h pC pA vl vr hyp
genR gp c C≢★ e ih dr n ∀★⊑★ (∀⊑∀ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
genR gp c C≢★ e ih dr n (∀⊑★ ns p₁) (∀⊑∀ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
genR gp c C≢★ e ih dr n bot⊑★ (∀⊑∀ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
-- into `∀⊑`
genR gp c C≢★ e ih dr n (∀⊑ a z p₁) (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  MainOR.goal ((gen c) C≢★) C≢★ (λ ()) dr n a z p₁ a′ z′ r₁
    (λ k → genR gp c C≢★ e ih dr k p₁ r₁) w h pC pA vl vr hyp
    (genValue c C≢★ a p₁)
genR gp c C≢★ e ih dr n (∀⊑∀ p₁) (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  ⊥-elim (genOnlyR c C≢★ e a′ z′ p₁ r₁)
genR gp c C≢★ e ih dr n bot-elim (∀⊑ () z′ r₁)
genR gp c C≢★ e ih dr n ∀★⊑★ (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
genR gp c C≢★ e ih dr n (∀⊑★ ns p₁) (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
genR gp c C≢★ e ih dr n bot⊑★ (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  ⊥-elim (C≢★ refl)
-- into `∀X.X`: the body `★` does not contain the bound variable
genR gp ⦃ zD = () ⦄ c C≢★ e ih dr n p bot-elim
