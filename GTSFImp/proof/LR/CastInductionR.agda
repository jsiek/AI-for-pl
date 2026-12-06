module proof.LR.CastInductionR where

-- File Charter:
--   * The cast lemma with the right cast alone (`proof.LR.CaseRStatement`,
--     `CastCaseR`; the left value does not move), by well-founded
--     recursion on the right cast's size, dispatched on its head
--     (notes/logrel-dgg.md, "The right cast alone").  The mirror of
--     `proof.LR.CastInductionL`.
--   * Proved: `id` (at `★` by the transfer `proof.LR.CaseRTransfer`; at a
--     base type the right's `β-id`; at a variable the base case
--     `VarIR.selfR`), `bot-elim` (no typed right value of type `∀Y.Y`),
--     `bot-intro` (the left type is `∀X.X`, below `∀★` only by
--     `bot-elim`, which relates nothing), `↦` (`funR`: from `⇒⊑⇒` by
--     `proof.LR.CaseRFun`, from `∀⊑` by `proof.LR.CaseROnly`), `∀ᶜ`
--     (`proof.LR.CaseRAll`), `!` (`proof.LR.CaseRInj`), `？`
--     (`proof.LR.CaseRProj`), `gen` into `∀⊑` (`proof.LR.CaseRGen`).
--   * A left-only `∀` on both sides against a right value cast (`↦`,
--     `∀ᶜ`, `gen`) is proved by recursion on the derivation with the
--     same cast (`MainOR`); against `!` and `？` the lift to the ground
--     keeps the left `∀`, so the lemma at the smaller cast takes it.
--   * Open, the fields of `RowsR`, each with the hypothesis below its
--     cast's size: `inst` (case 6 without the left `∀ᶜ`), and `gen` from
--     `∀⊑` to `∀⊑∀` (case 7 without the left `∀ᶜ`, `GenPairR`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; n<1+n)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; fun)
open import Reduction using (β-id)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager; e-↦; e-∀; e-!; e-？)
open import proof.Consistency using (castSize)
open import proof.LR.ConvBase using (ℰ-stepR?; step)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (ren-refl)
open import proof.LR.CastCases using (noBotR; onlyNotIn; onlyNotInι;
  belowBot)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; 𝒱-resp; ↑ᴵ-refl;
  ≈ᴵ-sym)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRTransfer using (caseIdStarR)
open import proof.LR.CaseRFun using (caseFunR)
open import proof.LR.CaseRHyp using (ιι-at; varR₀)
open import proof.LR.CaseROnly using (module MainOR)
open import proof.LR.CaseRAll using (allR)
open import proof.LR.CaseRGen using (GenPairR; genR)
open import proof.LR.CaseRInj using (injR)
open import proof.LR.CaseRProj using (projR)

------------------------------------------------------------------------
-- The shapes of the obligations
------------------------------------------------------------------------

-- the lemma at every eager right cast of size below k
BelowR : ℕ → Set₁
BelowR k = ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c′ → castSize c′ < k → CastCaseR c′

-- the lemma at a given right cast, from the hypothesis below its size
StepR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} → ν′ ⊢ C′ ∼ A′ → Set₁
StepR c′ = Eager c′ → BelowR (castSize c′) → CastCaseR c′

------------------------------------------------------------------------
-- A right `id`
------------------------------------------------------------------------

rowIdR : ∀ {Δ′} {ν′ : Env∼ Δ′} {A′} (a : Atom A′)
  → CastCaseR (id {μ = ν′} a)
rowIdR ★ = caseIdStarR
rowIdR (‵ ι) d n ι⊑ι ι⊑ι w h pC pA vl vr (t , a) =
  ℰ-stepR? d n ι⊑ι w (good h) (step (β-id vr)) vl vr (ιι-at d n w a)
rowIdR (‵ ι) d n (∀⊑ nv z q) r w h pC pA vl vr hyp =
  ⊥-elim (onlyNotInι q z)
rowIdR (＇ Y) d n (∀⊑ nv z q) r w h pC pA vl vr hyp =
  ⊥-elim (onlyNotIn only-here q z)
rowIdR (＇ Y) d n (X⊑Y x) (X⊑Y x′) w {δ} h pC pA vl vr (t , a) =
  ℰᵍ-≡ refl (ren-refl {μ = νR h} (SubstEnv∼.self (sR h) Y) _)
    (ℰ-resp d n (X⊑Y x′) w (↑ᴵ-refl {w = w} δ)
      (VarIR.selfR (varR₀ h) x x′ n vl vr
        (𝒱-resp d n (X⊑Y x) w (≈ᴵ-sym (↑ᴵ-refl {w = w} (srcIR h))) a)))

------------------------------------------------------------------------
-- A right `bot-elim` or `bot-intro`
------------------------------------------------------------------------

-- the right source `∀Y.Y` has no typed value
caseBotElimR : ∀ {Δ′} {ν′ : Env∼ Δ′} → CastCaseR (bot-elim {μ = ν′})
caseBotElimR d n p r w h pC pA vl vr (t , a) = ⊥-elim (noBotR vr t)

-- the left type is `∀X.X` (it is below `∀Y.Y`), which is below `∀★`
-- only by `bot-elim`, where the value relation is empty
caseBotIntroR : ∀ {Δ′} {ν′ : Env∼ Δ′} → CastCaseR (bot-intro {μ = ν′})
caseBotIntroR d n p (∀⊑ nv z q) w h pC pA vl vr hyp =
  ⊥-elim (belowBot q z)
caseBotIntroR d n p (∀⊑∀ (∀⊑ nv z q)) w h pC pA vl vr hyp =
  ⊥-elim (onlyNotIn only-here q z)
caseBotIntroR ≺ n bot-elim (∀⊑∀ (X⊑Y ↔-here)) w h pC pA vl vr (t , ())
caseBotIntroR ≻ n bot-elim (∀⊑∀ (X⊑Y ↔-here)) w h pC pA vl vr (t , ())
caseBotIntroR d n (∀⊑∀ (X⊑★ ())) (∀⊑∀ (X⊑Y ↔-here)) w h pC pA vl vr hyp
caseBotIntroR d n (∀⊑ () z q) (∀⊑∀ (X⊑Y ↔-here)) w h pC pA vl vr hyp

------------------------------------------------------------------------
-- A right `↦`
------------------------------------------------------------------------

-- by recursion on the derivations: from `⇒⊑⇒` to `⇒⊑⇒` (`caseFunR`),
-- from `∀⊑` to `∀⊑` (`MainOR`, the lemma at the same cast and the
-- bodies); the left type is a function or a `∀` on both sides
funR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C C′ D D′ : Ty Δ′}
    (c : flipᵐ ν′ ⊢ C′ ∼ C) (d : ν′ ⊢ D ∼ D′)
  → Eager (c ↦ d) → BelowR (castSize (c ↦ d))
  → ∀ {Δ} dr n {Φs Φt : Corr Δ Δ′} {A : Ty Δ}
      (p : Φs ⊢ A ⊑ C ⇒ D) (r : Φt ⊢ A ⊑ C′ ⇒ D′)
  → CaseAtR (c ↦ d) dr n p r
funR c d (e-↦ e₁ e₂) ih dr n (⇒⊑⇒ p₁ p₂) (⇒⊑⇒ r₁ r₂) =
  caseFunR c d (ih c e₁ lt₁) (ih d e₂ lt₂) dr n p₁ p₂ r₁ r₂
  where
  lt₁ = s≤s (m≤m+n (castSize c) (castSize d))
  lt₂ = s≤s (m≤n+m (castSize d) (castSize c))
funR c d e ih dr n (∀⊑ a z p₁) (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  MainOR.goal (c ↦ d) (λ ()) (λ ()) dr n a z p₁ a′ z′ r₁
    (λ k → funR c d e ih dr k p₁ r₁) w h pC pA vl vr hyp
    (λ s v → v 《 fun 》)

------------------------------------------------------------------------
-- The open heads
------------------------------------------------------------------------

record RowsR : Set₁ where
  field
    rowInstR : ∀ {Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ′)} {B : Ty Δ′}
        ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
        (c : instᵐ ν′ ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
      → StepR ((inst c) B≢★)
    -- a right `gen` from `∀⊑` to `∀⊑∀` (case 7 without the left `∀ᶜ`)
    rowGenPairR : GenPairR

------------------------------------------------------------------------
-- The induction
------------------------------------------------------------------------

module _ (rows : RowsR) where

  open RowsR rows

  stepR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ A′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ A′)
    → StepR c′
  stepR (id a) e ih = rowIdR a
  stepR (c ↦ d) e ih dr n p r = funR c d e ih dr n p r
  stepR (∀ᶜ c) (e-∀ e) ih = allR c (ih c e (n<1+n (castSize c)))
  stepR (c !) (e-! e) ih = injR c (ih c e (n<1+n (castSize c)))
  stepR (？ c) (e-？ e) ih = projR c (ih c e (n<1+n (castSize c)))
  stepR ((inst c) B≢★) = rowInstR c B≢★
  stepR ((gen c) A≢★) e ih = genR rowGenPairR c A≢★ e ih
  stepR bot-elim e ih = caseBotElimR
  stepR bot-intro e ih = caseBotIntroR

  belowR : ∀ k → BelowR k
  belowR zero c′ e ()
  belowR (suc k) c′ e (s≤s le) =
    stepR c′ e (λ c″ e″ lt → belowR k c″ e″ (≤-trans lt le))

  castLemmaR : CastLemmaR
  castLemmaR c′ e = stepR c′ e (belowR (castSize c′))
