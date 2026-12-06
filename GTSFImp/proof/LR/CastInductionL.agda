module proof.LR.CastInductionL where

-- File Charter:
--   * The cast lemma with the left cast alone (`proof.LR.CastLemma`,
--     `CastCaseL`; the right value does not move), by well-founded
--     recursion on the left cast's size, dispatched on its head
--     (notes/logrel-dgg.md, "The left cast alone").  It gives every row
--     of the two-sided lemma against a right `id ★` (`dropIdR`) and the
--     row `!` against `(idᵍ G)!` (`proof.LR.CastCases4`, `row⇒`, `row∀`).
--   * Proved: `id` (an identity step on the left; at a variable the base
--     cases `VarI.selfPL`, `VarI.selfO`), `↦` into `⇒⊑⇒` and into `⇒⊑★`
--     (`proof.LR.DropId`, `caseL↦`, `caseL↦★`), `!` and `？`
--     (`proof.LR.CastCases3`, `case!L`, `case？L`), a source `∀X.X`
--     (`bot-elim`: the hypothesis is empty), `bot-intro` (it blames),
--     `∀ᶜ` (`caseL∀`, by the shapes of the derivations,
--     `proof.LR.CaseLAll`), `inst` from a source `∀⊑` (case 4,
--     `proof.LR.CaseLInst`, from the hypothesis at `c [ ★/0 ]ᶜ`), and
--     `gen` into a target `∀⊑` (case 5, `proof.LR.CaseLGen`, from the
--     hypothesis at the body c).  The other shapes are impossible
--     (`instPairL`, `genPairL`, `deadZ`) or have a source `∀X.X`.

open import Data.Empty using (⊥-elim)
open import Data.Sum using (inj₁; inj₂)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; zero; suc; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; m≤m+n; m≤n+m;
  n<1+n)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》)
open import Reduction using (β-id; blame-bot-intro)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager; e-id; e-↦; e-∀; e-!; e-？;
  e-inst; e-gen; e-bot-elim; e-bot-intro)
open import proof.Consistency using (castSize)
open import proof.LR.ConvBase using (ℰ-steps?; stay; step)
open import proof.LR.CastLemma using (CastCaseL; CastHyp; sL; σR; srcI;
  good; caseVarL; ι★-at)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastCases using (ℰ-blameStep; noBotR; castVar)
open import proof.LR.CastCases3 using (★-at; case!L; case？L)
open import proof.LR.DropId using (caseL↦; caseL↦★)
open import proof.LR.CaseLAll using (caseLAllPair; caseLAllOnly;
  caseLAllDead; da★; da⊑; crossPOL; crossOPL; onlyTo★; onlyToDead;
  onlyFrom★; onlyFromDead; deadZ; instPairL; genPairL)
open import proof.LR.CaseLInst using (caseLInst)
open import proof.LR.CaseLGen using (caseLGen)
open import proof.LR.CastSubst using (eager-close; castSize-close-≤)

------------------------------------------------------------------------
-- The shapes of the obligations
------------------------------------------------------------------------

-- the lemma at every eager cast of size below k
BelowL : ℕ → Set₁
BelowL k = ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A)
  → Eager c → castSize c < k → CastCaseL c

-- the lemma at a given cast, from the hypothesis below its size
StepL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} → ν ⊢ C ∼ A → Set₁
StepL c = Eager c → BelowL (castSize c) → CastCaseL c

------------------------------------------------------------------------
-- The proved heads
------------------------------------------------------------------------

-- `id`: the left's identity step
caseIdL : ∀ {Δ} {ν : Env∼ Δ} {T : Ty Δ} (a : Atom T)
  → CastCaseL (id {μ = ν} a)
caseIdL ★ d n ★⊑★ ★⊑★ w h pC vl vr (t , a) =
  ℰ-steps? d n ★⊑★ w (good h) (step (β-id vl)) stay vl vr (★-at d n w a)
caseIdL (‵ ι) ≺ n ι⊑ι ι⊑ι w h pC vl vr (t , a) =
  ℰ-steps? ≺ n ι⊑ι w (good h) (step (β-id vl)) stay vl vr a
caseIdL (‵ ι) ≻ n ι⊑ι ι⊑ι w h pC vl vr (t , a) =
  ℰ-steps? ≻ n ι⊑ι w (good h) (step (β-id vl)) stay vl vr a
caseIdL (‵ ι) d n ι⊑★ ι⊑★ w h pC vl vr (t , a) =
  ℰ-steps? d n ι⊑★ w (good h) (step (β-id vl)) stay vl vr
    (ι★-at d n w a)
caseIdL (＇ X) = caseVarL

-- a source `∀X.X`: the hypothesis is empty
caseBotLL : ∀ {Δ} {ν : Env∼ Δ} {A} (c : ν ⊢ `∀ (＇ zero) ∼ A)
  → CastCaseL c
caseBotLL c d n (∀⊑∀ (X⊑Y ↔-here)) r w h pC vl vr (t , a) =
  ⊥-elim (noBotR vr t)
caseBotLL c d n (∀⊑ () z q) r w h pC vl vr hyp
caseBotLL c d n (∀⊑★ ns (X⊑★ ())) r w h pC vl vr hyp
caseBotLL c ≺ n bot-elim r w h pC vl vr (t , ())
caseBotLL c ≻ n bot-elim r w h pC vl vr (t , ())
caseBotLL c ≺ n bot⊑★ r w h pC vl vr (t , ())
caseBotLL c ≻ n bot⊑★ r w h pC vl vr (t , ())

-- a left `∀ᶜ` into `∀X.X`: its body cast is `id X` (mode `X∼X`), so
-- the source is `∀X.X` too
caseL∀Var : ∀ {Δ} {ν : Env∼ Δ} {A} (c : extᵐ ν ⊢ A ∼ ＇ zero)
  → CastCaseL (∀ᶜ c)
caseL∀Var c with castVar c
caseL∀Var c | inj₁ refl = caseBotLL (∀ᶜ c)
caseL∀Var c | inj₂ (refl , inj₁ ())
caseL∀Var c | inj₂ (refl , inj₂ ())

-- a left `∀ᶜ`, by the shapes of the derivations: X paired on both
-- sides, left-only on both, or dead on both; the mixed shapes are
-- impossible (`proof.LR.CaseLAll`)
caseL∀ : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)} (c : extᵐ ν ⊢ A ∼ B)
  → CastCaseL c → CastCaseL (∀ᶜ c)
caseL∀ c ih d n p@bot-elim r = caseBotLL (∀ᶜ c) d n p r
caseL∀ c ih d n p@bot⊑★ r = caseBotLL (∀ᶜ c) d n p r
caseL∀ c ih d n p r@bot-elim = caseL∀Var c d n p r
caseL∀ c ih d n p r@bot⊑★ = caseL∀Var c d n p r
caseL∀ c ih d n (∀⊑∀ p₁) (∀⊑∀ r₁) = caseLAllPair c ih d n p₁ r₁
caseL∀ c ih d n (∀⊑∀ p₁) (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (crossPOL c p₁ zB r₁)
caseL∀ c ih d n (∀⊑ Anv z p₁) (∀⊑∀ r₁) w h pC vl vr hyp =
  ⊥-elim (crossOPL c z p₁ r₁)
caseL∀ c ih d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
  caseLAllOnly c ih d n Anv z p₁ Bnv zB r₁
caseL∀ c ih d n (∀⊑ Anv z p₁) ∀★⊑★ w h pC vl vr hyp =
  ⊥-elim (onlyTo★ c z)
caseL∀ c ih d n (∀⊑ Anv z p₁) (∀⊑★ ns r₁) w h pC vl vr hyp =
  ⊥-elim (onlyToDead c z r₁)
caseL∀ c ih d n ∀★⊑★ (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (onlyFrom★ c zB)
caseL∀ c ih d n (∀⊑★ ns p₁) (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (onlyFromDead c p₁ zB)
caseL∀ c ih d n ∀★⊑★ ∀★⊑★ w h pC = caseLAllDead c ih d n da★ da★ w h
caseL∀ c ih d n ∀★⊑★ (∀⊑★ ns r₁) w h pC =
  caseLAllDead c ih d n da★ da⊑ w h
caseL∀ c ih d n (∀⊑★ ns p₁) ∀★⊑★ w h pC =
  caseLAllDead c ih d n da⊑ da★ w h
caseL∀ c ih d n (∀⊑★ ns p₁) (∀⊑★ ns′ r₁) w h pC =
  caseLAllDead c ih d n da⊑ da⊑ w h

------------------------------------------------------------------------
-- The induction
------------------------------------------------------------------------

stepL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A) → StepL c
stepL (id a) e ih = caseIdL a
stepL (c ↦ d) (e-↦ e₁ e₂) ih dr n (⇒⊑⇒ p₁ p₂) (⇒⊑⇒ r₁ r₂) w h pC =
  caseL↦ c d (ih c e₁ lt₁) (ih d e₂ lt₂) dr n p₁ p₂ r₁ r₂ w h pC
  where
  lt₁ = s≤s (m≤m+n (castSize c) (castSize d))
  lt₂ = s≤s (m≤n+m (castSize d) (castSize c))
stepL (c ↦ d) (e-↦ e₁ e₂) ih dr n (⇒⊑★ p₁ p₂) (⇒⊑★ r₁ r₂) w h pC =
  caseL↦★ c d (ih c e₁ lt₁) (ih d e₂ lt₂) dr n p₁ p₂ r₁ r₂ w h
  where
  lt₁ = s≤s (m≤m+n (castSize c) (castSize d))
  lt₂ = s≤s (m≤n+m (castSize d) (castSize c))
stepL (∀ᶜ c) (e-∀ e) ih = caseL∀ c (ih c e (n<1+n (castSize c)))
stepL (c !) (e-! e) ih = case!L c (ih c e (n<1+n (castSize c)))
stepL (？ c) (e-？ e) ih = case？L c (ih c e (n<1+n (castSize c)))
stepL ((inst_ ⦃ Anv ⦄ ⦃ zA ⦄ c) B≢★) (e-inst e) ih d n (∀⊑ a z p₁) r =
  caseLInst ⦃ Anv ⦄ ⦃ zA ⦄ c B≢★
    (ih (c [ ★/0 ]ᶜ) (eager-close c e) (s≤s (castSize-close-≤ c)))
    d n a z p₁ r
stepL ((inst_ ⦃ z∈A = zA ⦄ c) B≢★) e ih d n (∀⊑∀ p₁) r w h pC vl vr
    hyp = ⊥-elim (instPairL zA c p₁ r)
stepL ((inst_ ⦃ z∈A = () ⦄ c) B≢★) e ih d n ∀★⊑★ r
stepL ((inst_ ⦃ z∈A = zA ⦄ c) B≢★) e ih d n (∀⊑★ ns p₁) r w h pC vl vr
    hyp = ⊥-elim (deadZ p₁ zA)
stepL c@((inst c₀) B≢★) e ih d n p@bot-elim r = caseBotLL c d n p r
stepL c@((inst c₀) B≢★) e ih d n p@bot⊑★ r = caseBotLL c d n p r
stepL ((gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★) (e-gen e ni) ih d n p (∀⊑ b z r₁) =
  caseLGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ (ih c e (n<1+n (castSize c))) d n p b z r₁
stepL ((gen_ ⦃ z∈B = zB ⦄ c) A≢★) e ih d n p (∀⊑∀ r₁) w h pC vl vr
    hyp = ⊥-elim (genPairL zB c p r₁)
stepL ((gen_ ⦃ z∈B = () ⦄ c) A≢★) e ih d n p ∀★⊑★
stepL ((gen_ ⦃ z∈B = zB ⦄ c) A≢★) e ih d n p (∀⊑★ ns r₁) w h pC vl vr
    hyp = ⊥-elim (deadZ r₁ zB)
stepL ((gen_ ⦃ Bnv = () ⦄ c) A≢★) e ih d n p bot-elim
stepL ((gen_ ⦃ Bnv = () ⦄ c) A≢★) e ih d n p bot⊑★
stepL bot-elim e ih = caseBotLL bot-elim
stepL bot-intro e ih d n p r w h pC vl vr hyp =
  ℰ-blameStep d n r w (blame-bot-intro vl)

belowL : ∀ k → BelowL k
belowL zero c e ()
belowL (suc k) c e (s≤s le) =
  stepL c e (λ c′ e′ lt → belowL k c′ e′ (≤-trans lt le))

castLemmaL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A)
  → Eager c → CastCaseL c
castLemmaL c e = stepL c e (belowL (castSize c))
