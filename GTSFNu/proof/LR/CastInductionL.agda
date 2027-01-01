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
--     `proof.LR.CaseLInst`, from the hypothesis at the body c), and
--     `gen` into a target `∀⊑` (case 5, `proof.LR.CaseLGen`, from the
--     hypothesis at the body c).  The other shapes are impossible
--     (`instPairL`, `genPairL`, `deadZ`) or have a source `∀X.X`.

open import Data.Empty using (⊥-elim)
open import Data.Sum using (inj₁; inj₂)
open import Data.Fin using (zero)
open import Data.Nat using (_<_; suc; s≤s; zero; ℕ)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; n<1+n; ≤-trans)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Types
open import Consistency
open import Reduction using (blame-bot-intro; β-id)
open import proof.Consistency using (castSize)
open import CastTerms using (Value)
open import proof.LR.Precision
open import proof.LR.StoreSteps using (stay)
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager; e-!; e-gen; e-inst; e-↦; e-∀; e-？)
open import proof.LR.ConvBase using (stay; step; ℰ-steps?)
open import proof.LR.CastLemma using (castˢ; CastCaseL; CastHyp; caseVarL; eL;
  sL; srcI; σR)
open import proof.LR.CastCases using (castVar; noBotR; ℰ-blameStep)
open import proof.LR.CastCases3 using (case!L; case？L)
open import proof.LR.DropId using (caseL↦; caseL↦★)
open import proof.LR.CaseLAll using (caseLAllDead; caseLAllOnly; caseLAllPair)
open import proof.LR.CaseLAllShapes using (crossLOL; crossLPL; crossOLL;
  crossOPL; crossPLL; crossPOL; deadZ; genLinkL; genPairL; instLinkL;
  instPairL; onlyFromDead; onlyToDead)
open import proof.LR.PrecisionSubst using (∀⊑ᴸ★⊥)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CaseLInst using (caseLInst)
open import proof.LR.CaseLGen using (caseLGen)
open import proof.LR.RuntimeImprecision
open import proof.LR.World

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

-- a left `∀ᶜ` alone with both bodies linked: a premise here, since
-- its proof (`proof.LR.LinkLL.linkLL`) imports this module;
-- `CastInduction` supplies it
LinkLL : Set₁
LinkLL = ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)} (c : extᵐ ν ⊢ A ∼ B)
  → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′} {Y Y′}
      (ys : Φs ∋ Y rv) (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : link Y Φs ⊢ A ⊑ C′) (yt : Φt ∋ Y′ rv) (Bnv : NonVar B)
      (zB : zero ∈ᵗ B) (r₁ : link Y′ Φt ⊢ B ⊑ C′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ᴸ ys Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ᴸ yt Bnv zB r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl)
      Vr

------------------------------------------------------------------------
-- The proved heads
------------------------------------------------------------------------

-- `id`: the left's identity step
caseIdL : ∀ {Δ} {ν : Env∼ Δ} {T : Ty Δ} (a : Atom T)
  → CastCaseL (id {μ = ν} a)
caseIdL ★ d n {Φt = Φt} ★⊑★ ★⊑★ w {δ} h pC vl vr (t , a) =
  ℰ-steps? d n (★⊑★ {Φ = Φt}) w {δ} (step (β-id vl)) stay vl vr a
caseIdL (‵ ι) d n {Φt = Φt} ι⊑ι ι⊑ι w {δ} h pC vl vr (t , a) =
  ℰ-steps? d n (ι⊑ι {Φ = Φt} {ι = ι}) w {δ} (step (β-id vl)) stay vl vr a
caseIdL (‵ ι) d n {Φt = Φt} ι⊑★ ι⊑★ w {δ} h pC vl vr (t , a) =
  ℰ-steps? d n (ι⊑★ {Φ = Φt} {ι = ι}) w {δ} (step (β-id vl)) stay vl vr a
caseIdL (＇ X) = caseVarL

-- a source `∀X.X`: the hypothesis is empty
caseBotLL : ∀ {Δ} {ν : Env∼ Δ} {A} (c : ν ⊢ `∀ (＇ zero) ∼ A)
  → CastCaseL c
caseBotLL c d n (∀⊑∀ (X⊑Y ↔-here)) r w h pC vl vr (t , a) =
  ⊥-elim (noBotR vr t)
caseBotLL c d n (∀⊑ () z q) r w h pC vl vr hyp
caseBotLL c d n (∀⊑★ (X⊑★ ())) r w h pC vl vr hyp
caseBotLL c ≺ n bot-elim r w h pC vl vr (t , ())
caseBotLL c ≻ n bot-elim r w h pC vl vr (t , ())
caseBotLL c ≺ n bot⊑★ r w h pC vl vr (t , ())
caseBotLL c ≻ n bot⊑★ r w h pC vl vr (t , ())
caseBotLL c d n (∀⊑ᴸ y () z q) r w h pC vl vr hyp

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
caseL∀ : LinkLL → ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c → CastCaseL (∀ᶜ c)
caseL∀ ll c ih d n p@bot-elim r = caseBotLL (∀ᶜ c) d n p r
caseL∀ ll c ih d n p@bot⊑★ r = caseBotLL (∀ᶜ c) d n p r
caseL∀ ll c ih d n p r@bot-elim = caseL∀Var c d n p r
caseL∀ ll c ih d n p r@bot⊑★ = caseL∀Var c d n p r
caseL∀ ll c ih d n (∀⊑∀ p₁) (∀⊑∀ r₁) = caseLAllPair c ih d n p₁ r₁
caseL∀ ll c ih d n (∀⊑∀ p₁) (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (crossPOL c p₁ zB r₁)
caseL∀ ll c ih d n (∀⊑ Anv z p₁) (∀⊑∀ r₁) w h pC vl vr hyp =
  ⊥-elim (crossOPL c z p₁ r₁)
caseL∀ ll c ih d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
  caseLAllOnly c ih d n Anv z p₁ Bnv zB r₁
caseL∀ ll c ih d n (∀⊑ Anv z p₁) (∀⊑★ r₁) w h pC vl vr hyp =
  ⊥-elim (onlyToDead c z r₁)
caseL∀ ll c ih d n (∀⊑★ p₁) (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (onlyFromDead c p₁ zB)
caseL∀ ll c ih d n (∀⊑★ p₁) (∀⊑★ r₁) w h pC =
  caseLAllDead c ih d n p₁ r₁ w h
caseL∀ ll c ih d n (∀⊑∀ p₁) (∀⊑ᴸ y Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (crossPLL c p₁ zB r₁)
caseL∀ ll c ih d n (∀⊑ Anv z p₁) (∀⊑ᴸ y Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (crossOLL c p₁ zB r₁)
caseL∀ ll c ih d n (∀⊑ᴸ y Anv z p₁) (∀⊑∀ r₁) w h pC vl vr hyp =
  ⊥-elim (crossLPL c z p₁ r₁)
caseL∀ ll c ih d n (∀⊑ᴸ y Anv z p₁) (∀⊑ Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (crossLOL c z p₁ r₁)
caseL∀ ll c ih d n (∀⊑ᴸ ys Anv z p₁) (∀⊑ᴸ yt Bnv zB r₁) =
  ll c ih d n ys Anv z p₁ yt Bnv zB r₁
caseL∀ ll c ih d n (∀⊑ᴸ y Anv z p₁) (∀⊑★ r₁) w h pC vl vr hyp =
  ⊥-elim (∀⊑ᴸ★⊥ z p₁)
caseL∀ ll c ih d n (∀⊑★ p₁) (∀⊑ᴸ y Bnv zB r₁) w h pC vl vr hyp =
  ⊥-elim (∀⊑ᴸ★⊥ zB r₁)

------------------------------------------------------------------------
-- The induction
------------------------------------------------------------------------

stepL : LinkLL → ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A)
  → StepL c
stepL ll (id a) e ih = caseIdL a
stepL ll (c ↦ d) (e-↦ e₁ e₂) ih dr n (⇒⊑⇒ p₁ p₂) (⇒⊑⇒ r₁ r₂) w h pC =
  caseL↦ c d (ih c e₁ lt₁) (ih d e₂ lt₂) dr n p₁ p₂ r₁ r₂ w h pC
  where
  lt₁ = s≤s (m≤m+n (castSize c) (castSize d))
  lt₂ = s≤s (m≤n+m (castSize d) (castSize c))
stepL ll (c ↦ d) (e-↦ e₁ e₂) ih dr n (⇒⊑★ p₁ p₂) (⇒⊑★ r₁ r₂) w h pC =
  caseL↦★ c d (ih c e₁ lt₁) (ih d e₂ lt₂) dr n p₁ p₂ r₁ r₂ w h
  where
  lt₁ = s≤s (m≤m+n (castSize c) (castSize d))
  lt₂ = s≤s (m≤n+m (castSize d) (castSize c))
stepL ll (∀ᶜ c) (e-∀ e) ih = caseL∀ ll c (ih c e (n<1+n (castSize c)))
stepL ll (c !) (e-! e) ih = case!L c (ih c e (n<1+n (castSize c)))
stepL ll (？ c) (e-？ e) ih = case？L c (ih c e (n<1+n (castSize c)))
stepL ll ((inst_ ⦃ Anv ⦄ ⦃ zA ⦄ c) B≢★) (e-inst e) ih d n (∀⊑ a z p₁) r =
  caseLInst ⦃ Anv ⦄ ⦃ zA ⦄ c B≢★ (ih c e (n<1+n (castSize c)))
    d n a z p₁ r
stepL ll ((inst_ ⦃ z∈A = zA ⦄ c) B≢★) e ih d n (∀⊑∀ p₁) r w h pC vl vr
    hyp = ⊥-elim (instPairL zA c p₁ r)
stepL ll ((inst_ ⦃ z∈A = zA ⦄ c) B≢★) e ih d n (∀⊑★ p₁) r w h pC vl vr
    hyp = ⊥-elim (deadZ p₁ zA)
stepL ll ((inst_ ⦃ z∈A = zA ⦄ c) B≢★) e ih d n (∀⊑ᴸ y a z p₁) r w h pC
    vl vr hyp = ⊥-elim (instLinkL zA c p₁ r)
stepL ll c@((inst c₀) B≢★) e ih d n p@bot-elim r = caseBotLL c d n p r
stepL ll c@((inst c₀) B≢★) e ih d n p@bot⊑★ r = caseBotLL c d n p r
stepL ll ((gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★) (e-gen e ni) ih d n p (∀⊑ b z r₁) =
  caseLGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ e ni (ih c e (n<1+n (castSize c)))
    d n p b z r₁
stepL ll ((gen_ ⦃ z∈B = zB ⦄ c) A≢★) e ih d n p (∀⊑∀ r₁) w h pC vl vr
    hyp = ⊥-elim (genPairL zB c p r₁)
stepL ll ((gen_ ⦃ z∈B = zB ⦄ c) A≢★) e ih d n p (∀⊑★ r₁) w h pC vl vr
    hyp = ⊥-elim (deadZ r₁ zB)
stepL ll ((gen_ ⦃ z∈B = zB ⦄ c) A≢★) e ih d n p (∀⊑ᴸ y b z r₁) w h pC
    vl vr hyp = ⊥-elim (genLinkL zB c p r₁)
stepL ll ((gen_ ⦃ Bnv = () ⦄ c) A≢★) e ih d n p bot-elim
stepL ll ((gen_ ⦃ Bnv = () ⦄ c) A≢★) e ih d n p bot⊑★
stepL ll bot-elim e ih = caseBotLL bot-elim
stepL ll bot-intro e ih d n p r w h pC vl vr hyp =
  ℰ-blameStep d n r w (blame-bot-intro vl)

belowL : LinkLL → ∀ k → BelowL k
belowL ll zero c e ()
belowL ll (suc k) c e (s≤s le) =
  stepL ll c e (λ c′ e′ lt → belowL ll k c′ e′ (≤-trans lt le))

castLemmaL : LinkLL → ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A)
  → Eager c → CastCaseL c
castLemmaL ll c e = stepL ll c e (belowL ll (castSize c))
