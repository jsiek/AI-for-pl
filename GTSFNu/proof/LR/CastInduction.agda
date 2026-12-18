module proof.LR.CastInduction where

-- File Charter:
--   * The induction of the cast lemma (`proof.LR.CastLemma`,
--     `CastLemma`): well-founded recursion on the sum of the two casts'
--     sizes (`castSize`), dispatched on the left cast's head
--     (notes/logrel-dgg.md, "The cast lemma: the case table").
--   * `Below k` (the induction hypothesis) and `CaseAt c c′ p r` are in
--     `proof.LR.F3Rows`; `Step c c′`: the lemma at c, c′ from the
--     hypothesis below their sizes.
--   * `castLemma : F3Rows → CastLemma`: Finding F3's two rows
--     (notes/step2-design.md; left `∀ᶜ` against right `inst` from `∀⊑`
--     to `∀⊑∀`, and left `gen` against right `inst` into `∀⊑∀`) are a
--     premise; every other row is proved.
--   * Every hypothesis at a binder's body is at the body itself (no
--     closing at `★`).  A row that runs the right cast takes its
--     validity in the right store from the hypotheses (`validAt`):
--     `case↦↦`, case 7, `∀instOnlyO`, `caseGenInstO`.
--   * The rows:
--       - a left `id` (`proof.LR.CastCases`, `rowId`), a left
--         `bot-elim` (its source is `∀X.X`, `caseBotL`) and a left
--         `bot-intro` (it blames, `caseBotIntroL`);
--       - every left head against a right `id ★` (`dropIdR`, from the
--         left cast alone, `proof.LR.CastInductionL`, `castLemmaL`);
--       - a left `↦` against a right `↦` (`proof.LR.CastCases2`,
--         `case↦↦`, its hypotheses at the domains and the codomains),
--         against `c′ !` and `？ c′` (`proof.LR.CaseBFun`, `case↦!`,
--         `case↦？`); against `∀ᶜ`, `inst`, `gen`, `bot-intro`, `id ι`,
--         `id Y` the precisions do not exist;
--       - a left `!` against a right `!` (`proof.LR.CastCases4`,
--         `case!!`), a left `？` against a right `？`
--         (`proof.LR.CaseBProj`, `case？？`); against every other right
--         head (but `id ★`) they have no precision;
--       - a left `∀ᶜ` (`step∀`): against `∀ᶜ` (`proof.LR.CaseAll`,
--         `caseAllPair`, `caseAllOnly`; across `∀⊑∀`/`∀⊑` impossible,
--         `crossPO`, `crossOP`), against `↦` (`caseAllFun`), against
--         `c′ !` (`stepAll!`: `bang∀`, `bangO⇒`, `bangO∀` of
--         `proof.LR.CaseBInst`, `proof.LR.CaseBRows`), against `？ c′`
--         (`proj？F`, `proj？A`), against `gen` (case 7,
--         `proof.LR.Case7`, `case7` into `∀⊑∀`, `case7o` into `∀⊑`),
--         against `inst` (case 6, `proof.LR.RightInst`, `rightInst`,
--         from `∀⊑∀` to `∀⊑`: lemma L, then the hypothesis at the whole
--         left cast against the right's body, whose source is linked;
--         `proof.LR.CaseBAllInst`, `∀instOnlyO`, from
--         `∀⊑` to `∀⊑`; from `∀⊑` to `∀⊑∀` Finding F3's
--         `F3Rows.∀instOnly`; from `∀⊑∀` to `∀⊑∀` impossible,
--         `instAllAll`), against `bot-elim`, `bot-intro`, and the
--         targets `∀X.X` (`caseAllVar`); a linked source (`∀⊑ᴸ`)
--         against `↦` or `∀ᶜ` into `∀⊑` (`proof.LR.LinkToOnly`,
--         `linkToOnly↦`, `linkToOnly∀`), the other linked rows are
--         `F3Rows.linkRow`;
--       - a left `inst` (`rowInst`, `stepInst!`): from `∀⊑` case 4
--         (`proof.LR.CaseInstInst`, `caseInstOnly`, its hypothesis at
--         the body against the whole right cast), from `∀⊑∀` against
--         `inst` (`caseInstInst`, its hypothesis at the bodies), other
--         right heads impossible (`instPair`, `pairNotOnly`) or empty
--         (`caseBotR`); against `c′ !` by `instι!`, `bang⇒`, `bang∀`,
--         `bangO⇒`, `bangO∀`;
--       - a left `gen` (`stepGen`, `stepGen!`): against `gen` into `∀⊑∀`
--         case 1 (`proof.LR.CaseGenGen`, `caseGenGen`), into `∀⊑` case
--         5 against a right value cast (`proof.LR.CaseGen`,
--         `caseGenVal`) or a right `inst` (`caseGenInstO`); against
--         `inst` into `∀⊑∀` Finding F3's `F3Rows.genInstPair`; against
--         `c′ !`, `？ c′` by `bangO⇒`, `bangO∀`, `proj？F`, `proj？A`;
--         against `∀ᶜ` into `∀⊑∀` impossible (`genAllPairR`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; +-monoʳ-≤;
  +-monoʳ-<; n≤1+n; n<1+n)
open import Data.Product using (proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)

open import Types
open import Consistency
open import CastTerms using (_《_》; fun; all)
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager; e-↦; e-∀; e-!; e-？;
  e-inst; e-gen)
open import proof.Consistency using (castSize)
open import proof.LR.CastLemma using (CastCase; CastLemma; CastCaseL;
  dropIdR; validAt; nv⊑var)
open import Data.Sum using (inj₁; inj₂)
open import proof.LR.F3Rows using (Below; CaseAt; F3Rows; isLink; notAllInst;
  notAllGen)
open import proof.LR.CastInductionL using (castLemmaL)
open import proof.LR.RightInst using (rightInst)
open import proof.LR.LinkToOnly using (linkToOnly↦; linkToOnly∀)
open import proof.LR.Case7 using (case7; case7o)
open import proof.LR.CastCases using (rowId; caseBotL; caseBotR;
  caseBotIntroL; caseAllVar; caseAllBotIntro; onlyNotIn; onlyNotInι;
  belowBot)
open import proof.LR.CastCases2 using (case↦↦; ↦-lt₁; ↦-lt₂)
open import proof.LR.CastCases4 using (case!!)
open import proof.LR.Positions using (genAllPair; genAllOnly; instAllAll;
  crossPO; crossOP; instPair; nvVar)
open import proof.LR.CaseLAllShapes using (deadZ)
open import proof.LR.CaseAll using (caseAllPair; caseAllOnly; caseAllFun)
open import proof.LR.CaseBFun using (case↦!; case↦？; bang⇒)
open import proof.LR.CaseBProj using (case？？)
open import proof.LR.CaseBInst using (instι!; bang∀; injBot;
  instShape; allShape; shape-sb; sbOf; sfOf; saOf; sb≢sf; sv≢sf; sa≢sf;
  sb≢sa; sv≢sa; sf≢sa)
open import proof.LR.GroundAgree using (deadShape)
open import proof.LR.PrecisionSubst using (only★)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (bangO⇒; bangO∀; proj？F; proj？A;
  allProjShape; noVarShape)
open import proof.LR.CaseBAllInst using (∀instOnlyO)
open import proof.LR.CaseInstInst using (caseInstInst; caseInstOnly)
open import proof.LR.CaseLGen using (shapeG; genValueL)
open import proof.LR.CaseGen using (genShape; projShape; genAllPairR;
  caseGenVal; caseGenInstO)
open import proof.LR.CaseGenGen using (caseGenGen)

------------------------------------------------------------------------
-- The shape of a step
------------------------------------------------------------------------

-- the lemma at two given casts, from the hypothesis below their sizes
Step : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′ → Set₁
Step c c′ =
  Eager c → Eager c′ → Below (castSize c + castSize c′) → CastCase c c′

------------------------------------------------------------------------
-- Measures and impossible shapes
------------------------------------------------------------------------

-- the hypothesis at two binders' bodies is at a smaller pair of casts
lt-bodies : ∀ a a′ → a + a′ < suc a + suc a′
lt-bodies a a′ = s≤s (+-monoʳ-≤ a (n≤1+n a′))

-- the right casts other than an injection and `id ★` (`dropIdR`)
NotBang : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
NotBang (id ★) = ⊥
NotBang (id (‵ ι)) = ⊤
NotBang (id (＇ Y)) = ⊤
NotBang (c ↦ d) = ⊤
NotBang (∀ᶜ c) = ⊤
NotBang (c !) = ⊥
NotBang (？ c) = ⊤
NotBang ((inst c) B≢★) = ⊤
NotBang ((gen c) A≢★) = ⊤
NotBang bot-elim = ⊤
NotBang bot-intro = ⊤

-- a `gen`'s target body has its variable, so it is not `★`
noZero★ : ∀ {Δ} → zero ∈ᵗ (★ {suc Δ}) → ⊥
noZero★ ()

-- a paired variable is not left-only
pairNotOnly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → pair Φ ∋ zero only → ⊥
pairNotOnly ()

-- a left `inst` against a right cast other than an injection and
-- `id ★`, by the source: from `∀⊑` (X left-only) case 4 against the
-- whole right cast (`caseInstOnly`); from `∀⊑∀` a right `inst`
-- (`caseInstInst`), the other right heads impossible (`instPair`) or a
-- right source `∀Y.Y` (`caseBotR`); the other sources contradict
-- `NonVar A` or `zero ∈ᵗ A`
rowInst : F3Rows → ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
  → NotBang c′ → Eager ((inst c) B≢★) → Eager c′
  → Below (castSize ((inst c) B≢★) + castSize c′)
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ `∀ A ⊑ C′) (r : Φt ⊢ B ⊑ D′)
  → CaseAt ((inst c) B≢★) c′ p r
rowInst f3 c B≢★ c′ nb e e′ ih p@(∀⊑ᴸ y a z q) r =
  F3Rows.linkRow f3 ((inst c) B≢★) c′ e e′ ih p r (inj₁ isLink)
rowInst f3 c B≢★ c′ nb (e-inst e₀) e′ ih (∀⊑ a z q) r d n =
  caseInstOnly c B≢★ c′ (ih c c′ e₀ e′ ≤-refl) d n a z q r
rowInst f3 ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih bot-elim r
rowInst f3 ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih bot⊑★ r
rowInst f3 ⦃ z∈A = zA ⦄ c B≢★ c′ nb e e′ ih (∀⊑★ q) r d n w h pC pA vl vr
    hyp = ⊥-elim (deadZ q zA)
rowInst f3 c B≢★ ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) n′) nb (e-inst e₀)
    (e-inst e₀′) ih (∀⊑∀ p₁) r =
  caseInstInst c B≢★ c₁′ n′
    (ih c c₁′ e₀ e₀′ (lt-bodies (castSize c) (castSize c₁′))) p₁ r
rowInst f3 ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@(∀ᶜ c₁′) nb e e′ ih (∀⊑∀ p₁) r
    d n w h pC pA vl vr hyp = ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
rowInst f3 ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@((gen c₁′) n′) nb e e′ ih
    (∀⊑∀ p₁) r d n w h pC pA vl vr hyp =
  ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
rowInst f3 c B≢★ bot-elim nb e e′ ih p@(∀⊑∀ p₁) r d n =
  caseBotR ((inst c) B≢★) bot-elim d n p r
rowInst f3 ⦃ z∈A = zA ⦄ c B≢★ bot-intro nb e e′ ih (∀⊑∀ p₁) r d n w h pC pA vl
    vr hyp = ⊥-elim (pairNotOnly (only★ p₁ zA))
rowInst f3 c B≢★ (c₁′ !) () e e′ ih (∀⊑∀ p₁) r

-- the measure at a right injection's cast
lt! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ G′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
    ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
  → castSize c + castSize c′ < castSize c + castSize (c′ !)
lt! c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

-- the measure at a right `inst`'s body
ltInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (c : ν ⊢ C ∼ A)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) {B≢★ : B′ ≢ ★}
  → castSize c + castSize c′ < castSize c + castSize ((inst c′) B≢★)
ltInst c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

-- the measure at a right projection's cast
lt？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {G′ D′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
    ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′) ⦃ Dns : NonStar D′ ⦄
  → castSize c + castSize c′ < castSize c + castSize (？ c′)
lt？ c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

------------------------------------------------------------------------
-- The induction, from Finding F3's two rows
------------------------------------------------------------------------

module _ (f3 : F3Rows) where

  -- the left cast alone
  lemL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A) → Eager c
    → CastCaseL c
  lemL = castLemmaL (F3Rows.linkLL f3)

  -- a left `∀ᶜ` against a right injection, by its ground and the
  -- target precision
  stepAll! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ G′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (Hᵍ : Ground G′)
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → Step (∀ᶜ c) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  stepAll! c Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p@(∀⊑ᴸ y a z q) r =
    F3Rows.linkRow f3 (∀ᶜ c) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₁ isLink) d n
  stepAll! c Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p r@(∀⊑ᴸ y a z q) =
    F3Rows.linkRow f3 (∀ᶜ c) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₂ isLink) d n
  -- a ground variable: below it no `∀` with its variable
  stepAll! c (＇ Y) (id (＇ _)) e e′ ih d n (∀⊑ a z q) r =
    ⊥-elim (onlyNotIn only-here q z)
  stepAll! c (＇ Y) c′@((inst c₁′) n′) ⦃ Cns = a′ ⦄ =
    ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
  stepAll! c (＇ Y) (？ c₁′) ⦃ Cns = () ⦄
  -- `ι`: the left's target `∀` has no base shape
  stepAll! {B = B} c (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
      with shape-sb (`∀ B) (sbOf (allShape c (‵ ι) c′ a′ p))
  stepAll! {B = B} c (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r | ()
  -- `★ ⇒ ★`
  stepAll! c ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO⇒ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (sfOf (allShape c ★⇒★ c′ a′ p)) w h pC
  stepAll! c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (allShape c ★⇒★ c′ a′ p))))
  stepAll! c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (allShape c ★⇒★ c′ a′ p)))
  -- `∀★`
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      bot⊑★ w h pC pA =
    bang∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h
      pC
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑★ q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC

  -- a left `∀ᶜ`, by the right cast's head; against `inst` and `gen`, by
  -- the shapes of the derivations
  step∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (∀ᶜ c) c′
  -- a linked source against a right value cast, into `∀⊑`
  step∀ c (c₁′ ↦ c₂′) (e-∀ e) e′ ih d n (∀⊑ᴸ y Anv z p₁)
      (∀⊑ Bnv zB r₁) =
    linkToOnly↦ c c₁′ c₂′ (ih c (c₁′ ↦ c₂′) e e′ ≤-refl) y Anv z p₁ Bnv zB
      r₁ d n
  step∀ c (∀ᶜ c₁′) (e-∀ e) e′ ih d n (∀⊑ᴸ y Anv z p₁) (∀⊑ Bnv zB r₁) =
    linkToOnly∀ c c₁′ (ih c (∀ᶜ c₁′) e e′ ≤-refl) y Anv z p₁ Bnv zB r₁ d n
  step∀ c c′ e e′ ih d n p@(∀⊑ᴸ y a z q) r =
    F3Rows.linkRow f3 (∀ᶜ c) c′ e e′ ih p r (inj₁ isLink) d n
  step∀ c c′ e e′ ih d n p r@(∀⊑ᴸ y a z q) =
    F3Rows.linkRow f3 (∀ᶜ c) c′ e e′ ih p r (inj₂ isLink) d n
  step∀ c (id ★) e e′ ih = dropIdR (∀ᶜ c) (lemL (∀ᶜ c) e)
  step∀ c (id (‵ ι)) e e′ ih d n (∀⊑ a z q) r = ⊥-elim (onlyNotInι q z)
  step∀ c (id (＇ Y)) e e′ ih d n (∀⊑ a z q) r =
    ⊥-elim (onlyNotIn only-here q z)
  step∀ c (c₁′ ↦ c₂′) (e-∀ e) e′ ih d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
    caseAllFun c c₁′ c₂′ (ih c (c₁′ ↦ c₂′) e e′ ≤-refl) Anv z p₁ Bnv zB r₁
      d n
  step∀ c c′@(∀ᶜ c₁′) e e′ ih d n p@bot-elim r =
    caseBotL (∀ᶜ c) c′ d n p r
  step∀ c c′@(∀ᶜ c₁′) e e′ ih d n p@(∀⊑∀ p₁) r@bot-elim =
    caseAllVar c c′ d n p r
  step∀ c c′@(∀ᶜ c₁′) e e′ ih d n p@(∀⊑ a z q) r@bot-elim =
    caseAllVar c c′ d n p r
  step∀ c (∀ᶜ c₁′) (e-∀ e) (e-∀ e′) ih d n (∀⊑∀ p₁) (∀⊑∀ r₁) =
    caseAllPair c c₁′ (ih c c₁′ e e′ (lt-bodies (castSize c) (castSize c₁′)))
      p₁ r₁ d n
  step∀ c (∀ᶜ c₁′) (e-∀ e) e′ ih d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
    caseAllOnly c c₁′ (ih c (∀ᶜ c₁′) e e′ ≤-refl) Anv z p₁ Bnv zB r₁ d n
  step∀ c (∀ᶜ c₁′) e e′ ih d n (∀⊑∀ p₁) (∀⊑ Bnv zB r₁) =
    ⊥-elim (crossPO c c₁′ p₁ zB r₁)
  step∀ c (∀ᶜ c₁′) e e′ ih d n (∀⊑ Anv zA p₁) (∀⊑∀ r₁) =
    ⊥-elim (crossOP c c₁′ zA p₁ r₁)
  step∀ c (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) =
    stepAll! c g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄
  step∀ c (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c₁′ ⦃ Bns = b′ ⦄) e@(e-∀ e₀)
      (e-？ e′) ih d n p r w h pC pA =
    proj？F (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄ (ih (∀ᶜ c) c₁′ e e′ (lt？ (∀ᶜ c) c₁′))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift⇒ p (sfOf (allProjShape c ★⇒★ c₁′ b′ r)))) r w h pA
  step∀ c (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c₁′ ⦃ Bns = b′ ⦄) e@(e-∀ e₀)
      (e-？ e′) ih d n p r w h pC pA =
    proj？A (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄ (ih (∀ᶜ c) c₁′ e e′ (lt？ (∀ᶜ c) c₁′))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift∀ p (saOf (allProjShape c ∀★ c₁′ b′ r)))) r w h pA
  step∀ {A = A} c (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r
      with shape-sb (`∀ A) (sbOf (allProjShape c (‵ ι) c₁′ b′ r))
  step∀ {A = A} c (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r | ()
  step∀ {A = A} c (？_ ⦃ Gᵍ = ＇ Y ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r =
    ⊥-elim (noVarShape A (allProjShape c (＇ Y) c₁′ b′ r))
  -- case 7: the right's validity, and the hypothesis at the bodies
  -- (into `∀⊑∀`) or at the left's body against the whole `gen`
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-∀ e) e′@(e-gen e₁′ ni) ih
      d n (∀⊑ Anv z p₁) (∀⊑∀ r₁) =
    case7 c ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′ C≢★
      (λ h → validAt h ((gen c₁′) C≢★) e′)
      (ih c c₁′ e e₁′ (lt-bodies (castSize c) (castSize c₁′)))
      Anv z p₁ r₁ d n
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-∀ e) e′ ih
      d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
    case7o c ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′ C≢★
      (λ h → validAt h ((gen c₁′) C≢★) e′)
      (ih c ((gen c₁′) C≢★) e e′ ≤-refl)
      Anv z p₁ Bnv zB r₁ d n
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) e e′ ih d n (∀⊑ Anv z p₁)
      bot-elim = ⊥-elim (noZero★ zD)
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) e e′ ih d n (∀⊑∀ p₁)
      (∀⊑∀ r₁) =
    ⊥-elim (genAllPair c c₁′ zD p₁ r₁)
  step∀ c c′@((gen c₁′) C≢★) e e′ ih d n p@(∀⊑∀ p₁) r@(∀⊑ Bnv zB r₁)
      with genAllOnly c c′ e′ tt (λ ()) p₁ zB r₁
  step∀ c c′@((gen c₁′) C≢★) e e′ ih d n p@(∀⊑∀ p₁) r@(∀⊑ Bnv zB r₁)
      | refl = caseBotR (∀ᶜ c) c′ d n p r
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) e e′ ih d n (∀⊑∀ p₁)
      bot-elim = ⊥-elim (noZero★ zD)
  step∀ c c′@((gen c₁′) C≢★) e e′ ih d n p@bot-elim r =
    caseBotL (∀ᶜ c) c′ d n p r
  step∀ c ((gen c₁′) C≢★) e e′ ih d n (∀⊑★ q) r = ⊥-elim (C≢★ refl)
  step∀ c ((gen c₁′) C≢★) e e′ ih d n bot⊑★ r = ⊥-elim (C≢★ refl)
  step∀ c c′@bot-elim e e′ ih = caseBotR (∀ᶜ c) c′
  step∀ c c′@bot-intro e e′ ih = caseAllBotIntro c
  -- case 6: from `∀⊑∀` to `∀⊑`, the right's `ν̅` first (lemma L), then
  -- the hypothesis at the whole left cast against the right's body
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e (e-inst e₁′) ih
      d n (∀⊑∀ p₁) r@(∀⊑ Anv z r₁) =
    rightInst (∀ᶜ c) c₁′ B≢★
      (ih (∀ᶜ c) c₁′ e e₁′ (ltInst (∀ᶜ c) c₁′ {B≢★})) p₁ r d n
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e e′ ih
      d n (∀⊑∀ p₁) (∀⊑∀ r₁) =
    ⊥-elim (instAllAll c c₁′ z′ p₁ r₁)
  step∀ c c′@((inst c₁′) B≢★) e e′ ih d n (∀⊑∀ p₁) bot-elim =
    caseAllVar c c′ d n (∀⊑∀ p₁) bot-elim
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑∀ p₁) (∀⊑★ r₁) =
    ⊥-elim (B≢★ refl)
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑∀ p₁) bot⊑★ =
    ⊥-elim (B≢★ refl)
  -- from `∀⊑` to `∀⊑`: the hypothesis at the left's body against the
  -- whole `inst`, after the right's run
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) (e-∀ e) e′ ih
      d n (∀⊑ Cnv z q) (∀⊑ Bnv zB r₁) w h pC pA vl vr hyp =
    ∀instOnlyO c ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★ (ih c ((inst c₁′) B≢★) e e′ ≤-refl)
      d n Cnv z q Bnv zB r₁ w h pC pA vl vr hyp
      (validAt h ((inst c₁′) B≢★) e′)
  -- from `∀⊑` to `∀⊑∀`: Finding F3's open row (a right body `∀ᶜ` is
  -- impossible, `notAllInst`)
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e e′ ih
      d n (∀⊑ Cnv z q) (∀⊑∀ r₁) =
    F3Rows.∀instOnly f3 c ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★
      (notAllInst c c₁′ z q r₁) e e′ ih Cnv z q r₁ d n
  step∀ c c′@((inst c₁′) B≢★) e e′ ih d n p@(∀⊑ Cnv z q) bot-elim =
    caseAllVar c c′ d n p bot-elim
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑ Cnv z q) (∀⊑★ r₁) =
    ⊥-elim (B≢★ refl)
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑ Cnv z q) bot⊑★ =
    ⊥-elim (B≢★ refl)
  step∀ c c′@((inst c₁′) B≢★) e e′ ih d n p@bot-elim r =
    caseBotL (∀ᶜ c) c′ d n p r

  -- a left `↦`, by the right cast's head
  step↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
      {C′ D′ : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
      (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (c ↦ d) c′
  step↦ c d (id ★) e e′ ih = dropIdR (c ↦ d) (lemL (c ↦ d) e)
  step↦ c d (id (‵ ι)) e e′ ih dr n ()
  step↦ c d (id (＇ Y)) e e′ ih dr n ()
  step↦ c d (c₁′ ↦ d₁′) (e-↦ e₁ e₂) (e-↦ e₁′ e₂′) ih =
    case↦↦ c d c₁′ d₁′ (λ h → validAt h c₁′ e₁′)
      (ih c c₁′ e₁ e₁′
        (↦-lt₁ (castSize c) (castSize d) (castSize c₁′) (castSize d₁′)))
      (ih d d₁′ e₂ e₂′
        (↦-lt₂ (castSize c) (castSize d) (castSize c₁′) (castSize d₁′)))
  step↦ c d (∀ᶜ c₁′) e e′ ih dr n ()
  step↦ c d (_! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c₁′ ⦃ Ans = a ⦄) e@(e-↦ e₁ e₂)
      (e-! e′) ih =
    case↦! c d g ⦃ H∼★ = s ⦄ c₁′ ⦃ Cns = a ⦄
      (ih (c ↦ d) c₁′ e e′ (lt! (c ↦ d) c₁′)) (lemL (c ↦ d) e)
  step↦ c d (？_ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c₁′ ⦃ Bns = b ⦄) e@(e-↦ e₁ e₂)
      (e-？ e′) ih =
    case↦？ c d g ⦃ ★∼H = s ⦄ c₁′ ⦃ Dns = b ⦄
      (ih (c ↦ d) c₁′ e e′ (lt？ (c ↦ d) c₁′)) (lemL (c ↦ d) e)
  step↦ c d ((inst c₁′) B≢★) e e′ ih dr n ()
  step↦ c d ((gen c₁′) A≢★) e e′ ih dr n p ()
  step↦ c d c′@bot-elim e e′ ih = caseBotR (c ↦ d) c′
  step↦ c d bot-intro e e′ ih dr n p ()

  -- a left `!`, by the right cast's head
  step! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A G : Ty Δ}
      {C′ D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : ν ⊢ G ∼★ ⦄
      (c : ν ⊢ A ∼ G) ⦃ Ans : NonStar A ⦄ (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (c !) c′
  step! c (id ★) e e′ ih = dropIdR (c !) (lemL (c !) e)
  step! c (id (‵ ι)) e e′ ih d n p ()
  step! c (id (＇ Y)) e e′ ih d n p ()
  step! c (c₁′ ↦ d₁′) e e′ ih d n p ()
  step! c (∀ᶜ c₁′) e e′ ih d n p ()
  step! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄
      (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) (e-! e) (e-! e′) ih =
    case!! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ g′ ⦃ H∼★ = s′ ⦄
      c₁′ ⦃ Cns = a′ ⦄
      (ih c c₁′ e e′ (lt-bodies (castSize c) (castSize c₁′)))
      (lemL c e)
  step! c (？_ c₁′ ⦃ Bns = () ⦄) e e′ ih d n p ★⊑★
  step! c ((inst c₁′) B≢★) e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  step! c ((gen c₁′) A≢★) e e′ ih d n p ()
  step! c bot-elim e e′ ih d n p ()
  step! c bot-intro e e′ ih d n p ()

  -- a left `？`, by the right cast's head
  step？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {G B : Ty Δ}
      {C′ D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄
      (c : ν ⊢ G ∼ B) ⦃ Bns : NonStar B ⦄ (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (？ c) c′
  step？ c (id ★) e e′ ih = dropIdR (？ c) (lemL (？ c) e)
  step？ c (id (‵ ι)) e e′ ih d n ()
  step？ c (id (＇ Y)) e e′ ih d n ()
  step？ c (c₁′ ↦ d₁′) e e′ ih d n ()
  step？ c (∀ᶜ c₁′) e e′ ih d n ()
  step？ c (_! c₁′ ⦃ Ans = () ⦄) e e′ ih d n ★⊑★
  step？ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄
      (？_ ⦃ Gᵍ = g′ ⦄ ⦃ ★∼G = s′ ⦄ c₁′ ⦃ Bns = b′ ⦄) (e-？ e) (e-？ e′)
      ih =
    case？？ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ g′ ⦃ ★∼H = s′ ⦄ c₁′
      ⦃ Dns = b′ ⦄
      (ih c c₁′ e e′ (lt-bodies (castSize c) (castSize c₁′)))
      (lemL c e)
  step？ c ((inst c₁′) B≢★) e e′ ih d n ()
  step？ c ((gen c₁′) A≢★) e e′ ih d n ★⊑★ = ⊥-elim (A≢★ refl)
  step？ c bot-elim e e′ ih d n ()
  step？ c bot-intro e e′ ih d n ()

  -- a left `inst` against a right injection, by its ground and the
  -- target precision
  stepInst! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
      {B : Ty Δ} {C′ G′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (Hᵍ : Ground G′)
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → Step ((inst c) B≢★) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  stepInst! c B≢★ Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p@(∀⊑ᴸ y a z q) r =
    F3Rows.linkRow f3 ((inst c) B≢★)
      (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₁ isLink) d n
  stepInst! c B≢★ Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p r@(∀⊑ᴸ y a z q) =
    F3Rows.linkRow f3 ((inst c) B≢★)
      (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₂ isLink) d n
  -- a ground variable: below it no `∀` with its variable
  stepInst! ⦃ z∈A = zA ⦄ c B≢★ (＇ Y) (id (＇ _)) e e′ ih d n
      (∀⊑ a z q) r = ⊥-elim (onlyNotIn only-here q z)
  stepInst! c B≢★ (＇ Y) c′@((inst c₁′) n′) ⦃ Cns = a′ ⦄ =
    ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
  stepInst! c B≢★ (＇ Y) (？ c₁′) ⦃ Cns = () ⦄
  -- `ι`
  stepInst! c B≢★ (‵ ι) ⦃ H∼★ = ι∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih =
    instι! c B≢★ c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
  -- `★ ⇒ ★`
  stepInst! c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p (⇒⊑★ q₁ q₂) w h pC pA =
    bang⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e) d n p q₁ q₂ w h pC
  stepInst! c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)) w h pC
  stepInst! c B≢★ ★⇒★ c′ e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ι⊑★ =
    ⊥-elim (sb≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (X⊑★ o) =
    ⊥-elim (sv≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (instShape c B≢★ ★⇒★ c′ a′ p))))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  -- `∀★`
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p bot⊑★ w h pC pA =
    bang∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h pC
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (saOf (instShape c B≢★ ∀★ c′ a′ p)) w h pC
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑★ q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (saOf (instShape c B≢★ ∀★ c′ a′ p)) w h pC
  stepInst! c B≢★ ∀★ c′ e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  stepInst! c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ι⊑★ =
    ⊥-elim (sb≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))
  stepInst! c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (X⊑★ o) =
    ⊥-elim (sv≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))
  stepInst! c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (⇒⊑★ q₁ q₂) =
    ⊥-elim (sf≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))

  -- a left `inst`, by the right cast's head
  stepInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
      {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
    → Step ((inst c) B≢★) c′
  stepInst c B≢★ (id ★) e e′ ih =
    dropIdR ((inst c) B≢★) (lemL ((inst c) B≢★) e)
  stepInst c B≢★ c′@(id (‵ ι)) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(id (＇ Y)) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(c₁′ ↦ d₁′) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(∀ᶜ c₁′) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) =
    stepInst! c B≢★ g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄
  stepInst c B≢★ c′@(？ c₁′) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@((inst c₁′) n′) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@((gen c₁′) n′) e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@bot-elim e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@bot-intro e e′ ih d n p r =
    rowInst f3 c B≢★ c′ tt e e′ ih p r d n

  -- a left `gen` against a right injection, by its ground and the
  -- target precision
  stepGen! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ G′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (Hᵍ : Ground G′) ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′)
      ⦃ Cns : NonStar C′ ⦄
    → Step ((gen c) A≢★) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  stepGen! c A≢★ Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p@(∀⊑ᴸ y a z q) r =
    F3Rows.linkRow f3 ((gen c) A≢★)
      (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₁ isLink) d n
  stepGen! c A≢★ Hᵍ ⦃ H∼★ ⦄ c′ ⦃ Cns ⦄ e e′ ih d n p r@(∀⊑ᴸ y a z q) =
    F3Rows.linkRow f3 ((gen c) A≢★)
      (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
      e e′ ih p r (inj₂ isLink) d n
  -- a ground variable or `ι`: a `gen` keeps the shape of `∀`
  stepGen! {B = B} c A≢★ (＇ Y) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r =
    ⊥-elim (noVarShape B (genShape c A≢★ (＇ Y) c′ a′ p))
  stepGen! {B = B} c A≢★ (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
      with shape-sb (`∀ B) (sbOf (genShape c A≢★ (‵ ι) c′ a′ p))
  stepGen! {B = B} c A≢★ (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r | ()
  -- `★ ⇒ ★`
  stepGen! c A≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO⇒ ((gen c) A≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((gen c) A≢★) c′ e e′ (lt! ((gen c) A≢★) c′))
      (lemL ((gen c) A≢★) e) d n p r
      (sfOf (genShape c A≢★ ★⇒★ c′ a′ p)) w h pC
  -- `∀★`
  stepGen! c A≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((gen c) A≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((gen c) A≢★) c′ e e′ (lt! ((gen c) A≢★) c′))
      (lemL ((gen c) A≢★) e) d n p r
      (saOf (genShape c A≢★ ∀★ c′ a′ p)) w h pC
  -- the other targets into `★`: X occurs in B, which is not a variable
  stepGen! ⦃ z∈B = zB ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p (∀⊑★ q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  stepGen! ⦃ Bnv = () ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p bot⊑★
  stepGen! ⦃ z∈B = zB ⦄ c A≢★ ∀★ c′ e e′ ih d n p (∀⊑★ q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  stepGen! ⦃ Bnv = () ⦄ c A≢★ ∀★ c′ e e′ ih d n p bot⊑★

  -- a left `gen`, by the right cast's head
  stepGen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ D′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (c′ : ν′ ⊢ C′ ∼ D′)
    → Step ((gen c) A≢★) c′
  stepGen c A≢★ c′ e e′ ih d n p r@(∀⊑ᴸ y a z q) =
    F3Rows.linkRow f3 ((gen c) A≢★) c′ e e′ ih p r (inj₂ isLink) d n
  stepGen c A≢★ (id ★) e e′ ih =
    dropIdR ((gen c) A≢★) (lemL ((gen c) A≢★) e)
  -- `id ι`, `id Y`: X would occur below `ι` or a variable
  stepGen c A≢★ (id (‵ ι)) e e′ ih d n p (∀⊑ b z q) =
    ⊥-elim (onlyNotInι q z)
  stepGen c A≢★ (id (＇ Y)) e e′ ih d n p (∀⊑ b z q) =
    ⊥-elim (nv⊑var q b)
  -- value casts into `∀⊑`: case 5, the hypothesis at the body against
  -- the whole right cast
  stepGen c A≢★ c′@(c₁′ ↦ d₁′) (e-gen e₀ ni) e′ ih d n p (∀⊑ b z r₁) =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 fun 》) d n p b z r₁
  stepGen c A≢★ c′@(∀ᶜ c₁′) (e-gen e₀ ni) e′ ih d n p (∀⊑ b z r₁) =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 all 》) d n p b z r₁
  stepGen c A≢★ c′@((gen c₁′) C≢★) (e-gen e₀ ni) e′@(e-gen e₀′ ni′) ih d n
      p (∀⊑ b z r₁) =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (genValueL c₁′ C≢★ e₀′ ni′) d n p b z r₁
  -- `∀ᶜ` into `∀⊑∀`: impossible by positions
  stepGen ⦃ z∈B = zB ⦄ c A≢★ (∀ᶜ c₁′) e e′ ih d n p (∀⊑∀ r₁) =
    ⊥-elim (genAllPairR c c₁′ zB p r₁)
  -- case 1: `gen` against `gen` into `∀⊑∀`, the hypothesis at the bodies
  stepGen c A≢★ ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-gen e₀ ni)
      (e-gen e₀′ ni′) ih d n p (∀⊑∀ r₁) =
    caseGenGen ⦃ Dnv = Dnv ⦄ ⦃ zD = zD ⦄ c A≢★ e₀ ni c₁′ C≢★ e₀′ ni′
      (ih c c₁′ e₀ e₀′ (lt-bodies (castSize c) (castSize c₁′)))
      p r₁ d n
  -- a target `∀X.X`: B is not a variable
  stepGen ⦃ Bnv = () ⦄ c A≢★ (∀ᶜ c₁′) e e′ ih d n p bot-elim
  stepGen ⦃ Bnv = () ⦄ c A≢★ ((gen c₁′) C≢★) e e′ ih d n p bot-elim
  -- injections
  stepGen c A≢★ (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) =
    stepGen! c A≢★ g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄
  -- projections: the ground has the shape of the left's source
  stepGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★
      (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c₁′ ⦃ Bns = b′ ⦄) e (e-？ e′) ih d n
      p r w h pC pA =
    proj？F ((gen c) A≢★) c₁′ ⦃ Dns = b′ ⦄
      (ih ((gen c) A≢★) c₁′ e e′ (lt？ ((gen c) A≢★) c₁′))
      (lemL ((gen c) A≢★) e) d n
      (proj₂ (lift⇒ p (trans (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★)
        (sfOf (projShape ★⇒★ c₁′ b′ r)))))
      r w h pA
  stepGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★
      (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c₁′ ⦃ Bns = b′ ⦄) e (e-？ e′) ih d n
      p r w h pC pA =
    proj？A ((gen c) A≢★) c₁′ ⦃ Dns = b′ ⦄
      (ih ((gen c) A≢★) c₁′ e e′ (lt？ ((gen c) A≢★) c₁′))
      (lemL ((gen c) A≢★) e) d n
      (proj₂ (lift∀ p (trans (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★)
        (saOf (projShape ∀★ c₁′ b′ r)))))
      r w h pA
  stepGen {B = B} c A≢★ (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r
      with shape-sb (`∀ B) (sbOf (projShape (‵ ι) c₁′ b′ r))
  stepGen {B = B} c A≢★ (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r
      | ()
  stepGen {B = B} c A≢★ (？_ ⦃ Gᵍ = ＇ Y ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p
      r = ⊥-elim (noVarShape B (projShape (＇ Y) c₁′ b′ r))
  -- `inst`: into `∀⊑` case 5 after the right's run (replayed); into
  -- `∀⊑∀` Finding F3's open row
  stepGen c A≢★ c′@((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) (e-gen e₀ ni) e′ ih
      d n p (∀⊑ b z r₁) w h pC pA vl vr hyp =
    caseGenInstO c A≢★ e₀ ni ⦃ Anv′ = Anv′ ⦄ ⦃ z′ = z′ ⦄ c₁′ B≢★
      (ih c c′ e₀ e′ ≤-refl) d n p b z r₁ w h pC pA vl vr hyp
      (validAt h c′ e′)
  stepGen ⦃ z∈B = zB ⦄ c A≢★ ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e e′ ih d
      n p (∀⊑∀ r₁) =
    F3Rows.genInstPair f3 c A≢★ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★
      (notAllGen c c₁′ zB p r₁) e e′ ih p r₁ d n
  stepGen ⦃ Bnv = () ⦄ c A≢★ ((inst c₁′) B≢★) e e′ ih d n p bot-elim
  stepGen c A≢★ ((inst c₁′) B≢★) e e′ ih d n p (∀⊑★ q) =
    ⊥-elim (B≢★ refl)
  stepGen c A≢★ ((inst c₁′) B≢★) e e′ ih d n p bot⊑★ = ⊥-elim (B≢★ refl)
  -- `bot-elim`: a right source `∀Y.Y` is empty
  stepGen c A≢★ c′@bot-elim e e′ ih = caseBotR ((gen c) A≢★) c′
  -- `bot-intro`: X would occur below `∀Y.Y`
  stepGen ⦃ Bnv = () ⦄ c A≢★ bot-intro e e′ ih d n p (∀⊑∀ (X⊑Y ↔-here))
  stepGen c A≢★ bot-intro e e′ ih d n p (∀⊑∀ (∀⊑ nv z q)) =
    ⊥-elim (onlyNotIn only-here q z)
  stepGen c A≢★ bot-intro e e′ ih d n p (∀⊑∀ (∀⊑ᴸ y nv z q)) =
    ⊥-elim (nvVar nv q)
  stepGen ⦃ z∈B = zB ⦄ c A≢★ bot-intro e e′ ih d n p (∀⊑ nv z q) =
    ⊥-elim (belowBot q zB)

  -- the lemma at two casts, by the left cast's head
  step : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
      {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
    → Step c c′
  step (id a) c′ e e′ ih = rowId a c′
  step (c ↦ d) c′ = step↦ c d c′
  step (∀ᶜ c) c′ = step∀ c c′
  step (c !) c′ = step! c c′
  step (？ c) c′ = step？ c c′
  step ((inst c) B≢★) c′ = stepInst c B≢★ c′
  step ((gen c) A≢★) c′ = stepGen c A≢★ c′
  step bot-elim c′ e e′ ih = caseBotL bot-elim c′
  step bot-intro c′ e e′ ih = caseBotIntroL c′

  -- the hypothesis below every bound, by induction on the bound
  below : ∀ k → Below k
  below zero c c′ e e′ ()
  below (suc k) c c′ e e′ (s≤s le) =
    step c c′ e e′ (λ d d′ ed ed′ lt → below k d d′ ed ed′ (≤-trans lt le))

  castLemma : CastLemma
  castLemma c c′ e e′ = step c c′ e e′ (below (castSize c + castSize c′))
