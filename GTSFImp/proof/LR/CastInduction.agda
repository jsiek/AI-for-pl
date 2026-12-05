module proof.LR.CastInduction where

-- File Charter:
--   * The induction of the cast lemma (`proof.LR.CastLemma`,
--     `CastLemma`): well-founded recursion on the sum of the two casts'
--     sizes (`castSize`), dispatched on the left cast's head
--     (notes/logrel-dgg.md, "The cast lemma: the case table").
--   * `Below k`: the lemma at every pair of eager casts whose sizes sum
--     below k, the induction hypothesis.  `Step c c′`: the lemma at c,
--     c′ from the hypothesis below their sizes.  `CaseAt c c′ p r`: the
--     lemma at given casts and given derivations.
--   * `castLemma` proves `CastLemma`, from the rows:
--       - the row of a left `id` (`proof.LR.CastCases`, `rowId`);
--       - a left `↦` against a right `↦` (`proof.LR.CastCases2`,
--         `case↦↦`), its hypotheses at the domains and at the
--         codomains (`↦-lt₁`, `↦-lt₂`);
--       - a left `∀ᶜ` against a right `bot-intro`
--         (`caseAllBotIntro`);
--       - a left `bot-elim` (its source is `∀X.X`, `caseBotL`) and a
--         left `bot-intro` (it blames, `caseBotIntroL`);
--       - case 6, left `∀ᶜ` against right `inst` from `∀⊑∀` to `∀⊑`
--         (`proof.LR.Case6`, `case6R`), its hypothesis at `c₁`
--         against `c₁′ [ ★/0 ]ᶜ` (`eager-close`, `castSize-case6`);
--       - a left `∀ᶜ` against a right `inst` from `∀⊑` to `∀⊑`
--         (`proof.LR.CaseBAllInst`, `∀instOnlyO`), its hypothesis at
--         `c₁` against the whole `inst`; to `∀⊑∀` (`∀instOnly`) by
--         closing the right's instantiation at `★` first
--         (`proof.LR.CaseBClose`, `RightInst`, with the value-level
--         case 6 `proof.LR.CaseBV6`), its hypothesis at the whole
--         `∀ᶜ c₁` against `c₁′ [ ★/0 ]ᶜ` (`castSize-close`);
--       - a left `∀ᶜ` against a right `bot-elim` (`caseBotR`), and
--         against a right `inst` with `p = bot-elim` (source
--         `∀X.X`), or into `∀X.X ⊑ ∀★` (`caseAllVar`);
--       - every left head against a right `id ★` (`dropIdR`, from
--         the left cast alone, `proof.LR.CastInductionL`, `castLemmaL`,
--         complete); a left `↦`, `!`, `？`
--         against `id ι`, `id Y`: the precisions do not exist.
--       - a left `!` against a right `!` (`proof.LR.CastCases4`,
--         `case!!`; the right the identity at `★ ⇒ ★` or `∀★`, the left
--         not, from the left cast alone);
--       - a left `inst` against a right `c′ !` (`proof.LR.CaseBInst`):
--         at a ground variable impossible (`onlyNotIn`); otherwise the
--         target's shape is the ground's (`instShape`), and into `ι ⊑ ★`,
--         `⇒⊑★`, `∀★ ⊑ ★`, `∀X.X ⊑ ★` it is `instι!`, `bang⇒`, `bang∀`:
--         the right's `ground` step and the hypothesis at `inst c`
--         against c′, or the left cast alone if c′ is the identity.
--   * Case 7 (left `∀ᶜ` against right `gen`), by the shapes of the
--     derivations: from `∀⊑` to `∀⊑∀` (`proof.LR.Case7`, `case7`), its
--     hypothesis at the bodies, and to `∀⊑` (`case7o`), its hypothesis
--     at the left's body against the whole `gen`; a source `∀⊑∀` is
--     impossible (`proof.LR.Positions`, `genAllPair`, `genAllOnly`; a
--     source `∀X.X` is empty, `caseBotR`); a target `bot-elim` has no
--     `gen` (`noZero★`), a source `∀X.X` is empty (`caseBotL`), and a
--     source into `★` is not a `gen`'s.
--   * A left `∀ᶜ` against a right `∀ᶜ` (`proof.LR.CaseAll`): `∀⊑` to
--     `∀⊑` (`caseAllOnly`), `∀⊑∀` to `∀⊑∀` (`caseAllPair`; its new
--     variable by `proof.LR.IdentityCastR`, `selfPairW`), across the
--     two impossible (`crossPO`, `crossOP`).  Against `inst` at `∀⊑∀`
--     to `∀⊑∀`: impossible (`instAllAll`).
--   * A left `↦` against a right `c′ !` or `？ c′` (`proof.LR.CaseBFun`,
--     `case↦!`, `case↦？`): the ground is `★ ⇒ ★`; the hypothesis at the
--     left against c′, or, if c′ is the identity, the left cast alone.
--     Against `∀ᶜ`, `inst`, `gen`, `bot-intro` the precisions do not
--     exist.
--   * A left `？` against a right `？` (`proof.LR.CaseBProj`, `case？？`):
--     the grounds agree; both project, then the hypothesis, or the left
--     cast alone if only the right is the identity.  Against every
--     other right head (but `id ★`) a left `!` or `？` has no
--     precision: `★` is below `★` only.
--   * A left `∀ᶜ` against a right `↦` (`proof.LR.CaseAll`,
--     `caseAllFun`), against `id ι`, `id Y` (impossible: `onlyNotInι`,
--     `onlyNotIn`), and against `c′ !` (`stepAll!`): into `∀★ ⊑ ★`,
--     `∀X.X ⊑ ★` by `bang∀`; other grounds impossible by shapes; into
--     a `∀` over a left-only or a dead variable by `bangO⇒`, `bangO∀`
--     (`proof.LR.CaseBRows`: the hypothesis at the target lifted to the
--     ground, then the right's injection, `proof.LR.CaseBInj`).
--   * A left `∀ᶜ` against a right `？ c′` (`proj？F`, `proj？A`): the
--     ground has the source's shape (`allProjShape`), the right untags,
--     then the hypothesis at the source lifted to the ground.
--   * A left `gen` (`stepGen`): against `gen` into `∀⊑∀` case 1
--     (`proof.LR.CaseGenGen`, `caseGenGen`, its hypothesis at the
--     bodies); into `∀⊑` case 5 against a right value cast
--     (`proof.LR.CaseGen`, `caseGenVal`) or, replayed, a right `inst`
--     (`caseGenInstO`), its hypothesis at the body against the whole
--     right cast; against `c′ !` and `？ c′` by `bangO⇒`, `bangO∀`,
--     `proj？F`, `proj？A` (shapes: `genShape`, `projShape`); against
--     `∀ᶜ` into `∀⊑∀` impossible (`genAllPairR`); against `inst` into
--     `∀⊑∀` by closing the right's instantiation first, as `∀instOnly`
--     (`genInstPair`).
--   * A left `inst` (`rowInst`, against every right head but `c′ !` and
--     `id ★`, by the source; `proof.LR.CaseInstInst`): from `∀⊑` (X
--     left-only) case 4, the hypothesis at the body closed at `★`
--     against the whole right cast (`caseInstOnly`); from `∀⊑∀` a right
--     `inst` (`caseInstInst`, its hypothesis at the bodies opened at
--     `★`, `castSize-instInst`), a right `∀ᶜ` or `gen` impossible
--     (`instPair`), a right `bot-elim` empty (`caseBotR`), a right
--     `bot-intro` impossible (`pairNotOnly`).  A right `c′ !` into a
--     `∀` over a left-only or a dead variable by `bangO⇒`, `bangO∀`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; +-monoʳ-≤;
  +-monoˡ-≤;
  +-mono-≤; +-monoʳ-<; n≤1+n; n<1+n)
open import Data.Product using (proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; fun; all)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager; e-↦; e-∀; e-!; e-？;
  e-inst; e-gen; e-bot-elim; e-bot-intro)
open import proof.Consistency using (castSize)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (CastCase; CastLemma; CastHyp; sL;
  sR; σR; srcI; dropIdR; CastCaseL)
open import proof.LR.CastInductionL using (castLemmaL)
open import proof.LR.CastSubst using (eager-close; castSize-case6;
  castSize-close-≤)
open import proof.LR.Case6 using (case6R)
open import proof.LR.Case7 using (case7; case7o)
open import proof.LR.CastCases using (rowId; caseBotL; caseBotR;
  caseBotIntroL; caseAllVar; caseAllBotIntro; onlyNotIn; onlyNotInι;
  belowBot)
open import proof.LR.CastCases2 using (case↦↦; ↦-lt₁; ↦-lt₂)
open import proof.LR.CastCases4 using (case!!)
open import proof.LR.Positions using (genAllPair; genAllOnly; instAllAll;
  crossPO; crossOP; instPair)
open import proof.LR.CaseLAll using (deadZ)
open import proof.LR.CaseAll using (caseAllPair; caseAllOnly; caseAllFun)
open import proof.LR.CaseBFun using (case↦!; case↦？; bang⇒)
open import proof.LR.CaseBProj using (case？？)
open import proof.LR.CaseBInst using (instι!; bang∀; injR∀; injBot;
  instShape; allShape; shape-sb; sbOf; sfOf; saOf; sb≢sf; sv≢sf; sa≢sf;
  sb≢sa; sv≢sa; sf≢sa)
open import proof.LR.GroundAgree using (deadShape; only★)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (bangO⇒; bangO∀; proj？F; proj？A;
  allProjShape; noVarShape)
open import proof.LR.CaseBAllInst using (∀instOnlyO)
open import proof.LR.CaseInstInst using (caseInstInst; caseInstOnly)
open import proof.LR.CaseLGen using (shapeG)
open import proof.LR.CaseGen using (genShape; projShape; genAllPairR;
  caseGenVal; genValueR; caseGenInstO)
open import proof.LR.CaseGenGen using (caseGenGen)
open import proof.LR.ConvMain using (nv⊑var; ⊑ι-closed)
open import proof.LR.CaseBClose using (module RightInst)
open import proof.LR.CaseBV6 using (v6)

------------------------------------------------------------------------
-- The shapes of the obligations
------------------------------------------------------------------------

-- the lemma at every pair of eager casts whose sizes sum below k
Below : ℕ → Set₁
Below k = ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c → Eager c′ → castSize c + castSize c′ < k → CastCase c c′

-- the lemma at two given casts, from the hypothesis below their sizes
Step : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′ → Set₁
Step c c′ =
  Eager c → Eager c′ → Below (castSize c + castSize c′) → CastCase c c′

-- the lemma at two given casts and two given derivations
CaseAt : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′
  → {Φs Φt : Corr Δ Δ′} → Φs ⊢ C ⊑ C′ → Φt ⊢ A ⊑ A′ → Set₁
CaseAt {Δ} {Δ′} {ν} {ν′} {C} {A} {C′} {A′} c c′ {Φs} {Φt} p r =
  ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (Vl ⟨ subst∼ (sL h) c ⟩) (Vr ⟨ subst∼ (sR h) c′ ⟩)

------------------------------------------------------------------------
-- The cases not yet proved
------------------------------------------------------------------------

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

-- the hypothesis of `caseInstInst` is at a smaller pair of casts
castSize-instInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {A : Ty (suc Δ)} {B : Ty Δ} {A′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    ⦃ Anv′ : NonVar A′ ⦄ ⦃ z∈A′ : zero ∈ᵗ A′ ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
    (c′ : instᵐ ν′ ⊢ A′ ∼ ⇑ᵗ B′) (B′≢★ : B′ ≢ ★)
  → castSize (c [ ★/0 ]ᶜ) + castSize (c′ [ ★/0 ]ᶜ)
    < castSize ((inst c) B≢★) + castSize ((inst c′) B′≢★)
castSize-instInst c B≢★ c′ B′≢★ =
  s≤s (+-mono-≤ (castSize-close-≤ c)
    (≤-trans (castSize-close-≤ c′) (n≤1+n (castSize c′))))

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
rowInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
  → NotBang c′ → Eager ((inst c) B≢★) → Eager c′
  → Below (castSize ((inst c) B≢★) + castSize c′)
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ `∀ A ⊑ C′) (r : Φt ⊢ B ⊑ D′)
  → CaseAt ((inst c) B≢★) c′ p r
rowInst c B≢★ c′ nb (e-inst e₀) e′ ih (∀⊑ a z q) r d n =
  caseInstOnly c B≢★ c′
    (ih (c [ ★/0 ]ᶜ) c′ (eager-close c e₀) e′
      (s≤s (+-monoˡ-≤ (castSize c′) (castSize-close-≤ c))))
    d n a z q r
rowInst ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih bot-elim r
rowInst ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih bot⊑★ r
rowInst ⦃ z∈A = () ⦄ c B≢★ c′ nb e e′ ih ∀★⊑★ r
rowInst ⦃ z∈A = zA ⦄ c B≢★ c′ nb e e′ ih (∀⊑★ ns q) r d n w h pC pA vl vr
    hyp = ⊥-elim (deadZ q zA)
rowInst c B≢★ ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) n′) nb (e-inst e₀)
    (e-inst e₀′) ih (∀⊑∀ p₁) r =
  caseInstInst c B≢★ c₁′ n′
    (ih (c [ ★/0 ]ᶜ) (c₁′ [ ★/0 ]ᶜ) (eager-close c e₀)
      (eager-close c₁′ e₀′) (castSize-instInst c B≢★ c₁′ n′))
    p₁ r
rowInst ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@(∀ᶜ c₁′) nb e e′ ih (∀⊑∀ p₁) r
    d n w h pC pA vl vr hyp = ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
rowInst ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@((gen c₁′) n′) nb e e′ ih
    (∀⊑∀ p₁) r d n w h pC pA vl vr hyp =
  ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
rowInst c B≢★ bot-elim nb e e′ ih p@(∀⊑∀ p₁) r d n =
  caseBotR ((inst c) B≢★) bot-elim d n p r
rowInst ⦃ z∈A = zA ⦄ c B≢★ bot-intro nb e e′ ih (∀⊑∀ p₁) r d n w h pC pA vl
    vr hyp = ⊥-elim (pairNotOnly (only★ p₁ zA))
rowInst c B≢★ (c₁′ !) () e e′ ih (∀⊑∀ p₁) r

-- the hypothesis of `rightInstClose` is at a smaller pair of casts
castSize-close : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (c : ν ⊢ C ∼ A)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → castSize c + castSize (c₁′ [ ★/0 ]ᶜ)
    < castSize c + castSize ((inst c₁′) B≢★)
castSize-close c c₁′ B≢★ =
  +-monoʳ-< (castSize c) (s≤s (castSize-close-≤ c₁′))

-- left `∀ᶜ` against right `inst`, X left-only in the source and paired
-- in the target (into `∀⊑` it is `∀instOnlyO`): the right's
-- instantiation closed at `★` first (`proof.LR.CaseBClose`)
∀instOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ B″ : Ty (suc Δ′)} (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
  → Eager c₁ → Eager c₁′
  → Below (castSize (∀ᶜ c₁) + castSize ((inst c₁′) B≢★))
  → ∀ {Φs Φt : Corr Δ Δ′} (Cnv : NonVar C₁) (z : zero ∈ᵗ C₁)
      (q : only Φs ⊢ C₁ ⊑ `∀ C₁′) (r₁ : pair Φt ⊢ A₁ ⊑ B″)
  → CaseAt (∀ᶜ c₁) ((inst c₁′) B≢★) (∀⊑ Cnv z q) (∀⊑∀ r₁)
∀instOnly c₁ c₁′ B≢★ e e′ ih Cnv z q r₁ d n w h pC pA vl vr hyp =
  RightInst.goal (∀ᶜ c₁) c₁′ B≢★
    (ih (∀ᶜ c₁) (c₁′ [ ★/0 ]ᶜ) (e-∀ e) (eager-close c₁′ e′)
      (castSize-close (∀ᶜ c₁) c₁′ B≢★))
    d (v6 d) n (∀⊑ Cnv z q) (∀⊑∀ r₁) w h pC pA vl vr hyp

-- left `gen` against right `inst`, into `∀⊑∀` (X paired with the
-- binder of the `inst`'s target; into `∀⊑` it is `caseGenInstO`)
genInstPair : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C₁′ B″ : Ty (suc Δ′)} ⦃ Bnv : NonVar B ⦄
    ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
  → Eager ((gen c) A≢★) → Eager ((inst c₁′) B≢★)
  → Below (castSize ((gen c) A≢★) + castSize ((inst c₁′) B≢★))
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′)
      (r₁ : pair Φt ⊢ B ⊑ B″)
  → CaseAt ((gen c) A≢★) ((inst c₁′) B≢★) p (∀⊑∀ r₁)
genInstPair c A≢★ c₁′ B≢★ e (e-inst e′) ih p r₁ d n w h pC pA vl vr
    hyp =
  RightInst.goal ((gen c) A≢★) c₁′ B≢★
    (ih ((gen c) A≢★) (c₁′ [ ★/0 ]ᶜ) e (eager-close c₁′ e′)
      (castSize-close ((gen c) A≢★) c₁′ B≢★))
    d (v6 d) n p (∀⊑∀ r₁) w h pC pA vl vr hyp

-- the measure at a right injection's cast
lt! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {B : Ty Δ}
    {C′ G′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) ⦃ Hᵍ : Ground G′ ⦄
    ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
  → castSize ((inst c) B≢★) + castSize c′
    < castSize ((inst c) B≢★) + castSize (c′ !)
lt! c B≢★ c′ =
  +-monoʳ-< (castSize ((inst c) B≢★)) (n<1+n (castSize c′))

------------------------------------------------------------------------
-- The induction
------------------------------------------------------------------------

module _ where

  -- the left cast alone
  lemL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A) → Eager c
    → CastCaseL c
  lemL = castLemmaL

  -- a left `∀ᶜ` against a right injection, by its ground and the
  -- target precision
  stepAll! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ G′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (Hᵍ : Ground G′)
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → Step (∀ᶜ c) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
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
    bangO⇒ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄
      (ih (∀ᶜ c) c′ e e′ (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c′))))
      (lemL (∀ᶜ c) e) d n p r (sfOf (allShape c ★⇒★ c′ a′ p)) w h pC
  stepAll! c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ∀★⊑★ =
    ⊥-elim (sa≢sf (sfOf (allShape c ★⇒★ c′ a′ p)))
  stepAll! c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ ns q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (allShape c ★⇒★ c′ a′ p))))
  stepAll! c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (allShape c ★⇒★ c′ a′ p)))
  -- `∀★`
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      ∀★⊑★ w h pC pA =
    bang∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄
      (ih (∀ᶜ c) c′ e e′ (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c′))))
      (lemL (∀ᶜ c) e) d n p (∀⊑∀ ★⊑★) ∀★⊑★ (λ {k} {w₁} → injR∀ d k w₁) w h pC
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      bot⊑★ w h pC pA =
    bang∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄
      (ih (∀ᶜ c) c′ e e′ (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c′))))
      (lemL (∀ᶜ c) e) d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h pC
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄
      (ih (∀ᶜ c) c′ e e′ (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c′))))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC
  stepAll! c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑★ ns q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄
      (ih (∀ᶜ c) c′ e e′ (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c′))))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC

  -- a left `∀ᶜ`, by the right cast's head; against `inst`, by the
  -- shapes of the derivations
  step∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (∀ᶜ c) c′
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
    caseAllPair c c₁′
      (ih c c₁′ e e′ (s≤s (+-monoʳ-≤ (castSize c) (n≤1+n (castSize c₁′)))))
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
    proj？F (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄
      (ih (∀ᶜ c) c₁′ e e′
        (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c₁′))))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift⇒ p (sfOf (allProjShape c ★⇒★ c₁′ b′ r)))) r w h pA
  step∀ c (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c₁′ ⦃ Bns = b′ ⦄) e@(e-∀ e₀)
      (e-？ e′) ih d n p r w h pC pA =
    proj？A (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄
      (ih (∀ᶜ c) c₁′ e e′
        (+-monoʳ-< (castSize (∀ᶜ c)) (n<1+n (castSize c₁′))))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift∀ p (saOf (allProjShape c ∀★ c₁′ b′ r)))) r w h pA
  step∀ {A = A} c (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r
      with shape-sb (`∀ A) (sbOf (allProjShape c (‵ ι) c₁′ b′ r))
  step∀ {A = A} c (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r | ()
  step∀ {A = A} c (？_ ⦃ Gᵍ = ＇ Y ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih d n p r =
    ⊥-elim (noVarShape A (allProjShape c (＇ Y) c₁′ b′ r))
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-∀ e) (e-gen e′ ni) ih
      d n (∀⊑ Anv z p₁) (∀⊑∀ r₁) =
    case7 c ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′ C≢★
      (ih c c₁′ e e′ (s≤s (+-monoʳ-≤ (castSize c) (n≤1+n (castSize c₁′)))))
      Anv z p₁ r₁ d n
  step∀ c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-∀ e) (e-gen e′ ni) ih
      d n (∀⊑ Anv z p₁) (∀⊑ Bnv zB r₁) =
    case7o c ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′ C≢★
      (ih c ((gen c₁′) C≢★) e (e-gen e′ ni) ≤-refl)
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
  step∀ c ((gen c₁′) C≢★) e e′ ih d n ∀★⊑★ r = ⊥-elim (C≢★ refl)
  step∀ c ((gen c₁′) C≢★) e e′ ih d n (∀⊑★ ns q) r = ⊥-elim (C≢★ refl)
  step∀ c ((gen c₁′) C≢★) e e′ ih d n bot⊑★ r = ⊥-elim (C≢★ refl)
  step∀ c c′@bot-elim e e′ ih = caseBotR (∀ᶜ c) c′
  step∀ c c′@bot-intro e e′ ih = caseAllBotIntro c
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑∀ p₁) (∀⊑ Anv z r₁) w h pC pA vl vr hyp =
    case6R c c₁′ B≢★ d n p₁ Anv z r₁ w h pC pA vl vr
      (ih c (c₁′ [ ★/0 ]ᶜ) e (eager-close c₁′ e′)
        (castSize-case6 c c₁′ B≢★))
      hyp
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e e′ ih
      d n (∀⊑∀ p₁) (∀⊑∀ r₁) =
    ⊥-elim (instAllAll c c₁′ z′ p₁ r₁)
  step∀ c c′@((inst c₁′) B≢★) e e′ ih d n (∀⊑∀ p₁) bot-elim =
    caseAllVar c c′ d n (∀⊑∀ p₁) bot-elim
  step∀ c ((inst c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑∀ p₁) ∀★⊑★ w h pC pA vl vr hyp = ⊥-elim (B≢★ refl)
  step∀ c ((inst c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑∀ p₁) (∀⊑★ ns r₁) w h pC pA vl vr hyp = ⊥-elim (B≢★ refl)
  step∀ c ((inst c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑∀ p₁) bot⊑★ w h pC pA vl vr hyp = ⊥-elim (B≢★ refl)
  step∀ c ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑ Cnv z q) (∀⊑ Bnv zB r₁) w h pC pA vl vr hyp =
    ∀instOnlyO c ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★
      (ih c ((inst c₁′) B≢★) e (e-inst e′) ≤-refl) d n Cnv z q Bnv zB r₁
      w h pC pA vl vr hyp
  step∀ c ((inst c₁′) B≢★) (e-∀ e) (e-inst e′) ih
      d n (∀⊑ Cnv z q) (∀⊑∀ r₁) w h pC pA vl vr hyp =
    ∀instOnly c c₁′ B≢★ e e′ ih Cnv z q r₁ d n w h pC pA vl vr hyp
  step∀ c c′@((inst c₁′) B≢★) e e′ ih d n p@(∀⊑ Cnv z q) bot-elim =
    caseAllVar c c′ d n p bot-elim
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑ Cnv z q) ∀★⊑★ =
    ⊥-elim (B≢★ refl)
  step∀ c ((inst c₁′) B≢★) e e′ ih d n (∀⊑ Cnv z q) (∀⊑★ ns r₁) =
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
    case↦↦ c d c₁′ d₁′
      (ih c c₁′ e₁ e₁′
        (↦-lt₁ (castSize c) (castSize d) (castSize c₁′) (castSize d₁′)))
      (ih d d₁′ e₂ e₂′
        (↦-lt₂ (castSize c) (castSize d) (castSize c₁′) (castSize d₁′)))
  step↦ c d (∀ᶜ c₁′) e e′ ih dr n ()
  step↦ c d (_! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c₁′ ⦃ Ans = a ⦄) e@(e-↦ e₁ e₂)
      (e-! e′) ih =
    case↦! c d g ⦃ H∼★ = s ⦄ c₁′ ⦃ Cns = a ⦄
      (ih (c ↦ d) c₁′ e e′
        (+-monoʳ-< (castSize (c ↦ d)) (n<1+n (castSize c₁′))))
      (lemL (c ↦ d) e)
  step↦ c d (？_ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c₁′ ⦃ Bns = b ⦄) e@(e-↦ e₁ e₂)
      (e-？ e′) ih =
    case↦？ c d g ⦃ ★∼H = s ⦄ c₁′ ⦃ Dns = b ⦄
      (ih (c ↦ d) c₁′ e e′
        (+-monoʳ-< (castSize (c ↦ d)) (n<1+n (castSize c₁′))))
      (lemL (c ↦ d) e)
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
      (ih c c₁′ e e′
        (s≤s (+-monoʳ-≤ (castSize c) (n≤1+n (castSize c₁′)))))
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
      (ih c c₁′ e e′
        (s≤s (+-monoʳ-≤ (castSize c) (n≤1+n (castSize c₁′)))))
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
  -- a ground variable: below it no `∀` with its variable
  stepInst! ⦃ z∈A = zA ⦄ c B≢★ (＇ Y) (id (＇ _)) e e′ ih d n
      (∀⊑ a z q) r = ⊥-elim (onlyNotIn only-here q z)
  stepInst! c B≢★ (＇ Y) c′@((inst c₁′) n′) ⦃ Cns = a′ ⦄ =
    ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
  stepInst! c B≢★ (＇ Y) (？ c₁′) ⦃ Cns = () ⦄
  -- `ι`
  stepInst! c B≢★ (‵ ι) ⦃ H∼★ = ι∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih =
    instι! c B≢★ c′ ⦃ Cns = a′ ⦄ (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′))
      (lemL ((inst c) B≢★) e)
  -- `★ ⇒ ★`
  stepInst! c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p (⇒⊑★ q₁ q₂) w h pC pA =
    bang⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
      d n p q₁ q₂ w h pC
  stepInst! c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
      d n p r (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)) w h pC
  stepInst! c B≢★ ★⇒★ c′ e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ι⊑★ =
    ⊥-elim (sb≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (X⊑★ o) =
    ⊥-elim (sv≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ∀★⊑★ =
    ⊥-elim (sa≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ ns q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (instShape c B≢★ ★⇒★ c′ a′ p))))
  stepInst! c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  -- `∀★`
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p ∀★⊑★ w h pC pA =
    bang∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
      d n p (∀⊑∀ ★⊑★) ∀★⊑★ (λ {k} {w₁} → injR∀ d k w₁) w h pC
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p bot⊑★ w h pC pA =
    bang∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
      d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h pC
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
      d n p r (saOf (instShape c B≢★ ∀★ c′ a′ p)) w h pC
  stepInst! c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑★ ns q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! c B≢★ c′)) (lemL ((inst c) B≢★) e)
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
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(id (＇ Y)) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(c₁′ ↦ d₁′) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@(∀ᶜ c₁′) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) =
    stepInst! c B≢★ g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄
  stepInst c B≢★ c′@(？ c₁′) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@((inst c₁′) n′) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@((gen c₁′) n′) e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@bot-elim e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n
  stepInst c B≢★ c′@bot-intro e e′ ih d n p r =
    rowInst c B≢★ c′ tt e e′ ih p r d n

  -- a left `gen` against a right injection, by its ground and the
  -- target precision
  stepGen! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ G′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (Hᵍ : Ground G′) ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′)
      ⦃ Cns : NonStar C′ ⦄
    → Step ((gen c) A≢★) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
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
      (ih ((gen c) A≢★) c′ e e′
        (+-monoʳ-< (castSize ((gen c) A≢★)) (n<1+n (castSize c′))))
      (lemL ((gen c) A≢★) e) d n p r
      (sfOf (genShape c A≢★ ★⇒★ c′ a′ p)) w h pC
  -- `∀★`
  stepGen! c A≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((gen c) A≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((gen c) A≢★) c′ e e′
        (+-monoʳ-< (castSize ((gen c) A≢★)) (n<1+n (castSize c′))))
      (lemL ((gen c) A≢★) e) d n p r
      (saOf (genShape c A≢★ ∀★ c′ a′ p)) w h pC
  -- the other targets into `★`: X occurs in B, which is not a variable
  stepGen! ⦃ z∈B = () ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p ∀★⊑★
  stepGen! ⦃ z∈B = zB ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p (∀⊑★ ns q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  stepGen! ⦃ Bnv = () ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p bot⊑★
  stepGen! ⦃ z∈B = () ⦄ c A≢★ ∀★ c′ e e′ ih d n p ∀★⊑★
  stepGen! ⦃ z∈B = zB ⦄ c A≢★ ∀★ c′ e e′ ih d n p (∀⊑★ ns q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  stepGen! ⦃ Bnv = () ⦄ c A≢★ ∀★ c′ e e′ ih d n p bot⊑★

  -- a left `gen`, by the right cast's head
  stepGen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ D′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (c′ : ν′ ⊢ C′ ∼ D′)
    → Step ((gen c) A≢★) c′
  stepGen c A≢★ (id ★) e e′ ih =
    dropIdR ((gen c) A≢★) (lemL ((gen c) A≢★) e)
  -- `id ι`, `id Y`: X would occur below `ι` or a variable
  stepGen c A≢★ (id (‵ ι)) e e′ ih d n p (∀⊑ b z q) =
    ⊥-elim (⊑ι-closed q z)
  stepGen c A≢★ (id (＇ Y)) e e′ ih d n p (∀⊑ b z q) =
    ⊥-elim (nv⊑var q b)
  -- value casts into `∀⊑`: case 5, the hypothesis at the body against
  -- the whole right cast
  stepGen c A≢★ c′@(c₁′ ↦ d₁′) (e-gen e₀ ni) e′ ih d n p (∀⊑ b z r₁) =
    caseGenVal c A≢★ c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s v → v 《 fun 》) d n p b z r₁
  stepGen c A≢★ c′@(∀ᶜ c₁′) (e-gen e₀ ni) e′ ih d n p (∀⊑ b z r₁) =
    caseGenVal c A≢★ c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s v → v 《 all 》) d n p b z r₁
  stepGen c A≢★ c′@((gen c₁′) C≢★) (e-gen e₀ ni) e′ ih d n p
      (∀⊑ b z r₁) =
    caseGenVal c A≢★ c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (genValueR c₁′ C≢★) d n p b z r₁
  -- `∀ᶜ` into `∀⊑∀`: impossible by positions
  stepGen ⦃ z∈B = zB ⦄ c A≢★ (∀ᶜ c₁′) e e′ ih d n p (∀⊑∀ r₁) =
    ⊥-elim (genAllPairR c c₁′ zB p r₁)
  -- case 1: `gen` against `gen` into `∀⊑∀`, the hypothesis at the bodies
  stepGen c A≢★ ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-gen e₀ ni)
      (e-gen e₀′ ni′) ih d n p (∀⊑∀ r₁) =
    caseGenGen ⦃ Dnv = Dnv ⦄ ⦃ zD = zD ⦄ c A≢★ c₁′ C≢★
      (ih c c₁′ e₀ e₀′
        (s≤s (+-monoʳ-≤ (castSize c) (n≤1+n (castSize c₁′)))))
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
      (ih ((gen c) A≢★) c₁′ e e′
        (+-monoʳ-< (castSize ((gen c) A≢★)) (n<1+n (castSize c₁′))))
      (lemL ((gen c) A≢★) e) d n
      (proj₂ (lift⇒ p (trans (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★)
        (sfOf (projShape ★⇒★ c₁′ b′ r)))))
      r w h pA
  stepGen ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★
      (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c₁′ ⦃ Bns = b′ ⦄) e (e-？ e′) ih d n
      p r w h pC pA =
    proj？A ((gen c) A≢★) c₁′ ⦃ Dns = b′ ⦄
      (ih ((gen c) A≢★) c₁′ e e′
        (+-monoʳ-< (castSize ((gen c) A≢★)) (n<1+n (castSize c₁′))))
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
  -- `∀⊑∀` open (`genInstPair`)
  stepGen c A≢★ c′@((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) (e-gen e₀ ni) e′ ih
      d n p (∀⊑ b z r₁) =
    caseGenInstO c A≢★ ⦃ Anv′ = Anv′ ⦄ ⦃ z′ = z′ ⦄ c₁′ B≢★
      (ih c c′ e₀ e′ ≤-refl) d n p b z r₁
  stepGen c A≢★ ((inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′) B≢★) e e′ ih d n p
      (∀⊑∀ r₁) =
    genInstPair c A≢★ ⦃ Anv′ = Anv′ ⦄ ⦃ z′ = z′ ⦄ c₁′ B≢★ e e′ ih p r₁ d n
  stepGen ⦃ Bnv = () ⦄ c A≢★ ((inst c₁′) B≢★) e e′ ih d n p bot-elim
  stepGen c A≢★ ((inst c₁′) B≢★) e e′ ih d n p ∀★⊑★ = ⊥-elim (B≢★ refl)
  stepGen c A≢★ ((inst c₁′) B≢★) e e′ ih d n p (∀⊑★ ns q) =
    ⊥-elim (B≢★ refl)
  stepGen c A≢★ ((inst c₁′) B≢★) e e′ ih d n p bot⊑★ = ⊥-elim (B≢★ refl)
  -- `bot-elim`: a right source `∀Y.Y` is empty
  stepGen c A≢★ c′@bot-elim e e′ ih = caseBotR ((gen c) A≢★) c′
  -- `bot-intro`: X would occur below `∀Y.Y`
  stepGen ⦃ Bnv = () ⦄ c A≢★ bot-intro e e′ ih d n p (∀⊑∀ (X⊑Y ↔-here))
  stepGen c A≢★ bot-intro e e′ ih d n p (∀⊑∀ (∀⊑ nv z q)) =
    ⊥-elim (onlyNotIn only-here q z)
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
