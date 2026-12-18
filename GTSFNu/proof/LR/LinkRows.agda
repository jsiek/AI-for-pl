module proof.LR.LinkRows where

-- File Charter:
--   * Option Q's rows of the cast induction (notes/step2-q-check.md):
--     `linkRows` proves `F3Rows.linkRow`, every row whose source or
--     target derivation has head `∀⊑ᴸ`, by the left and the right
--     heads as `proof.LR.CastInduction` dispatches, with the hypothesis
--     `Below` at the pairs the analogous `∀⊑` rows use.
--   * Every row against a right `inst` is `RightInst.rightInstRow`.
--   * Premises: two rows not yet proved (`LinkOpen`):
--       - `instLink`: left `inst` from `∀⊑ᴸ`, against a right cast other
--         than an injection, `id ★` and `inst`, the hypothesis at the
--         left body against the whole right cast (as
--         `CaseInstInst.caseInstOnly`).  Example: left
--         `inst (？X ↦ X!)` on `Λ ƛ x`, right `id Y ↦ id Y`, from
--         `∀X.X→X ⊑ Y→Y` (X linked to Y) to `★→★ ⊑ Y→Y`.
--       - `genLinkVal`: left `gen` into `∀⊑ᴸ`, against a right value
--         cast (as `CaseGen.caseGenVal`).  Example: left
--         `gen ((X!) ↦ (？X))`, right `id Y ↦ id Y`, from `★→★ ⊑ Y→Y` to
--         `∀X.X→X ⊑ Y→Y`.
--   * Every other link row is proved: lemma L with both bodies linked
--     (`proof.LR.LinkLL`, `linkLL`, for `castLemmaL`), `linkToLink`
--     (`proof.LR.LinkLL`), `onlyToLink` (`proof.LR.LinkRowsOnly`),
--     `LinkToOnly.linkToOnly`, a generic row of the cast lemma
--     (`rowId`, `caseBotL`, `caseBotR`, `dropIdR`, `bangO⇒`, `bangO∀`,
--     `proj？F`, `caseInstOnly`, `caseGenVal`, …), or empty (positions,
--     `proof.LR.LinkPos`; `∀⊑ᴸ★⊥`; `nvVar`; occurrence).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; suc; _+_; _<_; s≤s)
open import Data.Nat.Properties using (≤-refl; +-monoʳ-≤; +-monoʳ-<;
  n≤1+n; n<1+n)
open import Data.Product using (proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)

open import Types
open import Consistency
open import CastTerms using (_《_》; fun; all)
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager; NotInst; e-↦; e-∀; e-!; e-？;
  e-inst; e-gen)
open import proof.Consistency using (castSize)
open import proof.LR.CastLemma using (CastCase; CastCaseL; dropIdR;
  nv⊑var)
open import proof.LR.CastRows using (Below; CaseAt; IsLink; isLink)
open import proof.LR.CastInductionL using (castLemmaL)
open import proof.LR.RightInst using (rightInstRow)
open import proof.LR.LinkLL using (linkLL; linkToLink)
open import proof.LR.LinkRowsOnly using (onlyToLink)
open import proof.LR.LinkToOnly using (ValueCast; linkToOnly;
  linkToOnly↦; linkToOnly∀)
open import proof.LR.LinkPos using (crossLP; genLinkPair; pairLink)
open import proof.LR.CastCases using (rowId; caseBotL; caseBotR;
  caseBotIntroL; caseAllVar; caseAllBotIntro; onlyNotIn; onlyNotInι;
  belowBot)
open import proof.LR.CastCases4 using (case!!)
open import proof.LR.Positions using (instPair; nvVar)
open import proof.LR.PrecisionSubst using (only★; ∀⊑ᴸ★⊥)
open import proof.LR.CaseLAllShapes using (deadZ)
open import proof.LR.CaseBFun using (bang⇒)
open import proof.LR.CaseBProj using (case？？)
open import proof.LR.CaseBInst using (instι!; bang∀; injBot;
  instShape; allShape; shape-sb; sbOf; sfOf; saOf; sb≢sf; sv≢sf; sa≢sf;
  sb≢sa; sv≢sa; sf≢sa)
open import proof.LR.GroundAgree using (deadShape)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (bangO⇒; bangO∀; proj？F; proj？A;
  allProjShape; noVarShape)
open import proof.LR.CaseInstInst using (caseInstOnly)
open import proof.LR.CaseLGen using (shapeG; genValueL)
open import proof.LR.CaseGen using (genShape; projShape; genAllPairR;
  caseGenVal)
open import proof.LR.CaseGenGen using (caseGenGen)

------------------------------------------------------------------------
-- The statements
------------------------------------------------------------------------

-- `F3Rows.linkRow`'s type
LinkRow : Set₁
LinkRow = ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c → Eager c′ → Below (castSize c + castSize c′)
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ A′)
  → IsLink p ⊎ IsLink r → CaseAt c c′ p r

-- the link rows not yet proved
record LinkOpen : Set₁ where
  field
    -- left `inst` from `∀⊑ᴸ`, the hypothesis at its body against the
    -- whole right cast
    instLink : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
        {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
        (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
      → CastCase c c′
      → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (a : NonVar A)
        (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′)
      → CaseAt ((inst c) B≢★) c′ (∀⊑ᴸ y a z p₁) r
    -- left `gen` into `∀⊑ᴸ`, against a right value cast
    genLinkVal : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
        {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
        (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
      → ∀ {C′ T′ : Ty Δ′} (g : ν′ ⊢ C′ ∼ T′) → T′ ≢ ★ → CastCase c g
      → ValueCast g
      → ∀ {Φs Φt : Corr Δ Δ′} {Y′} (p : Φs ⊢ A ⊑ C′) (yt : Φt ∋ Y′ rv)
        (b : NonVar B) (z : zero ∈ᵗ B) (r₁ : link Y′ Φt ⊢ B ⊑ T′)
      → CaseAt ((gen c) A≢★) g p (∀⊑ᴸ yt b z r₁)

open LinkOpen

------------------------------------------------------------------------
-- Measures and shapes
------------------------------------------------------------------------

private
  Step : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
      {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′ → Set₁
  Step c c′ =
    Eager c → Eager c′ → Below (castSize c + castSize c′) → CastCase c c′

  lt-bodies : ∀ a a′ → a + a′ < suc a + suc a′
  lt-bodies a a′ = s≤s (+-monoʳ-≤ a (n≤1+n a′))

  lt! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
      {C′ G′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → castSize c + castSize c′ < castSize c + castSize (c′ !)
  lt! c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

  lt？ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
      {G′ D′ : Ty Δ′} (c : ν ⊢ C ∼ A) ⦃ Hᵍ : Ground G′ ⦄
      ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′) ⦃ Dns : NonStar D′ ⦄
    → castSize c + castSize c′ < castSize c + castSize (？ c′)
  lt？ c c′ = +-monoʳ-< (castSize c) (n<1+n (castSize c′))

  noZero★ : ∀ {Δ} → zero ∈ᵗ (★ {suc Δ}) → ⊥
  noZero★ ()

  pairNotOnly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → pair Φ ∋ zero only → ⊥
  pairNotOnly ()

  -- the right heads of `rowInstL`: not an injection, `id ★` or `inst`
  NotBI : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
  NotBI (id ★) = ⊥
  NotBI (id (‵ ι)) = ⊤
  NotBI (id (＇ Y)) = ⊤
  NotBI (c ↦ d) = ⊤
  NotBI (∀ᶜ c) = ⊤
  NotBI (c !) = ⊥
  NotBI (？ c) = ⊤
  NotBI ((inst c) B≢★) = ⊥
  NotBI ((gen c) A≢★) = ⊤
  NotBI bot-elim = ⊤
  NotBI bot-intro = ⊤

------------------------------------------------------------------------
-- The rows
------------------------------------------------------------------------

module _ (op : LinkOpen) where

  private
    lemL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} (c : ν ⊢ C ∼ A) → Eager c
      → CastCaseL c
    lemL = castLemmaL linkLL

  -- a left `∀ᶜ` against a right injection (as `stepAll!`)
  allBang : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ G′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (Hᵍ : Ground G′)
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → Step (∀ᶜ c) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  allBang c (＇ Y) (id (＇ _)) e e′ ih d n (∀⊑ a z q) r =
    ⊥-elim (onlyNotIn only-here q z)
  allBang c (＇ Y) (id (＇ _)) e e′ ih d n (∀⊑ᴸ y a z q) r =
    ⊥-elim (nvVar a q)
  allBang c (＇ Y) c′@((inst c₁′) n′) ⦃ Cns = a′ ⦄ =
    ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
  allBang c (＇ Y) (？ c₁′) ⦃ Cns = () ⦄
  allBang {B = B} c (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
      with shape-sb (`∀ B) (sbOf (allShape c (‵ ι) c′ a′ p))
  allBang {B = B} c (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r | ()
  allBang c ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO⇒ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (sfOf (allShape c ★⇒★ c′ a′ p)) w h pC
  allBang c ★⇒★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) = ⊥-elim (∀⊑ᴸ★⊥ z q)
  allBang c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (allShape c ★⇒★ c′ a′ p))))
  allBang c ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (allShape c ★⇒★ c′ a′ p)))
  allBang c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      bot⊑★ w h pC pA =
    bang∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h
      pC
  allBang c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC
  allBang c ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-∀ e₀) (e-! e′) ih d n p
      r@(∀⊑★ q) w h pC pA =
    bangO∀ (∀ᶜ c) c′ ⦃ Cns = a′ ⦄ (ih (∀ᶜ c) c′ e e′ (lt! (∀ᶜ c) c′))
      (lemL (∀ᶜ c) e) d n p r (saOf (allShape c ∀★ c′ a′ p)) w h pC
  allBang c ∀★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) = ⊥-elim (∀⊑ᴸ★⊥ z q)

  -- a left `∀ᶜ` against a right projection (as `step∀`)
  allProj : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {G′ D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (Hᵍ : Ground G′)
      ⦃ ★∼H : ν′ ⊢★∼ G′ ⦄ (c′ : ν′ ⊢ G′ ∼ D′) ⦃ Dns : NonStar D′ ⦄
    → Step (∀ᶜ c) (？_ ⦃ Gᵍ = Hᵍ ⦄ ⦃ ★∼G = ★∼H ⦄ c′ ⦃ Bns = Dns ⦄)
  allProj c ★⇒★ ⦃ ★∼H = ★∼⇒ ⦄ c₁′ ⦃ Dns = b′ ⦄ e@(e-∀ e₀) (e-？ e′) ih d n
      p r w h pC pA =
    proj？F (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄ (ih (∀ᶜ c) c₁′ e e′ (lt？ (∀ᶜ c) c₁′))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift⇒ p (sfOf (allProjShape c ★⇒★ c₁′ b′ r)))) r w h pA
  allProj c ∀★ ⦃ ★∼H = ★∼∀ ⦄ c₁′ ⦃ Dns = b′ ⦄ e@(e-∀ e₀) (e-？ e′) ih d n
      p r w h pC pA =
    proj？A (∀ᶜ c) c₁′ ⦃ Dns = b′ ⦄ (ih (∀ᶜ c) c₁′ e e′ (lt？ (∀ᶜ c) c₁′))
      (lemL (∀ᶜ c) e) d n
      (proj₂ (lift∀ p (saOf (allProjShape c ∀★ c₁′ b′ r)))) r w h pA
  allProj {A = A} c (‵ ι) c₁′ ⦃ Dns = b′ ⦄ e e′ ih d n p r
      with shape-sb (`∀ A) (sbOf (allProjShape c (‵ ι) c₁′ b′ r))
  allProj {A = A} c (‵ ι) c₁′ ⦃ Dns = b′ ⦄ e e′ ih d n p r | ()
  allProj {A = A} c (＇ Y) c₁′ ⦃ Dns = b′ ⦄ e e′ ih d n p r =
    ⊥-elim (noVarShape A (allProjShape c (＇ Y) c₁′ b′ r))

  -- a left `∀ᶜ` from a source `∀⊑ᴸ`, against a right cast other than an
  -- injection, a projection, `inst`, `id ★`, `bot-elim`, `bot-intro`
  allLinkP : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ D′)
    → Eager (∀ᶜ c) → Eager c′ → Below (castSize (∀ᶜ c) + castSize c′)
    → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (Anv : NonVar A)
      (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′) (r : Φt ⊢ `∀ B ⊑ D′)
    → CaseAt (∀ᶜ c) c′ (∀⊑ᴸ y Anv z p₁) r
  allLinkP c (id ★) e e′ ih y Anv z p₁ r d n =
    dropIdR (∀ᶜ c) (lemL (∀ᶜ c) e) d n (∀⊑ᴸ y Anv z p₁) r
  allLinkP c (id (‵ ι)) e e′ ih y Anv z p₁ r d n =
    ⊥-elim (onlyNotInι p₁ z)
  allLinkP c (id (＇ Y)) e e′ ih y Anv z p₁ r d n = ⊥-elim (nvVar Anv p₁)
  allLinkP c (c₁′ ↦ c₂′) (e-∀ e) e′ ih y Anv z p₁ (∀⊑ Bnv zB r₁) =
    linkToOnly↦ c c₁′ c₂′ (ih c (c₁′ ↦ c₂′) e e′ ≤-refl) y Anv z p₁ Bnv zB
      r₁
  allLinkP c (c₁′ ↦ c₂′) (e-∀ e) e′ ih y Anv z p₁ (∀⊑ᴸ yt Bnv zB r₁) =
    linkToLink c (c₁′ ↦ c₂′) (λ ()) (λ s e v → v 《 fun 》)
      (ih c (c₁′ ↦ c₂′) e e′ ≤-refl) y Anv z p₁ yt Bnv zB r₁
  allLinkP c (∀ᶜ c₁′) (e-∀ e) e′ ih y Anv z p₁ (∀⊑ Bnv zB r₁) =
    linkToOnly∀ c c₁′ (ih c (∀ᶜ c₁′) e e′ ≤-refl) y Anv z p₁ Bnv zB r₁
  allLinkP c (∀ᶜ c₁′) (e-∀ e) e′ ih y Anv z p₁ (∀⊑ᴸ yt Bnv zB r₁) =
    linkToLink c (∀ᶜ c₁′) (λ ()) (λ s e v → v 《 all 》)
      (ih c (∀ᶜ c₁′) e e′ ≤-refl) y Anv z p₁ yt Bnv zB r₁
  allLinkP c (∀ᶜ c₁′) e e′ ih y Anv z p₁ (∀⊑∀ r₁) d n =
    ⊥-elim (crossLP c c₁′ z p₁ r₁)
  allLinkP c c′@(∀ᶜ c₁′) e e′ ih y Anv z p₁ r@bot-elim d n =
    caseAllVar c c′ d n (∀⊑ᴸ y Anv z p₁) r
  allLinkP c (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) e e′ ih y Anv z
      p₁ r d n =
    allBang c g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄ e e′ ih d n
      (∀⊑ᴸ y Anv z p₁) r
  allLinkP c (？_ ⦃ Gᵍ = g′ ⦄ ⦃ ★∼G = s′ ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih y Anv
      z p₁ r d n =
    allProj c g′ ⦃ ★∼H = s′ ⦄ c₁′ ⦃ Dns = b′ ⦄ e e′ ih d n
      (∀⊑ᴸ y Anv z p₁) r
  allLinkP c c′@((gen c₁′) C≢★) (e-∀ e) e′@(e-gen e₀′ ni′) ih y Anv z p₁
      (∀⊑ Bnv zB r₁) =
    linkToOnly c c′ (λ ()) (genValueL c₁′ C≢★ e₀′ ni′)
      (ih c c′ e e′ ≤-refl) y Anv z p₁ Bnv zB r₁
  allLinkP c c′@((gen c₁′) C≢★) (e-∀ e) e′@(e-gen e₀′ ni′) ih y Anv z p₁
      (∀⊑ᴸ yt Bnv zB r₁) =
    linkToLink c c′ (λ ()) (genValueL c₁′ C≢★ e₀′ ni′)
      (ih c c′ e e′ ≤-refl) y Anv z p₁ yt Bnv zB r₁
  allLinkP c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) e e′ ih y Anv z p₁ (∀⊑∀ r₁)
      d n = ⊥-elim (genLinkPair c c₁′ zD p₁ r₁)
  allLinkP c ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) e e′ ih y Anv z p₁ bot-elim
      d n = ⊥-elim (noZero★ zD)
  allLinkP c (inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★) e e′ ih y Anv z p₁ r =
    rightInstRow (∀ᶜ c) c₁′ B≢★ e e′ ih (∀⊑ᴸ y Anv z p₁) r
  allLinkP c c′@bot-elim e e′ ih y Anv z p₁ r d n =
    caseBotR (∀ᶜ c) c′ d n (∀⊑ᴸ y Anv z p₁) r
  allLinkP c bot-intro e e′ ih y Anv z p₁ r d n =
    caseAllBotIntro c d n (∀⊑ᴸ y Anv z p₁) r

  -- a left `∀ᶜ` into a target `∀⊑ᴸ`
  allLinkR : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C′ D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ D′)
    → Eager (∀ᶜ c) → Eager c′ → Below (castSize (∀ᶜ c) + castSize c′)
    → ∀ {Φs Φt : Corr Δ Δ′} {Y′} (p : Φs ⊢ `∀ A ⊑ C′) (yt : Φt ∋ Y′ rv)
      (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : link Y′ Φt ⊢ B ⊑ D′)
    → CaseAt (∀ᶜ c) c′ p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c c′ e e′ ih (∀⊑ᴸ y Anv z p₁) yt Bnv zB r₁ =
    allLinkP c c′ e e′ ih y Anv z p₁ (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c (id ★) e e′ ih p yt Bnv zB r₁ d n =
    dropIdR (∀ᶜ c) (lemL (∀ᶜ c) e) d n p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c (id (‵ ι)) e e′ ih p yt Bnv zB r₁ d n =
    ⊥-elim (onlyNotInι r₁ zB)
  allLinkR c (id (＇ Y)) e e′ ih p yt Bnv zB r₁ d n =
    ⊥-elim (nvVar Bnv r₁)
  allLinkR c (c₁′ ↦ c₂′) (e-∀ e) e′ ih (∀⊑ Anv z p₁) yt Bnv zB r₁ =
    onlyToLink c (c₁′ ↦ c₂′) (λ ()) (λ s e v → v 《 fun 》)
      (ih c (c₁′ ↦ c₂′) e e′ ≤-refl) Anv z p₁ yt Bnv zB r₁
  allLinkR c (∀ᶜ c₁′) (e-∀ e) e′ ih (∀⊑ Anv z p₁) yt Bnv zB r₁ =
    onlyToLink c (∀ᶜ c₁′) (λ ()) (λ s e v → v 《 all 》)
      (ih c (∀ᶜ c₁′) e e′ ≤-refl) Anv z p₁ yt Bnv zB r₁
  allLinkR c c′@(∀ᶜ c₁′) e e′ ih (∀⊑∀ p₁) yt Bnv zB r₁
      with pairLink c c′ e′ tt (λ ()) p₁ zB r₁
  allLinkR c c′@(∀ᶜ c₁′) e e′ ih (∀⊑∀ p₁) yt Bnv zB r₁ | refl =
    λ d n → caseBotR (∀ᶜ c) c′ d n (∀⊑∀ p₁) (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c c′@(∀ᶜ c₁′) e e′ ih p@bot-elim yt Bnv zB r₁ d n =
    caseBotL (∀ᶜ c) c′ d n p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) e e′ ih p yt
      Bnv zB r₁ d n = ⊥-elim (∀⊑ᴸ★⊥ zB r₁)
  allLinkR c (？_ ⦃ Gᵍ = g′ ⦄ ⦃ ★∼G = s′ ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih p yt
      Bnv zB r₁ d n =
    allProj c g′ ⦃ ★∼H = s′ ⦄ c₁′ ⦃ Dns = b′ ⦄ e e′ ih d n p
      (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c c′@((gen c₁′) C≢★) (e-∀ e) e′@(e-gen e₀′ ni′) ih
      (∀⊑ Anv z p₁) yt Bnv zB r₁ =
    onlyToLink c c′ C≢★ (genValueL c₁′ C≢★ e₀′ ni′)
      (ih c c′ e e′ ≤-refl) Anv z p₁ yt Bnv zB r₁
  allLinkR c c′@((gen c₁′) C≢★) e e′ ih (∀⊑∀ p₁) yt Bnv zB r₁
      with pairLink c c′ e′ tt (λ ()) p₁ zB r₁
  allLinkR c c′@((gen c₁′) C≢★) e e′ ih (∀⊑∀ p₁) yt Bnv zB r₁ | refl =
    λ d n → caseBotR (∀ᶜ c) c′ d n (∀⊑∀ p₁) (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c c′@((gen c₁′) C≢★) e e′ ih p@bot-elim yt Bnv zB r₁ d n =
    caseBotL (∀ᶜ c) c′ d n p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c ((gen c₁′) C≢★) e e′ ih (∀⊑★ q) yt Bnv zB r₁ d n =
    ⊥-elim (C≢★ refl)
  allLinkR c ((gen c₁′) C≢★) e e′ ih bot⊑★ yt Bnv zB r₁ d n =
    ⊥-elim (C≢★ refl)
  allLinkR c (inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★) e e′ ih p yt Bnv zB r₁ =
    rightInstRow (∀ᶜ c) c₁′ B≢★ e e′ ih p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c c′@bot-elim e e′ ih p yt Bnv zB r₁ d n =
    caseBotR (∀ᶜ c) c′ d n p (∀⊑ᴸ yt Bnv zB r₁)
  allLinkR c bot-intro e e′ ih p yt Bnv zB r₁ d n =
    caseAllBotIntro c d n p (∀⊑ᴸ yt Bnv zB r₁)

  -- a left `!` (as `step!`; its target is `★`, so only the source links)
  bangRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A G : Ty Δ}
      {C′ D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : ν ⊢ G ∼★ ⦄
      (c : ν ⊢ A ∼ G) ⦃ Ans : NonStar A ⦄ (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (c !) c′
  bangRow c (id ★) e e′ ih = dropIdR (c !) (lemL (c !) e)
  bangRow c (id (‵ ι)) e e′ ih d n p ()
  bangRow c (id (＇ Y)) e e′ ih d n p ()
  bangRow c (c₁′ ↦ d₁′) e e′ ih d n p ()
  bangRow c (∀ᶜ c₁′) e e′ ih d n p ()
  bangRow ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄
      (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) (e-! e) (e-! e′) ih =
    case!! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ g′ ⦃ H∼★ = s′ ⦄
      c₁′ ⦃ Cns = a′ ⦄
      (ih c c₁′ e e′ (lt-bodies (castSize c) (castSize c₁′)))
      (lemL c e)
  bangRow c (？_ c₁′ ⦃ Bns = () ⦄) e e′ ih d n p ★⊑★
  bangRow c ((inst c₁′) B≢★) e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  bangRow c ((gen c₁′) A≢★) e e′ ih d n p ()
  bangRow c bot-elim e e′ ih d n p ()
  bangRow c bot-intro e e′ ih d n p ()

  -- a left `？` (as `step？`; its source is `★`, so only the target
  -- links)
  projRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {G B : Ty Δ}
      {C′ D′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄
      (c : ν ⊢ G ∼ B) ⦃ Bns : NonStar B ⦄ (c′ : ν′ ⊢ C′ ∼ D′)
    → Step (？ c) c′
  projRow c (id ★) e e′ ih = dropIdR (？ c) (lemL (？ c) e)
  projRow c (id (‵ ι)) e e′ ih d n ()
  projRow c (id (＇ Y)) e e′ ih d n ()
  projRow c (c₁′ ↦ d₁′) e e′ ih d n ()
  projRow c (∀ᶜ c₁′) e e′ ih d n ()
  projRow c (_! c₁′ ⦃ Ans = () ⦄) e e′ ih d n ★⊑★
  projRow ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄
      (？_ ⦃ Gᵍ = g′ ⦄ ⦃ ★∼G = s′ ⦄ c₁′ ⦃ Bns = b′ ⦄) (e-？ e) (e-？ e′)
      ih =
    case？？ ⦃ Gᵍ = g ⦄ ⦃ ★∼G = s ⦄ c ⦃ Bns = b ⦄ g′ ⦃ ★∼H = s′ ⦄ c₁′
      ⦃ Dns = b′ ⦄
      (ih c c₁′ e e′ (lt-bodies (castSize c) (castSize c₁′)))
      (lemL c e)
  projRow c ((inst c₁′) B≢★) e e′ ih d n ()
  projRow c ((gen c₁′) A≢★) e e′ ih d n ★⊑★ = ⊥-elim (A≢★ refl)
  projRow c bot-elim e e′ ih d n ()
  projRow c bot-intro e e′ ih d n ()

  -- a left `inst` against a right injection (as `stepInst!`)
  instBang : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
      {B : Ty Δ} {C′ G′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (Hᵍ : Ground G′)
      ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
    → Step ((inst c) B≢★) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  instBang c B≢★ (＇ Y) (id (＇ _)) e e′ ih d n (∀⊑ a z q) r =
    ⊥-elim (onlyNotIn only-here q z)
  instBang c B≢★ (＇ Y) (id (＇ _)) e e′ ih d n (∀⊑ᴸ y a z q) r =
    ⊥-elim (nvVar a q)
  instBang c B≢★ (＇ Y) c′@((inst c₁′) n′) ⦃ Cns = a′ ⦄ =
    ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
  instBang c B≢★ (＇ Y) (？ c₁′) ⦃ Cns = () ⦄
  instBang c B≢★ (‵ ι) ⦃ H∼★ = ι∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih =
    instι! c B≢★ c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
  instBang c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p (⇒⊑★ q₁ q₂) w h pC pA =
    bang⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e) d n p q₁ q₂ w h pC
  instBang c B≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO⇒ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)) w h pC
  instBang c B≢★ ★⇒★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) =
    ⊥-elim (∀⊑ᴸ★⊥ z q)
  instBang c B≢★ ★⇒★ c′ e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  instBang c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ι⊑★ =
    ⊥-elim (sb≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  instBang c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (X⊑★ o) =
    ⊥-elim (sv≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  instBang c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (∀⊑★ q) =
    ⊥-elim (sa≢sf
      (trans (sym (deadShape q)) (sfOf (instShape c B≢★ ★⇒★ c′ a′ p))))
  instBang c B≢★ ★⇒★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p bot⊑★ =
    ⊥-elim (sa≢sf (sfOf (instShape c B≢★ ★⇒★ c′ a′ p)))
  instBang c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p bot⊑★ w h pC pA =
    bang∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p bot-elim bot⊑★ (λ {k} {w₁} → injBot d k w₁) w h pC
  instBang c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (saOf (instShape c B≢★ ∀★ c′ a′ p)) w h pC
  instBang c B≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e@(e-inst e₀)
      (e-! e′) ih d n p r@(∀⊑★ q) w h pC pA =
    bangO∀ ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((inst c) B≢★) c′ e e′ (lt! ((inst c) B≢★) c′))
      (lemL ((inst c) B≢★) e)
      d n p r (saOf (instShape c B≢★ ∀★ c′ a′ p)) w h pC
  instBang c B≢★ ∀★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) =
    ⊥-elim (∀⊑ᴸ★⊥ z q)
  instBang c B≢★ ∀★ c′ e e′ ih d n p ★⊑★ = ⊥-elim (B≢★ refl)
  instBang c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p ι⊑★ =
    ⊥-elim (sb≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))
  instBang c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (X⊑★ o) =
    ⊥-elim (sv≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))
  instBang c B≢★ ∀★ c′ ⦃ Cns = a′ ⦄ e e′ ih d n p (⇒⊑★ q₁ q₂) =
    ⊥-elim (sf≢sa (saOf (instShape c B≢★ ∀★ c′ a′ p)))

  -- a left `inst` against a right cast other than an injection, `id ★`
  -- and `inst` (as `rowInst`; from `∀⊑ᴸ`, `instLink`)
  instRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
      {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
    → NotBI c′ → Step ((inst c) B≢★) c′
  instRow c B≢★ c′ nb (e-inst e₀) e′ ih d n (∀⊑ᴸ y a z q) r =
    instLink op c B≢★ c′ (ih c c′ e₀ e′ ≤-refl) y a z q r d n
  instRow c B≢★ c′ nb (e-inst e₀) e′ ih d n (∀⊑ a z q) r =
    caseInstOnly c B≢★ c′ (ih c c′ e₀ e′ ≤-refl) d n a z q r
  instRow ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih d n bot-elim r
  instRow ⦃ Anv = () ⦄ c B≢★ c′ nb e e′ ih d n bot⊑★ r
  instRow ⦃ z∈A = zA ⦄ c B≢★ c′ nb e e′ ih d n (∀⊑★ q) r w h pC pA vl vr
      hyp = ⊥-elim (deadZ q zA)
  instRow ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@(∀ᶜ c₁′) nb e e′ ih d n
      (∀⊑∀ p₁) r w h pC pA vl vr hyp =
    ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
  instRow ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ c B≢★ c′@((gen c₁′) n′) nb e e′ ih d
      n (∀⊑∀ p₁) r w h pC pA vl vr hyp =
    ⊥-elim (instPair Anv zA c c′ e′ tt (λ ()) p₁ r)
  instRow c B≢★ bot-elim nb e e′ ih d n p@(∀⊑∀ p₁) r =
    caseBotR ((inst c) B≢★) bot-elim d n p r
  instRow ⦃ z∈A = zA ⦄ c B≢★ bot-intro nb e e′ ih d n (∀⊑∀ p₁) r w h pC
      pA vl vr hyp = ⊥-elim (pairNotOnly (only★ p₁ zA))
  instRow c B≢★ (c₁′ !) () e e′ ih d n (∀⊑∀ p₁) r
  instRow c B≢★ ((inst c₁′) n′) () e e′ ih d n (∀⊑∀ p₁) r

  -- a left `inst`, by the right cast's head
  instAny : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
      {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
    → Eager ((inst c) B≢★) → Eager c′
    → Below (castSize ((inst c) B≢★) + castSize c′)
    → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ `∀ A ⊑ C′) (r : Φt ⊢ B ⊑ D′)
    → IsLink p ⊎ IsLink r → CaseAt ((inst c) B≢★) c′ p r
  instAny c B≢★ (id ★) e e′ ih p r lk d n =
    dropIdR ((inst c) B≢★) (lemL ((inst c) B≢★) e) d n p r
  instAny c B≢★ (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) e e′ ih p r
      lk d n =
    instBang c B≢★ g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
  instAny c B≢★ (inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B′≢★) e e′ ih p r lk =
    rightInstRow ((inst c) B≢★) c₁′ B′≢★ e e′ ih p r
  instAny c B≢★ c′@(id (‵ ι)) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@(id (＇ Y)) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@(c₁′ ↦ d₁′) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@(∀ᶜ c₁′) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@(？ c₁′) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@((gen c₁′) n′) e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@bot-elim e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r
  instAny c B≢★ c′@bot-intro e e′ ih p r lk d n =
    instRow c B≢★ c′ tt e e′ ih d n p r

  -- a left `gen` against a right injection (as `stepGen!`; its target is
  -- not `★`, so a link into `★` is empty)
  genBang : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ G′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (Hᵍ : Ground G′) ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′)
      ⦃ Cns : NonStar C′ ⦄
    → Step ((gen c) A≢★) (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
  genBang {B = B} c A≢★ (＇ Y) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r =
    ⊥-elim (noVarShape B (genShape c A≢★ (＇ Y) c′ a′ p))
  genBang {B = B} c A≢★ (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
      with shape-sb (`∀ B) (sbOf (genShape c A≢★ (‵ ι) c′ a′ p))
  genBang {B = B} c A≢★ (‵ ι) c′ ⦃ Cns = a′ ⦄ e e′ ih d n p r | ()
  genBang c A≢★ ★⇒★ ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO⇒ ((gen c) A≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((gen c) A≢★) c′ e e′ (lt! ((gen c) A≢★) c′))
      (lemL ((gen c) A≢★) e) d n p r
      (sfOf (genShape c A≢★ ★⇒★ c′ a′ p)) w h pC
  genBang c A≢★ ∀★ ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ e (e-! e′) ih d n p
      r@(∀⊑ x z q) w h pC pA =
    bangO∀ ((gen c) A≢★) c′ ⦃ Cns = a′ ⦄
      (ih ((gen c) A≢★) c′ e e′ (lt! ((gen c) A≢★) c′))
      (lemL ((gen c) A≢★) e) d n p r
      (saOf (genShape c A≢★ ∀★ c′ a′ p)) w h pC
  genBang c A≢★ ★⇒★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) = ⊥-elim (∀⊑ᴸ★⊥ z q)
  genBang c A≢★ ∀★ c′ e e′ ih d n p (∀⊑ᴸ y a z q) = ⊥-elim (∀⊑ᴸ★⊥ z q)
  genBang ⦃ z∈B = zB ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p (∀⊑★ q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  genBang ⦃ Bnv = () ⦄ c A≢★ ★⇒★ c′ e e′ ih d n p bot⊑★
  genBang ⦃ z∈B = zB ⦄ c A≢★ ∀★ c′ e e′ ih d n p (∀⊑★ q) w h pC pA
      vl vr hyp = ⊥-elim (deadZ q zB)
  genBang ⦃ Bnv = () ⦄ c A≢★ ∀★ c′ e e′ ih d n p bot⊑★

  -- a left `gen`, by the right cast's head (as `stepGen`; into
  -- `∀⊑ᴸ`, `genLinkVal` against a right value cast)
  genRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
      {B : Ty (suc Δ)} {C′ D′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄
      ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
      (c′ : ν′ ⊢ C′ ∼ D′)
    → Eager ((gen c) A≢★) → Eager c′
    → Below (castSize ((gen c) A≢★) + castSize c′)
    → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (r : Φt ⊢ `∀ B ⊑ D′)
    → IsLink p ⊎ IsLink r → CaseAt ((gen c) A≢★) c′ p r
  genRow c A≢★ (id ★) e e′ ih p r lk d n =
    dropIdR ((gen c) A≢★) (lemL ((gen c) A≢★) e) d n p r
  genRow c A≢★ (_! ⦃ Gᵍ = g′ ⦄ ⦃ G∼★ = s′ ⦄ c₁′ ⦃ Ans = a′ ⦄) e e′ ih p r
      lk d n =
    genBang c A≢★ g′ ⦃ H∼★ = s′ ⦄ c₁′ ⦃ Cns = a′ ⦄ e e′ ih d n p r
  genRow c A≢★ (inst_ ⦃ Anv′ ⦄ ⦃ z′ ⦄ c₁′ B≢★) e e′ ih p r lk =
    rightInstRow ((gen c) A≢★) c₁′ B≢★ e e′ ih p r
  genRow ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★
      (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c₁′ ⦃ Bns = b′ ⦄) e (e-？ e′) ih p r lk
      d n w h pC pA =
    proj？F ((gen c) A≢★) c₁′ ⦃ Dns = b′ ⦄
      (ih ((gen c) A≢★) c₁′ e e′ (lt？ ((gen c) A≢★) c₁′))
      (lemL ((gen c) A≢★) e) d n
      (proj₂ (lift⇒ p (trans (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★)
        (sfOf (projShape ★⇒★ c₁′ b′ r)))))
      r w h pA
  genRow ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★
      (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c₁′ ⦃ Bns = b′ ⦄) e (e-？ e′) ih p r lk
      d n w h pC pA =
    proj？A ((gen c) A≢★) c₁′ ⦃ Dns = b′ ⦄
      (ih ((gen c) A≢★) c₁′ e e′ (lt？ ((gen c) A≢★) c₁′))
      (lemL ((gen c) A≢★) e) d n
      (proj₂ (lift∀ p (trans (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★)
        (saOf (projShape ∀★ c₁′ b′ r)))))
      r w h pA
  genRow {B = B} c A≢★ (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih p r lk
      d n with shape-sb (`∀ B) (sbOf (projShape (‵ ι) c₁′ b′ r))
  genRow {B = B} c A≢★ (？_ ⦃ Gᵍ = ‵ ι ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih p r lk
      d n | ()
  genRow {B = B} c A≢★ (？_ ⦃ Gᵍ = ＇ Y ⦄ c₁′ ⦃ Bns = b′ ⦄) e e′ ih p r lk
      d n = ⊥-elim (noVarShape B (projShape (＇ Y) c₁′ b′ r))
  genRow c A≢★ c′@bot-elim e e′ ih p r lk d n =
    caseBotR ((gen c) A≢★) c′ d n p r
  -- into `∀⊑ᴸ`
  genRow c A≢★ (id (‵ ι)) e e′ ih p (∀⊑ᴸ yt b z r₁) lk d n =
    ⊥-elim (onlyNotInι r₁ z)
  genRow c A≢★ (id (＇ Y)) e e′ ih p (∀⊑ᴸ yt b z r₁) lk d n =
    ⊥-elim (nvVar b r₁)
  genRow c A≢★ c′@(c₁′ ↦ d₁′) (e-gen e₀ ni) e′ ih p (∀⊑ᴸ yt b z r₁) lk =
    genLinkVal op c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 fun 》) p yt b z r₁
  genRow c A≢★ c′@(∀ᶜ c₁′) (e-gen e₀ ni) e′ ih p (∀⊑ᴸ yt b z r₁) lk =
    genLinkVal op c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 all 》) p yt b z r₁
  genRow c A≢★ c′@((gen c₁′) C≢★) (e-gen e₀ ni) e′@(e-gen e₀′ ni′) ih p
      (∀⊑ᴸ yt b z r₁) lk =
    genLinkVal op c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (genValueL c₁′ C≢★ e₀′ ni′) p yt b z r₁
  genRow c A≢★ bot-intro e e′ ih p (∀⊑ᴸ yt b z r₁) lk d n =
    ⊥-elim (belowBot r₁ z)
  -- the source links, the target does not (as `stepGen`)
  genRow c A≢★ (id (‵ ι)) e e′ ih p (∀⊑ b z q) lk d n =
    ⊥-elim (onlyNotInι q z)
  genRow c A≢★ (id (＇ Y)) e e′ ih p (∀⊑ b z q) lk d n =
    ⊥-elim (nv⊑var q b)
  genRow c A≢★ c′@(c₁′ ↦ d₁′) (e-gen e₀ ni) e′ ih p (∀⊑ b z r₁) lk d n =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 fun 》) d n p b z r₁
  genRow c A≢★ c′@(∀ᶜ c₁′) (e-gen e₀ ni) e′ ih p (∀⊑ b z r₁) lk d n =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (λ s e v → v 《 all 》) d n p b z r₁
  genRow c A≢★ c′@((gen c₁′) C≢★) (e-gen e₀ ni) e′@(e-gen e₀′ ni′) ih p
      (∀⊑ b z r₁) lk d n =
    caseGenVal c A≢★ e₀ ni c′ (λ ()) (ih c c′ e₀ e′ ≤-refl)
      (genValueL c₁′ C≢★ e₀′ ni′) d n p b z r₁
  genRow ⦃ z∈B = zB ⦄ c A≢★ (∀ᶜ c₁′) e e′ ih p (∀⊑∀ r₁) lk d n =
    ⊥-elim (genAllPairR c c₁′ zB p r₁)
  genRow c A≢★ ((gen_ ⦃ Dnv ⦄ ⦃ zD ⦄ c₁′) C≢★) (e-gen e₀ ni)
      (e-gen e₀′ ni′) ih p (∀⊑∀ r₁) lk d n =
    caseGenGen ⦃ Dnv = Dnv ⦄ ⦃ zD = zD ⦄ c A≢★ e₀ ni c₁′ C≢★ e₀′ ni′
      (ih c c₁′ e₀ e₀′ (lt-bodies (castSize c) (castSize c₁′)))
      p r₁ d n
  genRow ⦃ Bnv = () ⦄ c A≢★ (∀ᶜ c₁′) e e′ ih p bot-elim lk
  genRow ⦃ Bnv = () ⦄ c A≢★ ((gen c₁′) C≢★) e e′ ih p bot-elim lk
  genRow ⦃ Bnv = () ⦄ c A≢★ bot-intro e e′ ih p (∀⊑∀ (X⊑Y ↔-here)) lk
  genRow c A≢★ bot-intro e e′ ih p (∀⊑∀ (∀⊑ nv z q)) lk d n =
    ⊥-elim (onlyNotIn only-here q z)
  genRow c A≢★ bot-intro e e′ ih p (∀⊑∀ (∀⊑ᴸ y nv z q)) lk d n =
    ⊥-elim (nvVar nv q)
  genRow ⦃ z∈B = zB ⦄ c A≢★ bot-intro e e′ ih p (∀⊑ nv z q) lk d n =
    ⊥-elim (belowBot q zB)

  -- the link rows, by the left cast's head
  linkRows : LinkRow
  linkRows (id a) c′ e e′ ih p r lk d n = rowId a c′ d n p r
  linkRows (c ↦ d) c′ e e′ ih p r (inj₁ ())
  linkRows (c ↦ d) c′ e e′ ih p r (inj₂ ())
  linkRows (∀ᶜ c) c′ e e′ ih p r (inj₁ (isLink {y = y} {a = a} {z = z}
      {p = p₁})) =
    allLinkP c c′ e e′ ih y a z p₁ r
  linkRows (∀ᶜ c) c′ e e′ ih p r (inj₂ (isLink {y = y} {a = a} {z = z}
      {p = r₁})) =
    allLinkR c c′ e e′ ih p y a z r₁
  linkRows (c !) c′ e e′ ih p r lk d n = bangRow c c′ e e′ ih d n p r
  linkRows (？ c) c′ e e′ ih p r lk d n = projRow c c′ e e′ ih d n p r
  linkRows ((inst c) B≢★) c′ e e′ ih p r lk = instAny c B≢★ c′ e e′ ih p r lk
  linkRows ((gen c) A≢★) c′ e e′ ih p r lk = genRow c A≢★ c′ e e′ ih p r lk
  linkRows bot-elim c′ e e′ ih p r lk d n = caseBotL bot-elim c′ d n p r
  linkRows bot-intro c′ e e′ ih p r lk d n = caseBotIntroL c′ d n p r
