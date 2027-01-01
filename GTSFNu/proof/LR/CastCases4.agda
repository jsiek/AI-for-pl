module proof.LR.CastCases4 where

-- File Charter:
--   * Two rows of the cast lemma (`proof.LR.CastLemma`, `CastCase`;
--     notes/logrel-dgg.md, "The cast lemma: the case table"):
--       - `case!!`: a left `c !` against a right `c′ !`.  The grounds
--         are related by precision (`groundAgree`).  At a
--         ground variable it is the base case `VarI.toP`.  At a closed
--         ground: if both casts are the identity at the ground, both
--         sides are injections already (`injPairι`, `injPair⇒`,
--         `injPair∀`); if neither is, both take their `ground` step and
--         the hypothesis at c against c′ is followed by the two
--         injections.  A cast that is the identity at its ground only
--         after the interpretation is refuted by `starFree` on the left
--         and `starFreeR` on the right.  If only the left is the
--         identity, the right is too (`aboveι`, `above⇒`, `above∀`).
--         If only the right is, at ground ι the left is refuted
--         (`belowι`); at `★ ⇒ ★` and `∀★` it is the left cast alone
--         (`row⇒`, `row∀`, from `CastCaseL c`): the hypothesis at c
--         against `idᵍ G` relates the left to the right's identity
--         proxy, whose uses take counted right steps that the real run
--         does not take (`proof.LR.DropId`).

open import Data.Empty using (⊥-elim; ⊥)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Level using (Lift; lift) renaming (suc to lsuc; zero to lzero)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using ($; Term; Value; _⟨_⟩; _《_》; inj)
open import Reduction using (_—→_; ground)
open import proof.TypeSafety.Progress using (other; same; to-ground)
open import Primitives using (Const)
open import proof.LR.Precision
open import proof.LR.CastLemma using (castˢ; toW; run; CastCase; CastCaseL;
  CastHyp; VarI; eL; eR; sL; sR; srcI; starFree; starFreeR; varW; σL; σR)
open import proof.LR.RuntimeImprecision
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-stepL; ℰ-stepR; ℰ-value)
open import proof.LR.ConvLemma using (preB)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.CastCases3 using (collapse!ι; collapse!⇒; collapse!∀;
  fun★-at)
open import proof.LR.GroundAgree using (ShapeRel; groundAgree; ra; rb; rf; rv;
  shapeOf)
open import proof.LR.World
open import proof.LR.Clauses
open import proof.LR.Iff using (from; to)

private
  variable
    Δ Δ′ : TyCtx

-- a closed ground is below itself only, besides `★`
aboveι : ∀ {Φ : Corr Δ Δ′} {ι C′} → Φ ⊢ ‵ ι ⊑ C′ → C′ ≢ ★ → C′ ≡ ‵ ι
aboveι ι⊑ι ne = refl
aboveι ι⊑★ ne = ⊥-elim (ne refl)

above⇒ : ∀ {Φ : Corr Δ Δ′} {C′} → Φ ⊢ ★ ⇒ ★ ⊑ C′ → C′ ≢ ★
  → C′ ≡ ★ ⇒ ★
above⇒ (⇒⊑⇒ ★⊑★ ★⊑★) ne = refl
above⇒ (⇒⊑★ p q) ne = ⊥-elim (ne refl)

above∀ : ∀ {Φ : Corr Δ Δ′} {C′} → Φ ⊢ `∀ ★ ⊑ C′ → C′ ≢ ★ → C′ ≡ `∀ ★
above∀ (∀⊑∀ ★⊑★) ne = refl
above∀ (∀⊑ a () p) ne
above∀ (∀⊑★ p) ne = ⊥-elim (ne refl)

-- no variable occurs below a base type
noOccι : ∀ {Φ : Corr Δ Δ′} {B ι} {X} → Φ ⊢ B ⊑ ‵ ι → X ∈ᵗ B → ⊥
noOccι ι⊑ι ()
noOccι (∀⊑ a z p) (∈-all i) = noOccι p i
noOccι (∀⊑ᴸ y a z p) (∈-all i) = noOccι p i

-- below a base type is that type only
belowι : ∀ {Φ : Corr Δ Δ′} {B ι} → Φ ⊢ B ⊑ ‵ ι → B ≡ ‵ ι
belowι ι⊑ι = refl
belowι (∀⊑ a z p) = ⊥-elim (noOccι p z)
belowι (∀⊑ᴸ y a z p) = ⊥-elim (noOccι p z)

------------------------------------------------------------------------
-- Both sides step
------------------------------------------------------------------------

ℰ-step2 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′ → (∀ {s} → s ≤ n → ℰ d s p w δ Ml′ Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-step2 ≺ n p w sl sr k =
  ℰ-stepL≤ ≺ n p w sl (λ s≤ → ℰ-stepR ≺ _ p w sr (k s≤))
ℰ-step2 ≻ zero p w sl sr k = ℰ-zero ≻ p w
ℰ-step2 ≻ (suc m) p w sl sr k =
  ℰ-stepR ≻ m p w sr (ℰ-stepL ≻ m p w sl (k (n≤1+n m)))

------------------------------------------------------------------------
-- Injections on both sides, and on the right alone
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- constants, injected on both sides
  injPairι : ∀ {ΘL ΘR ι} {μ′ : Env∼ ΘR} {W : Term ΘL} {Wr : Term ΘR}
    → Lift (lsuc lzero) (Σ[ κ ∈ Const ] (W ≡ $ κ × Wr ≡ $ κ))
    → Lift (lsuc lzero) (baseInj ι W
        (Wr ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ′} (‵ ι))
                ⦃ Ans = nonstar-ι ⦄ ⌉ ⟩))
  injPairι (lift (κ , refl , refl)) = lift (refl , refl)

  -- what `★` says of two functions, or two `∀`s, injected on both sides
  injPair⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Wr}
    → 𝒱 d k (⇒⊑⇒ (★⊑★ {Φ = Φ}) ★⊑★) w δ W Wr
    → ⊤ × funRel d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Wr
  injPair⇒ d k w f = tt , fun★-at d k w f

  -- the pair clause at `★ ⊑ ★` is the dead clause there: `★` depends on
  -- neither the correspondence nor the interpretation
  injPair∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Wr}
    → 𝒱 d k (∀⊑∀ (★⊑★ {Φ = pair Φ})) w δ W Wr
    → ⊤ × allDead d k (★⊑★ {Φ = dead []}) w closedI W Wr
  injPair∀ d k w {δ} f = tt ,
    from (dead⇔ d k (★⊑★ {Φ = dead []}) w {closedI})
      (to (pair⇔ d k (★⊑★ {Φ = pair Φ}) w {δ}) f)

------------------------------------------------------------------------
-- A left `c !` against a right `c′ !`
------------------------------------------------------------------------

-- the two grounds, related by their shapes
data GPair {Δ Δ′} (Φ : Corr Δ Δ′) : ∀ {G : Ty Δ} {G′ : Ty Δ′}
    → Ground G → Ground G′ → Set where
  pv : ∀ {X Y} → Φ ∋ X ↔ Y → GPair Φ (＇ X) (＇ Y)
  pι : ∀ {ι} → GPair Φ (‵ ι) (‵ ι)
  p⇒ : GPair Φ ★⇒★ ★⇒★
  p∀ : GPair Φ ∀★ ∀★

gpair : ∀ {Φ : Corr Δ Δ′} {G G′} (g : Ground G) (g′ : Ground G′)
  → ShapeRel Φ (shapeOf G) (shapeOf G′) → GPair Φ g g′
gpair (＇ X) (＇ Y) (rv x) = pv x
gpair (‵ ι) (‵ ι′) rb = pι
gpair ★⇒★ ★⇒★ rf = p⇒
gpair ∀★ ∀★ ra = p∀
gpair (＇ X) (‵ ι) ()
gpair (＇ X) ★⇒★ ()
gpair (＇ X) ∀★ ()
gpair (‵ ι) (＇ Y) ()
gpair (‵ ι) ★⇒★ ()
gpair (‵ ι) ∀★ ()
gpair ★⇒★ (＇ Y) ()
gpair ★⇒★ (‵ ι) ()
gpair ★⇒★ ∀★ ()
gpair ∀★ (＇ Y) ()
gpair ∀★ (‵ ι) ()
gpair ∀★ ★⇒★ ()

-- at a ground variable: the base case
varCase : ∀ d n {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φs Φt : Corr Δ Δ′}
    {X Y} (x : Φs ∋ X ↔ Y) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) {v v′} (eq : ν ‼ X ≡ v)
    (t : VarTo★ v) (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′) {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n (X⊑Y x) w (srcI h) Vl Vr
  → ℰ d n (★⊑★ {Φ = Φt}) w δ (castˢ (eL h) (toW (sL h) X eq t) Vl)
      (castˢ (eR h) (toW (sR h) Y eq′ t′) Vr)
varCase d n x w h eq t eq′ t′ vl vr a =
  run (VarI.toP (varW h) x eq t eq′ t′ n) vl vr a

caseV : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    {X Y} ⦃ G∼★ : ν ⊢ ＇ X ∼★ ⦄ (c : ν ⊢ A ∼ ＇ X) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ＇ Y ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ ＇ Y) ⦃ Cns : NonStar C′ ⦄
  → CastCase (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
caseV (？ c) ⦃ Ans = () ⦄
caseV c@((inst c₀) B≢★) ⦃ Ans = a ⦄ c′ =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all a)
caseV (id (＇ _)) (？ c′) ⦃ Cns = () ⦄
caseV (id (＇ _)) c′@((inst c₀′) B≢★) ⦃ Cns = a′ ⦄ =
  ⊥-elim (nonstar-nonvar-to-var-impossible c′ nonvar-all a′)
caseV ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ⦃ H∼★ = X∼★ᵍ eq′ ⦄ (id (＇ _))
    d n (X⊑Y x) ★⊑★ w h pC pA vl vr (t , a) =
  varCase d n x w h eq to★-dynamic eq′ to★-dynamic vl vr a
caseV ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ⦃ H∼★ = X∼★ᶜ eq′ ⦄ (id (＇ _))
    d n (X⊑Y x) ★⊑★ w h pC pA vl vr (t , a) =
  varCase d n x w h eq to★-dynamic eq′ to★-cross vl vr a
caseV ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ⦃ H∼★ = X∼★ᵍ eq′ ⦄ (id (＇ _))
    d n (X⊑Y x) ★⊑★ w h pC pA vl vr (t , a) =
  varCase d n x w h eq to★-cross eq′ to★-dynamic vl vr a
caseV ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ⦃ H∼★ = X∼★ᶜ eq′ ⦄ (id (＇ _))
    d n (X⊑Y x) ★⊑★ w h pC pA vl vr (t , a) =
  varCase d n x w h eq to★-cross eq′ to★-cross vl vr a

-- the closed grounds
caseι : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    {ι} ⦃ G∼★ : ν ⊢ ‵ ι ∼★ ⦄ (c : ν ⊢ A ∼ ‵ ι) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ‵ ι ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ ‵ ι) ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′
  → CastCase (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr hyp
    with to-ground (‵ ι) c | to-ground (‵ ι) c′
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ⦃ H∼★ = ι∼★ ⦄ .(id (‵ ι)) ih
    d n {Φs} {Φt} p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) (vr 《 inj 》)
    (injPairι {Φ = Φs}
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p ι⊑ι) a))
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ⦃ H∼★ = ι∼★ ⦄ c′
    ⦃ Cns = a′ ⦄ ih d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | same | other
        C≢ =
  ⊥-elim (C≢ (aboveι p (nonStar≢★ a′)))
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ .(id (‵ ι)) ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | same =
  ⊥-elim (A≢ (belowι p))
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty ‵ ι | substᵗ (σR h) C′ ≟Ty ‵ ι
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!ι (starFree h) c A≢ eq)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!ι (starFree h) c A≢ eq)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!ι (starFreeR h) c′ C≢ eq′)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n (★⊑★ {Φ = Φt}) w {δ}
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vl ne)
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s (ι⊑ι {Φ = Φt} {ι = ι}) (★⊑★ {Φ = Φt}) w {δ} {δ}
      (just (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι))
        ⦃ Ans = nonstar-ι ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι))
        ⦃ Ans = nonstar-ι ⦄ ⌉))
      (ih d s p ι⊑ι w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ {w′} e {k} k≤ {Ql} {Qr} ql qr r →
        ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) (qr 《 inj 》)
          (injPairι {Φ = Φt} r)))

-- the left not the identity at `★ ⇒ ★` or `∀★`, the right the
-- identity: from the left cast alone (`proof.LR.DropId`: the
-- hypothesis at c against `idᵍ G` does not give it)
row⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    ⦃ G∼★ : ν ⊢ ★ ⇒ ★ ∼★ ⦄ (c : ν ⊢ A ∼ ★ ⇒ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ★ ⇒ ★ ∼★ ⦄ ⦃ Hns : NonStar (★ ⇒ ★) ⦄
  → A ≢ ★ ⇒ ★ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = H∼★ ⦄ (idᵍ {μ = ν′} ★⇒★) ⦃ Ans = Hns ⦄)
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr hyp
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr hyp | yes eq =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr (t , a) | no ne =
  ℰ-stepL≤ d n (★⊑★ {Φ = Φt}) w {δ}
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vl ne)
    (λ {s} s≤ → ℰ-bind₂ d s (⇒⊑⇒ ★⊑★ ★⊑★) (★⊑★ {Φ = Φt}) w {δ} {δ}
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (L d s p (⇒⊑⇒ ★⊑★ ★⊑★) w h pC vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ {w′} e {k} k≤ {Ql} {Qr} ql qr r →
        ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) (qr 《 inj 》)
          (injPair⇒ {Φ = Φt} d k w′ {δ ↑ᴵ e} {Ql} {Qr} r)))

row∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    ⦃ G∼★ : ν ⊢ `∀ ★ ∼★ ⦄ (c : ν ⊢ A ∼ `∀ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ `∀ ★ ∼★ ⦄ ⦃ Hns : NonStar (`∀ ★) ⦄
  → A ≢ `∀ ★ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = H∼★ ⦄ (idᵍ {μ = ν′} ∀★) ⦃ Ans = Hns ⦄)
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr hyp
    with substᵗ (σL h) A ≟Ty `∀ ★
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr hyp | yes eq =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n {Φt = Φt} p ★⊑★ w {δ} h
    pC pA vl vr (t , a) | no ne =
  ℰ-stepL≤ d n (★⊑★ {Φ = Φt}) w {δ}
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vl ne)
    (λ {s} s≤ → ℰ-bind₂ d s (∀⊑∀ ★⊑★) (★⊑★ {Φ = Φt}) w {δ} {δ}
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (L d s p (∀⊑∀ ★⊑★) w h pC vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ {w′} e {k} k≤ {Ql} {Qr} ql qr r →
        ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) (qr 《 inj 》)
          (injPair∀ {Φ = Φt} d k w′ {δ ↑ᴵ e} {Ql} {Qr} r)))

case⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    ⦃ G∼★ : ν ⊢ ★ ⇒ ★ ∼★ ⦄ (c : ν ⊢ A ∼ ★ ⇒ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ★ ⇒ ★ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ ★ ⇒ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L d n {Φt = Φt} p ★⊑★ w {δ} h pC pA
    vl vr hyp
    with to-ground ★⇒★ c | to-ground ★⇒★ c′
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ⦃ H∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ih L
    d n {Φs} {Φt} p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) (vr 《 inj 》)
    (injPair⇒ {Φ = Φs} d n w {srcI h} {Vl} {Vr}
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (⇒⊑⇒ ★⊑★ ★⊑★)) a))
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | same | other C≢ =
  ⊥-elim (C≢ (above⇒ p (nonStar≢★ a′)))
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★)
    ⦃ Cns = a′ ⦄ ih L d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ |
        same =
  row⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ⇒∼★ ⦄ ⦃ Hns = a′ ⦄ A≢ L
    d n p ★⊑★ w h pC pA vl vr hyp
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★ | substᵗ (σR h) C′ ≟Ty ★ ⇒ ★
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!⇒ (starFreeR h) c′ C≢ eq′)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n (★⊑★ {Φ = Φt}) w {δ}
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vl ne)
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s (⇒⊑⇒ ★⊑★ ★⊑★) (★⊑★ {Φ = Φt}) w {δ} {δ}
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (ih d s p (⇒⊑⇒ ★⊑★ ★⊑★) w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ {w′} e {k} k≤ {Ql} {Qr} ql qr r →
        ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) (qr 《 inj 》)
          (injPair⇒ {Φ = Φt} d k w′ {δ ↑ᴵ e} {Ql} {Qr} r)))

case∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    ⦃ G∼★ : ν ⊢ `∀ ★ ∼★ ⦄ (c : ν ⊢ A ∼ `∀ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ `∀ ★ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L d n {Φt = Φt} p ★⊑★ w {δ} h pC pA
    vl vr hyp
    with to-ground ∀★ c | to-ground ∀★ c′
case∀ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ⦃ H∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ih L
    d n {Φs} {Φt} p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n (★⊑★ {Φ = Φt}) w {δ} (vl 《 inj 》) (vr 《 inj 》)
    (injPair∀ {Φ = Φs} d n w {srcI h} {Vl} {Vr}
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (∀⊑∀ ★⊑★)) a))
case∀ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | same | other C≢ =
  ⊥-elim (C≢ (above∀ p (nonStar≢★ a′)))
case∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★))
    ⦃ Cns = a′ ⦄ ih L d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ |
        same =
  row∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ∀∼★ ⦄ ⦃ Hns = a′ ⦄ A≢ L
    d n p ★⊑★ w h pC pA vl vr hyp
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty `∀ ★ | substᵗ (σR h) C′ ≟Ty `∀ ★
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!∀ (starFreeR h) c′ C≢ eq′)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n {Φt = Φt} p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n (★⊑★ {Φ = Φt}) w {δ}
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vl ne)
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s (∀⊑∀ ★⊑★) (★⊑★ {Φ = Φt}) w {δ} {δ}
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (ih d s p (∀⊑∀ ★⊑★) w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ {w′} e {k} k≤ {Ql} {Qr} ql qr r →
        ℰ-value d k (★⊑★ {Φ = Φt}) w′ {δ ↑ᴵ e} (ql 《 inj 》) (qr 《 inj 》)
          (injPair∀ {Φ = Φt} d k w′ {δ ↑ᴵ e} {Ql} {Qr} r)))

-- the row: by the grounds, which are related (`groundAgree`)
case!! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A G : Ty Δ}
    {C′ G′ : Ty Δ′} ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : ν ⊢ G ∼★ ⦄
    (c : ν ⊢ A ∼ G) ⦃ Ans : NonStar A ⦄ (Hᵍ : Ground G′)
    ⦃ H∼★ : ν′ ⊢ G′ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ G′) ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case!! ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ g′ ⦃ H∼★ = s′ ⦄ c′
    ⦃ Cns = a′ ⦄ ih L d n p r w h pC pA vl vr hyp
    with gpair g g′
           (groundAgree p (nonStar≢★ a′) c (ground≢★ g) c′ (ground≢★ g′))
case!! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ (＇ Y)
    ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L d n p r w h pC pA vl vr hyp
    | pv x =
  caseV ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄
    d n p r w h pC pA vl vr hyp
case!! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ (‵ ι)
    ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L d n p r w h pC pA vl vr hyp
    | pι =
  caseι ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih
    d n p r w h pC pA vl vr hyp
case!! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ★⇒★
    ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L d n p r w h pC pA vl vr hyp
    | p⇒ =
  case⇒ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n p r w h pC pA vl vr hyp
case!! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ∀★
    ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L d n p r w h pC pA vl vr hyp
    | p∀ =
  case∀ ⦃ G∼★ = s ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = s′ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n p r w h pC pA vl vr hyp
