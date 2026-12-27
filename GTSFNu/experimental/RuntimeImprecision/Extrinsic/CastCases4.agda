module experimental.RuntimeImprecision.Extrinsic.CastCases4 where

-- File Charter:
--   * `proof.LR.CastCases4` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Level using (lift)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_; map₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Value; _⟨_⟩; _《_》; inj)
open import Reduction using (_—→_; ground)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (other; same; to-ground)
open import proof.LR.CastLemma using (castˢ; toW)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCase; CastCaseL; CastHyp; VarI; eL; eR; sL; sR; srcI; starFree;
  starFreeR; varW; σL; σR)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (≤′-trans; ≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  ℰᵍ-map)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (
  allPair-down; funRel-down; 𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂; ℰ-stepL; ℰ-stepR; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (preB)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.CastCases3 using (collapse!ι; collapse!⇒; collapse!∀)
open import experimental.RuntimeImprecision.Extrinsic.CastCases3 using (
  fun★-at; ★-at; ★≤-at)
open import proof.LR.GroundAgree using (ShapeRel; groundAgree; ra; rb; rf; rv;
  shapeOf)
open import proof.LR.CastCases4 using (aboveι; above⇒; above∀; belowι)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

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

  injPairι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ μ′} {ι} {W Wr}
    → 𝒱 d k (ι⊑ι {Φ = Φ} {ι = ι}) w δ W Wr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ} (‵ ι))
               ⦃ Ans = nonstar-ι ⦄ ⌉ ⟩)
        (Wr ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ′} (‵ ι))
               ⦃ Ans = nonstar-ι ⦄ ⌉ ⟩)
  injPairι ≺ k w (lift (κ , refl , refl)) = lift (refl , refl)
  injPairι ≻ zero w a = tt
  injPairι ≻ (suc k) w (lift (κ , refl , refl)) =
    lift (refl , refl)

  injPair⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ μ′} {W Wr}
    → 𝒱 d k (⇒⊑⇒ (★⊑★ {Φ = Φ}) ★⊑★) w δ W Wr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ} ★⇒★)
               ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩)
        (Wr ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ′} ★⇒★)
               ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩)
  injPair⇒ ≺ zero w f = tt
  injPair⇒ ≺ (suc k) w f =
    tt , fun★-at ≺ k w (funRel-down ≺ (n≤1+n k) ★⊑★ ★⊑★ w f)
  injPair⇒ ≻ zero w f = tt
  injPair⇒ ≻ (suc k) w f =
    tt , fun★-at ≻ k w (funRel-down ≻ (n≤1+n k) ★⊑★ ★⊑★ w f)

  -- the pair clause at `★ ⊑ ★` is the dead clause at `★ ⊑ ★`, under
  -- any correspondence and interpretation
  pair→dead★ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Δ₂ Δ₂′}
      {Φ₂ : Corr Δ₂ Δ₂′} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {W Wr}
    → allPair d k (★⊑★ {Φ = pair Φ}) w δ W Wr
    → allDead d k (★⊑★ {Φ = dead Φ₂}) w δ₂ W Wr
  pair→dead★ d k w f e le c₀ =
    map₂ (ℰᵍ-map d _ _ (λ le′ w″ e′ V V′ → ★≤-at d (≤′-trans le′ le) w″))
      (f e le c₀)

  injPair∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ μ′} {W Wr}
    → 𝒱 d k (∀⊑∀ (★⊑★ {Φ = pair Φ})) w δ W Wr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ} ∀★)
               ⦃ Ans = nonstar-∀ ⦄ ⌉ ⟩)
        (Wr ⟨ ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ′} ∀★)
               ⦃ Ans = nonstar-∀ ⦄ ⌉ ⟩)
  injPair∀ ≺ zero w f = tt
  injPair∀ ≺ (suc k) w f =
    tt , pair→dead★ ≺ k w (allPair-down ≺ (n≤1+n k) ★⊑★ w f)
  injPair∀ ≻ zero w f = tt
  injPair∀ ≻ (suc k) w f =
    tt , pair→dead★ ≻ k w (allPair-down ≻ (n≤1+n k) ★⊑★ w f)

  -- the right alone injects at `★ ⇒ ★`
  injR⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′} {A B}
      {p : Φ ⊢ A ⊑ ★} {q : Φ ⊢ B ⊑ ★} {W Wr}
    → 𝒱 d k (⇒⊑⇒ p q) w δ W Wr
    → 𝒱 d k (⇒⊑★ p q) w δ W
        (Wr ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ′} ★⇒★)
               ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩)
  injR⇒ ≺ k w f = tt , f
  injR⇒ ≻ zero w f = tt
  injR⇒ ≻ (suc k) w {p = p} {q} f =
    tt , funRel-down ≻ (n≤1+n k) p q w f

------------------------------------------------------------------------
-- Precision at closed grounds
------------------------------------------------------------------------

private
  variable
    Δ Δ′ : TyCtx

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
  VarI.toP (varW h) x eq t eq′ t′ n vl vr a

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
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih d n p ★⊑★ w h pC pA
    vl vr hyp
    with to-ground (‵ ι) c | to-ground (‵ ι) c′
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ⦃ H∼★ = ι∼★ ⦄ .(id (‵ ι)) ih
    d n p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) (vr 《 inj 》)
    (★-at d n w (injPairι d n w
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p ι⊑ι) a)))
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ⦃ H∼★ = ι∼★ ⦄ c′
    ⦃ Cns = a′ ⦄ ih d n p ★⊑★ w h pC pA vl vr hyp | same | other C≢ =
  ⊥-elim (C≢ (aboveι p (nonStar≢★ a′)))
caseι {ι = ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ .(id (‵ ι)) ih
    d n p ★⊑★ w h pC pA vl vr hyp | other A≢ | same =
  ⊥-elim (A≢ (belowι p))
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty ‵ ι | substᵗ (σR h) C′ ≟Ty ‵ ι
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!ι (starFree h) c A≢ eq)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!ι (starFree h) c A≢ eq)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!ι (starFreeR h) c′ C≢ eq′)
caseι {A = A} {C′} {ι} ⦃ G∼★ = ι∼★ ⦄ c ⦃ H∼★ = ι∼★ ⦄ c′ ih
    d n p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n ★⊑★ w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vl ne)
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s ι⊑ι ★⊑★ w
      (just (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι))
        ⦃ Ans = nonstar-ι ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι))
        ⦃ Ans = nonstar-ι ⦄ ⌉))
      (ih d s p ι⊑ι w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ e k≤ ql qr r →
        ℰ-value d _ ★⊑★ _ (ql 《 inj 》) (qr 《 inj 》) (injPairι d _ _ r)))

-- the left not the identity at `★ ⇒ ★` or `∀★`, the right the
-- identity: from the left cast alone (`proof.LR.DropId`: the
-- hypothesis at c against `idᵍ G` does not give it)
row⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    ⦃ G∼★ : ν ⊢ ★ ⇒ ★ ∼★ ⦄ (c : ν ⊢ A ∼ ★ ⇒ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ★ ⇒ ★ ∼★ ⦄ ⦃ Hns : NonStar (★ ⇒ ★) ⦄
  → A ≢ ★ ⇒ ★ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = H∼★ ⦄ (idᵍ {μ = ν′} ★⇒★) ⦃ Ans = Hns ⦄)
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr hyp
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr hyp | yes eq =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
row⇒ {A = A} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr (t , a) | no ne =
  ℰ-stepL≤ d n ★⊑★ w
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vl ne)
    (λ {s} s≤ → ℰ-bind₂ d s (⇒⊑⇒ ★⊑★ ★⊑★) ★⊑★ w
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (L d s p (⇒⊑⇒ ★⊑★ ★⊑★) w h pC vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ e k≤ ql qr r →
        ℰ-value d _ ★⊑★ _ (ql 《 inj 》) (qr 《 inj 》)
          (injPair⇒ d _ _ r)))

row∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    ⦃ G∼★ : ν ⊢ `∀ ★ ∼★ ⦄ (c : ν ⊢ A ∼ `∀ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ `∀ ★ ∼★ ⦄ ⦃ Hns : NonStar (`∀ ★) ⦄
  → A ≢ `∀ ★ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = H∼★ ⦄ (idᵍ {μ = ν′} ∀★) ⦃ Ans = Hns ⦄)
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr hyp
    with substᵗ (σL h) A ≟Ty `∀ ★
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr hyp | yes eq =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
row∀ {A = A} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ A≢ L d n p ★⊑★ w {δ} h
    pC pA vl vr (t , a) | no ne =
  ℰ-stepL≤ d n ★⊑★ w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vl ne)
    (λ {s} s≤ → ℰ-bind₂ d s (∀⊑∀ ★⊑★) ★⊑★ w
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (L d s p (∀⊑∀ ★⊑★) w h pC vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ e k≤ ql qr r →
        ℰ-value d _ ★⊑★ _ (ql 《 inj 》) (qr 《 inj 》)
          (injPair∀ d _ _ r)))

case⇒ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    ⦃ G∼★ : ν ⊢ ★ ⇒ ★ ∼★ ⦄ (c : ν ⊢ A ∼ ★ ⇒ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ ★ ⇒ ★ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ ★ ⇒ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L d n p ★⊑★ w h pC pA
    vl vr hyp
    with to-ground ★⇒★ c | to-ground ★⇒★ c′
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ⦃ H∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ih L
    d n p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) (vr 《 inj 》)
    (★-at d n w (injPair⇒ d n w
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (⇒⊑⇒ ★⊑★ ★⊑★)) a)))
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ⦃ H∼★ = ⇒∼★ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n p ★⊑★ w h pC pA vl vr hyp | same | other C≢ =
  ⊥-elim (C≢ (above⇒ p (nonStar≢★ a′)))
case⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★)
    ⦃ Cns = a′ ⦄ ih L d n p ★⊑★ w h pC pA vl vr hyp | other A≢ | same =
  row⇒ ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ⇒∼★ ⦄ ⦃ Hns = a′ ⦄ A≢ L
    d n p ★⊑★ w h pC pA vl vr hyp
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★ | substᵗ (σR h) C′ ≟Ty ★ ⇒ ★
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!⇒ (starFree h) c A≢ eq)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!⇒ (starFreeR h) c′ C≢ eq′)
case⇒ {A = A} {C′} ⦃ G∼★ = ⇒∼★ ⦄ c ⦃ H∼★ = ⇒∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n ★⊑★ w
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vl ne)
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s (⇒⊑⇒ ★⊑★ ★⊑★) ★⊑★ w
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
        ⦃ Ans = nonstar-⇒ ⦄ ⌉))
      (ih d s p (⇒⊑⇒ ★⊑★ ★⊑★) w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ e k≤ ql qr r →
        ℰ-value d _ ★⊑★ _ (ql 《 inj 》) (qr 《 inj 》)
          (injPair⇒ d _ _ r)))

case∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {C′ : Ty Δ′}
    ⦃ G∼★ : ν ⊢ `∀ ★ ∼★ ⦄ (c : ν ⊢ A ∼ `∀ ★) ⦃ Ans : NonStar A ⦄
    ⦃ H∼★ : ν′ ⊢ `∀ ★ ∼★ ⦄ (c′ : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase c c′ → CastCaseL c
  → CastCase (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = G∼★ ⦄ c ⦃ Ans = Ans ⦄)
      (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = H∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
case∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L d n p ★⊑★ w h pC pA
    vl vr hyp
    with to-ground ∀★ c | to-ground ∀★ c′
case∀ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ⦃ H∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ih L
    d n p ★⊑★ w {δ} h pC pA {Vl} {Vr} vl vr (t , a) | same | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) (vr 《 inj 》)
    (★-at d n w (injPair∀ d n w
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (∀⊑∀ ★⊑★)) a)))
case∀ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ⦃ H∼★ = ∀∼★ ⦄ c′ ⦃ Cns = a′ ⦄ ih L
    d n p ★⊑★ w h pC pA vl vr hyp | same | other C≢ =
  ⊥-elim (C≢ (above∀ p (nonStar≢★ a′)))
case∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★))
    ⦃ Cns = a′ ⦄ ih L d n p ★⊑★ w h pC pA vl vr hyp | other A≢ | same =
  row∀ ⦃ G∼★ = ∀∼★ ⦄ c ⦃ Ans = a ⦄ ⦃ H∼★ = ∀∼★ ⦄ ⦃ Hns = a′ ⦄ A≢ L
    d n p ★⊑★ w h pC pA vl vr hyp
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    with substᵗ (σL h) A ≟Ty `∀ ★ | substᵗ (σR h) C′ ≟Ty `∀ ★
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | yes eq′ =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | yes eq | no ne′ =
  ⊥-elim (collapse!∀ (starFree h) c A≢ eq)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr hyp | other A≢ | other C≢
    | no ne | yes eq′ =
  ⊥-elim (collapse!∀ (starFreeR h) c′ C≢ eq′)
case∀ {A = A} {C′} ⦃ G∼★ = ∀∼★ ⦄ c ⦃ H∼★ = ∀∼★ ⦄ c′ ih L
    d n p ★⊑★ w {δ} h pC pA vl vr (t , a) | other A≢ | other C≢
    | no ne | no ne′ =
  ℰ-step2 d n ★⊑★ w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vl ne)
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
      vr ne′)
    (λ {s} s≤ → ℰ-bind₂ d s (∀⊑∀ ★⊑★) ★⊑★ w
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (just (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★))
        ⦃ Ans = nonstar-∀ ⦄ ⌉))
      (ih d s p (∀⊑∀ ★⊑★) w h pC (preB refl) vl vr
        (t , 𝒱-down d s≤ p w a))
      (λ e k≤ ql qr r →
        ℰ-value d _ ★⊑★ _ (ql 《 inj 》) (qr 《 inj 》)
          (injPair∀ d _ _ r)))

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
