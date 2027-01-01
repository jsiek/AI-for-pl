module proof.LR.CaseBRows where

-- File Charter:
--   * The rows of a left `∀ᶜ` or `inst` against a right injection or
--     projection at a target or source `∀` into `★` (notes/logrel-dgg.md,
--     "Two-sided rows"), generic in the
--     left cast, from the lifts and injection lemmas of
--     `proof.LR.CaseBInj`.
--   * `bangO⇒`, `bangO∀`: a right `c′ !` at `★ ⇒ ★` or `∀★`, any left
--     cast, a target below `★` of the ground's shape.  As `bang∀`: if
--     c′ is the identity at the ground, the left cast alone; otherwise
--     the right's `ground` step and the hypothesis at the lifted target;
--     then the right's injection (`injTop`).
--   * `proj？F`, `proj？A`: a right `？ c′` from `★ ⇒ ★` or `∀★`, any
--     left cast, a source below `★` of the ground's shape.  As
--     `case↦？⇒`: the right untags (`projRF`, `projRA`, from `projTop`;
--     one counted step in `≻`), after its `expand` if c′ is not the
--     identity; then the left cast alone, or the hypothesis at the
--     lifted source.
--   * `allProjShape`: against a left `∀ᶜ`, the right's projection's
--     ground has the shape of the left's source.

open import Data.Empty using (⊥-elim; ⊥)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym;
  _≢_)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (⌈_⌉; ⌈_⌉ˢ; ♯-id; ♯-↦; ♯-∀; ♯-？; _⊢_⇝_)
open import CastTerms using ($; Value; _⟨_⟩; _《_》; inj; ƛ_; Λ_; Term; fun; all;
  νᵥ; seal)
open import Reduction using (expand; ground; tag-untag)
open import proof.TypeSafety.Progress using (from-ground; other; same;
  to-ground)
open import proof.LR.Precision
open import proof.LR.RuntimeImprecision
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (ℰᵍ-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-value)
open import proof.LR.ConvLemma using (PreB; PreB-↑; preB)
open import proof.LR.CastLemma using (castˢ; CastCase; CastCaseL; CastHyp;
  CastHyp-↑; eL; eR; sL; sR; srcI; starFreeR; νCR; σR)
open import proof.LR.CastCases2 using (castRen; typedCast)
open import proof.LR.CastCases3 using (collapse!⇒; collapse？⇒; collapse？∀)
open import proof.LR.CaseBInst using (bang∀)
open import proof.LR.GroundAgree using (ShapeRel; sa; sf; shape-cast;
  shape-prec; shapeOf; sv; rv; shape-sv)
open import proof.LR.CaseBInj using (Lift; injK; injOfA; ka; kf; l-all; l-bot;
  l-dead; l-fun; lift⇒; lift∀; injTop; projTop)
open import proof.LR.World
open import proof.LR.IdentityCast using (ℰ-stepR≤)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- A right `c′ !` at `★ ⇒ ★` or `∀★`
------------------------------------------------------------------------

injC⇒ : ∀ {Θ} (μ : Env∼ Θ) → μ ⊢ ★ ⇒ ★ ∼ ★
injC⇒ μ = _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ} ★⇒★)
  ⦃ Ans = nonstar-⇒ ⦄

------------------------------------------------------------------------
-- The right's untag of a value related at a derivation below `★`
------------------------------------------------------------------------

-- a right value injected at `★ ⇒ ★`, or at `∀★`
data InjF {Θ} : Term Θ → Set where
  injF : ∀ {μ : Env∼ Θ} {W} → Value W
    → InjF (W ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ} ★⇒★)
                 ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩)

data InjA {Θ} : Term Θ → Set where
  injA : ∀ {μ : Env∼ Θ} {W} → Value W
    → InjA (W ⟨ ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ} ∀★)
                 ⦃ Ans = nonstar-∀ ⦄ ⌉ ⟩)

viewF : ∀ {Θ} {V : Term Θ} → Value V → injK kf V → InjF V
viewF (wr 《 inj ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Gns = nonstar-⇒ ⦄ 》) i =
  injF wr
viewF (wr 《 inj ⦃ Gᵍ = ＇ X ⦄ 》) ()
viewF (wr 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) ()
viewF (wr 《 inj ⦃ Gᵍ = ∀★ ⦄ 》) ()
viewF (wr 《 fun 》) ()
viewF (wr 《 all 》) ()
viewF (wr 《 νᵥ A≢★ gs 》) ()
viewF (wr 《 seal 》) ()
viewF (ƛ N) ()
viewF (Λ v) ()
viewF ($ κ) ()

viewA : ∀ {Θ} {V : Term Θ} → Value V → injK ka V → InjA V
viewA (wr 《 inj ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Gns = nonstar-∀ ⦄ 》) i =
  injA wr
viewA (wr 《 inj ⦃ Gᵍ = ＇ X ⦄ 》) ()
viewA (wr 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) ()
viewA (wr 《 inj ⦃ Gᵍ = ★⇒★ ⦄ 》) ()
viewA (wr 《 fun 》) ()
viewA (wr 《 all 》) ()
viewA (wr 《 νᵥ A≢★ gs 》) ()
viewA (wr 《 seal 》) ()
viewA (ƛ N) ()
viewA (Λ v) ()
viewA ($ κ) ()

------------------------------------------------------------------------
-- A right `？ c′` from `★ ⇒ ★` or `∀★`
------------------------------------------------------------------------

-- the right's projections at `★ ⇒ ★` and `∀★`
projCF : ∀ {Θ} {μ : Env∼ Θ} → μ ⊢ ★ ⇝ ★ ⇒ ★
projCF {μ = μ} =
  ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ} ★⇒★) ⦃ Bns = nonstar-⇒ ⦄ ⌉

projCA : ∀ {Θ} {μ : Env∼ Θ} → μ ⊢ ★ ⇝ `∀ ★
projCA {μ = μ} =
  ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ} ∀★) ⦃ Bns = nonstar-∀ ⦄ ⌉

-- a `∀` has no variable shape
noVarShape : ∀ {Φ : Corr Δ Δ′} (A : Ty (suc Δ)) {Y}
  → ShapeRel Φ (shapeOf (`∀ A)) (sv Y) → ⊥
noVarShape A h with shapeOf (`∀ A) in eq
noVarShape A (rv x) | sv X with shape-sv (`∀ A) eq
noVarShape A (rv x) | sv X | ()

-- the right's injection, after a relation at r′
injAfterF : ∀ d n {Φ : Corr Δ Δ′} {B} (r′ : Φ ⊢ B ⊑ ★ ⇒ ★)
    (r : Φ ⊢ B ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ′ : Env∼ (storeR w)}
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 d k r′ w₁ δ₁ Ql Qr
     → 𝒱 d k r w₁ δ₁ Ql (Qr ⟨ ⌈ injC⇒ μ₁ ⌉ ⟩))
  → ∀ {Ml Mr} → ℰ d n r′ w δ Ml Mr
  → ℰ d n r w δ Ml (Mr ⟨ ⌈ injC⇒ μ′ ⌉ ⟩)
injAfterF d n r′ r w {μ′ = μ′} f R =
  ℰ-bind₂ d n r′ r w nothing (just (cast ⌈ injC⇒ μ′ ⌉)) R
    (λ e k≤ ql qr a → ℰ-value d _ r _ ql (qr 《 inj 》) (f a))

bangF : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ ★ ⇒ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r′ : Φt ⊢ B ⊑ ★ ⇒ ★)
      (r : Φt ⊢ B ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql (Qr ⟨ ⌈ injC⇒ μ₁ ⌉ ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bangF cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    with to-ground ★⇒★ c′
bangF cl .(id ★ ↦ id ★) ih L dr n p r′ r f w h pC vl vr hyp | same =
  injAfterF dr n r′ r w f (L dr n p r′ w h pC vl vr hyp)
bangF {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty ★ ⇒ ★
bangF {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!⇒ (starFreeR h) c′ C≢ eq)
bangF {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR≤ dr n r w
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vr ne)
    (λ s≤ → injAfterF dr _ r′ r w f
      (ih dr _ p r′ w h pC (preB refl) vl vr (t , 𝒱-down dr s≤ p w a)))

-- a target below `★` of function shape
bangO⇒ : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ ★ ⇒ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ B ⊑ ★)
  → shapeOf B ≡ sf
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bangO⇒ cl c′ ih L dr n p r eq =
  bangF cl c′ ih L dr n p (proj₁ (lift⇒ r eq)) r
    (λ {k} {w₁} → injTop (proj₂ (lift⇒ r eq)) dr k w₁ inj tt)

-- a target below `★` of `∀★` shape
bangO∀ : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ B ⊑ ★)
  → shapeOf B ≡ sa
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
      (castˢ (eR h)
        (subst∼ (sR h) (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c′ ⦃ Ans = Cns ⦄))
        Vr)
bangO∀ cl c′ ih L dr n p r eq =
  bang∀ cl c′ ih L dr n p (proj₁ (lift∀ r eq)) r
    (λ {k} {w₁} → injTop (proj₂ (lift∀ r eq)) dr k w₁ inj tt)

-- the clauses that wrap the right in an injection say at which ground
funStarInj : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ ★) (q : Φ ⊢ B ⊑ ★)
    w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → funStar d n p q w δ Vl Vr → injFun Vr
funStarInj d n p q w (v 《 i 》) a = proj₁ a
funStarInj d n p q w (ƛ N) ()
funStarInj d n p q w (Λ v) ()
funStarInj d n p q w ($ κ) ()

deadStarInj : ∀ d n {Φ : Corr Δ Δ′} {A} (q : dead Φ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → allDeadStar d n q w δ Vl Vr → injAll Vr
deadStarInj d n q w (v 《 i 》) a = proj₁ a
deadStarInj d n q w (ƛ N) ()
deadStarInj d n q w (Λ v) ()
deadStarInj d n q w ($ κ) ()

injTopOf : ∀ {Φ : Corr Δ Δ′} {B} {k} {p : Φ ⊢ B ⊑ ★} {p′} → Lift k p p′
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → 𝒱 d n p w δ Vl Vr → injK k Vr
injTopOf (l-fun {q₁ = q₁} {q₂}) d n w vr a = funStarInj d n q₁ q₂ w vr a
injTopOf (l-dead q) d n w vr a = deadStarInj d n q w vr a
injTopOf l-bot d n w vr ()
injTopOf (l-all {z = z} L) d n w vr a = injOfA L z (proj₁ a)

-- the right untags at `★ ⇒ ★`
projRF : ∀ {Φ : Corr Δ Δ′} {B} {p : Φ ⊢ B ⊑ ★} {p′} → Lift kf p p′
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {bns : NonStar {storeR w} (★ ⇒ ★)} {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n p w δ Vl Vr
  → ℰ d n p′ w δ Vl
      (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ′} ★⇒★)
              ⦃ Bns = bns ⦄ ⌉ ⟩)
projRF {p′ = p′} L d n w {bns = nonstar-⇒} vl vr a
    with viewF vr (injTopOf L d n w vr a)
projRF {p′ = p′} L d n w {bns = nonstar-⇒} vl vr a | injF wr =
  ℰ-stepR≤ d n p′ w
    (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
      ⦃ Gns = nonstar-⇒ ⦄ wr)
    (λ s≤ → ℰ-value d _ p′ w vl wr
      (𝒱-down d s≤ p′ w (projTop L d n w vr a)))

-- the right untags at `∀★`
projRA : ∀ {Φ : Corr Δ Δ′} {B} {p : Φ ⊢ B ⊑ ★} {p′} → Lift ka p p′
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {bns : NonStar {storeR w} (`∀ ★)} {Vl Vr}
  → Value Vl → Value Vr → 𝒱 d n p w δ Vl Vr
  → ℰ d n p′ w δ Vl
      (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ′} ∀★)
              ⦃ Bns = bns ⦄ ⌉ ⟩)
projRA {p′ = p′} L d n w {bns = nonstar-∀} vl vr a
    with viewA vr (injTopOf L d n w vr a)
projRA {p′ = p′} L d n w {bns = nonstar-∀} vl vr a | injA wr =
  ℰ-stepR≤ d n p′ w
    (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
      ⦃ Gns = nonstar-∀ ⦄ wr)
    (λ s≤ → ℰ-value d _ p′ w vl wr
      (𝒱-down d s≤ p′ w (projTop L d n w vr a)))

module _ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ} {D′ : Ty Δ′}
    (cl : ν ⊢ C ∼ B) where

  -- after the right's `expand`: its untag, then the hypothesis
  thenF : (c′ : ν′ ⊢ ★ ⇒ ★ ∼ D′) → CastCase cl c′
    → ∀ dr s {Φs Φt : Corr Δ Δ′} {p : Φs ⊢ C ⊑ ★} {p′} → Lift kf p p′
    → (r : Φt ⊢ B ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt dr w δ ν ν′)
    → PreB w (rights δ) (σR h) D′
    → ∀ {Vl Vr} → Value Vl → Value Vr → Typedᴿ w ★ Vr
    → 𝒱 dr s p w (srcI h) Vl Vr
    → ℰ dr s r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
        (castˢ (eR h) (subst∼ (sR h) c′)
          (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = νCR h} ★⇒★)
                  ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩))
  thenF c′ ih dr s {p′ = p′} Lp r w {δ} h pA vl vr t a =
    ℰ-bind₂ᵀ dr s p′ r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) cl ⌉ˢ (eL h))))
      (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t projCF (♯-？ (♯-↦ ♯-id ♯-id)))
      (projRF Lp dr s w vl vr a)
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) cl Ql))
          (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
          (ih dr k p′ r _ (CastHyp-↑ h e) (preB refl)
            (PreB-↑ pA e) ql qr (tq , a′)))

  -- `★ ⇒ ★`
  proj？F : (c′ : ν′ ⊢ ★ ⇒ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
    → CastCase cl c′ → CastCaseL cl
    → ∀ dr n {Φs Φt : Corr Δ Δ′} {p : Φs ⊢ C ⊑ ★} {p′} → Lift kf p p′
    → (r : Φt ⊢ B ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt dr w δ ν ν′)
    → PreB w (rights δ) (σR h) D′
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
    → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
        (castˢ (eR h)
          (subst∼ (sR h) (？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c′ ⦃ Bns = Dns ⦄))
          Vr)
  proj？F c′ ih L dr n Lp r w h pA vl vr hyp with from-ground ★⇒★ c′
  proj？F .(id ★ ↦ id ★) ih L dr n {p′ = p′} Lp r w {δ} h pA vl vr (t , a)
      | same =
    ℰ-bind₂ᵀ dr n p′ r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) cl ⌉ˢ (eL h)))) nothing
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = ★ ⇒ ★}
        (preB refl) (preB refl) t projCF (♯-？ (♯-↦ ♯-id ♯-id)))
      (projRF Lp dr n w vl vr a)
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) cl Ql)) refl
          (L dr k p′ r _ (CastHyp-↑ h e) (preB refl) ql qr (tq , a′)))
  proj？F c′ ih L dr n Lp r w h pA vl vr hyp | other D≢
      with substᵗ (σR h) D′ ≟Ty ★ ⇒ ★
  proj？F c′ ih L dr n Lp r w h pA vl vr hyp | other D≢ | yes eq =
    ⊥-elim (collapse？⇒ (starFreeR h) c′ D≢ (sym eq))
  proj？F c′ ih L dr n {p = p} Lp r w h pA vl vr (t , a)
      | other D≢ | no ne =
    ℰ-stepR≤ dr n r w
      (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄
        vr (λ eq → ne (sym eq)))
      (λ s≤ → thenF c′ ih dr _ Lp r w h pA vl vr t (𝒱-down dr s≤ p w a))

  thenA : (c′ : ν′ ⊢ `∀ ★ ∼ D′) → CastCase cl c′
    → ∀ dr s {Φs Φt : Corr Δ Δ′} {p : Φs ⊢ C ⊑ ★} {p′} → Lift ka p p′
    → (r : Φt ⊢ B ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt dr w δ ν ν′)
    → PreB w (rights δ) (σR h) D′
    → ∀ {Vl Vr} → Value Vl → Value Vr → Typedᴿ w ★ Vr
    → 𝒱 dr s p w (srcI h) Vl Vr
    → ℰ dr s r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
        (castˢ (eR h) (subst∼ (sR h) c′)
          (Vr ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = νCR h} ∀★)
                  ⦃ Bns = nonstar-∀ ⦄ ⌉ ⟩))
  thenA c′ ih dr s {p′ = p′} Lp r w {δ} h pA vl vr t a =
    ℰ-bind₂ᵀ dr s p′ r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) cl ⌉ˢ (eL h))))
      (just (cast (⌈ subst∼ (sR h) c′ ⌉ˢ (eR h))))
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t projCA (♯-？ (♯-∀ ♯-id)))
      (projRA Lp dr s w vl vr a)
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) cl Ql))
          (sym (castRen (ρS e) (sR h) (eR h) c′ Qr))
          (ih dr k p′ r _ (CastHyp-↑ h e) (preB refl)
            (PreB-↑ pA e) ql qr (tq , a′)))

  -- `∀★`
  proj？A : (c′ : ν′ ⊢ `∀ ★ ∼ D′) ⦃ Dns : NonStar D′ ⦄
    → CastCase cl c′ → CastCaseL cl
    → ∀ dr n {Φs Φt : Corr Δ Δ′} {p : Φs ⊢ C ⊑ ★} {p′} → Lift ka p p′
    → (r : Φt ⊢ B ⊑ D′) → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt dr w δ ν ν′)
    → PreB w (rights δ) (σR h) D′
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
    → ℰ dr n r w δ (castˢ (eL h) (subst∼ (sL h) cl) Vl)
        (castˢ (eR h)
          (subst∼ (sR h) (？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c′ ⦃ Bns = Dns ⦄))
          Vr)
  proj？A c′ ih L dr n Lp r w h pA vl vr hyp with from-ground ∀★ c′
  proj？A .(∀ᶜ (id ★)) ih L dr n {p′ = p′} Lp r w {δ} h pA vl vr (t , a)
      | same =
    ℰ-bind₂ᵀ dr n p′ r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) cl ⌉ˢ (eL h)))) nothing
      (typedCast {Bs = rights δ} {σ = σR h} {A = ★} {B = `∀ ★}
        (preB refl) (preB refl) t projCA (♯-？ (♯-∀ ♯-id)))
      (projRA Lp dr n w vl vr a)
      (λ e {k} k≤ {Ql} {Qr} ql qr a′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) cl Ql)) refl
          (L dr k p′ r _ (CastHyp-↑ h e) (preB refl) ql qr (tq , a′)))
  proj？A c′ ih L dr n Lp r w h pA vl vr hyp | other D≢
      with substᵗ (σR h) D′ ≟Ty `∀ ★
  proj？A c′ ih L dr n Lp r w h pA vl vr hyp | other D≢ | yes eq =
    ⊥-elim (collapse？∀ (starFreeR h) c′ D≢ (sym eq))
  proj？A c′ ih L dr n {p = p} Lp r w h pA vl vr (t , a)
      | other D≢ | no ne =
    ℰ-stepR≤ dr n r w
      (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄
        vr (λ eq → ne (sym eq)))
      (λ s≤ → thenA c′ ih dr _ Lp r w h pA vl vr t (𝒱-down dr s≤ p w a))

------------------------------------------------------------------------
-- The ground of a right projection against a left `∀ᶜ`
------------------------------------------------------------------------

allProjShape : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′}
    {A B : Ty (suc Δ)} {G D′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B)
    (g : Ground G) (c′ : ν′ ⊢ G ∼ D′) (Dns : NonStar D′)
  → Φ ⊢ `∀ B ⊑ D′ → ShapeRel Φ (shapeOf (`∀ A)) (shapeOf G)
allProjShape c g c′ Dns r =
  subst (λ s → ShapeRel _ s _) (sym (shape-cast (∀ᶜ c) (λ ()) (λ ())))
    (subst (ShapeRel _ _) (sym (shape-cast c′ (ground≢★ g) (nonStar≢★ Dns)))
      (shape-prec r (nonStar≢★ Dns)))
