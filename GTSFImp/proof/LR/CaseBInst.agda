module proof.LR.CaseBInst where

-- File Charter:
--   * A left cast against a right injection `c′ !` at a closed ground
--     `ι` or `∀★`, generic in the left cast (`bangι`, `bang∀`; `★ ⇒ ★`
--     is `proof.LR.CaseBFun`, `bang⇒`): if c′ is the identity at the
--     ground, the right is already an injection: the left cast alone,
--     then the right's injection (`Inj`); otherwise the right's `ground`
--     step, the hypothesis at the left against c′, the injection.  A
--     collapse (c′ the identity only after σR) is refuted by
--     `starFreeR`.
--   * Used for a left `inst` against a right `!` (notes/logrel-dgg.md,
--     "The cast lemma: the case table", `rowInst!`): the target's shape
--     is the right ground's (`instShape`, ground agreement), so at `ι`
--     the target is `ι ⊑ ★` (`shape-sb`), at `∀★` it is `∀★ ⊑ ★`,
--     `∀X.X ⊑ ★`, or a `∀` over a left-only or dead variable into `★`
--     (the last two by `proof.LR.CaseBRows`, `bangO∀`).  `allShape` is
--     the same for a left `∀ᶜ` (`proof.LR.CastInduction`, `stepAll!`).
--   * The injections: `injRι` (`ι ⊑ ι` to `ι ⊑ ★`), `injR∀` (the pair
--     clause at `★ ⊑ ★` to `★`'s `∀★` payload, the same stage in `≺`,
--     one down in `≻`), `injBot` (`∀X.X ⊑ ∀★` is empty).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n; ≤-refl)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj)
open import Reduction using (ground)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeSafety.Progress using (to-ground; same; other)
open import proof.LR.InterpProps using (ℰᵍ-map)
open import proof.LR.Monotone using (𝒱-down; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-stepR; ℰ-bind₂)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; preB)
open import proof.LR.IdentityCast using (𝒱→starAt)
open import proof.LR.GroundAgree using (Shape; ShapeRel; shapeOf; sb; sv;
  sf; sa; sn; down; shape-in; groundAgree; rb; rf; ra)
open import proof.LR.CastLemma using (CastCase; CastCaseL; CastHyp; sL;
  sR; σR; goodS; starFreeR; srcI)
open import proof.LR.CastCases3 using (★-at; collapse!ι; collapse!∀)
open import proof.LR.CastCases4 using (pair→starAll)

-- the right's injections at `ι` and `∀★`
injCι : ∀ {Θ} (μ : Env∼ Θ) ι → μ ⊢ ‵ ι ∼ ★
injCι μ ι = _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ} (‵ ι))
  ⦃ Ans = nonstar-ι ⦄

injC∀ : ∀ {Θ} (μ : Env∼ Θ) → μ ⊢ `∀ ★ ∼ ★
injC∀ μ = _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ} ∀★) ⦃ Ans = nonstar-∀ ⦄

------------------------------------------------------------------------
-- Shapes
------------------------------------------------------------------------

private
  variable
    Δ Δ′ : TyCtx

down≡sb : ∀ (s : Shape (suc Δ)) {ι} → down s ≡ sb ι → s ≡ sb ι
down≡sb (sb ι) refl = refl
down≡sb (sv zero) ()
down≡sb (sv (suc X)) ()
down≡sb sf ()
down≡sb sa ()
down≡sb sn ()

-- only a base type has a base shape
shape-sb : ∀ (A : Ty Δ) {ι} → shapeOf A ≡ sb ι → A ≡ ‵ ι
shape-sb (＇ Y) ()
shape-sb (‵ ι) refl = refl
shape-sb ★ ()
shape-sb (A ⇒ B) ()
shape-sb (`∀ A) eq with occurs? zero A
shape-sb (`∀ A) eq | present i with shape-sb A (down≡sb (shapeOf A) eq)
shape-sb (`∀ A) eq | present () | refl
shape-sb (`∀ A) () | absent n

sbOf : ∀ {Φ : Corr Δ Δ′} {s ι} → ShapeRel Φ s (sb ι) → s ≡ sb ι
sbOf rb = refl

sfOf : ∀ {Φ : Corr Δ Δ′} {s} → ShapeRel Φ s sf → s ≡ sf
sfOf rf = refl

saOf : ∀ {Φ : Corr Δ Δ′} {s} → ShapeRel Φ s sa → s ≡ sa
saOf ra = refl

-- a left `inst` against a right cast into a ground: the target's shape
instShape : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′}
    {A : Ty (suc Δ)} {B : Ty Δ} {C′ G′ : Ty Δ′} ⦃ Anv : NonVar A ⦄
    ⦃ z∈A : zero ∈ᵗ A ⦄ (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
    (g′ : Ground G′) (c′ : ν′ ⊢ C′ ∼ G′) (Cns : NonStar C′)
  → Φ ⊢ `∀ A ⊑ C′ → ShapeRel Φ (shapeOf B) (shapeOf G′)
instShape c B≢★ g′ c′ Cns p =
  groundAgree p (nonStar≢★ Cns) ((inst c) B≢★) B≢★ c′ (ground≢★ g′)

-- the same for a left `∀ᶜ`
allShape : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′}
    {A B : Ty (suc Δ)} {C′ G′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B)
    (g′ : Ground G′) (c′ : ν′ ⊢ C′ ∼ G′) (Cns : NonStar C′)
  → Φ ⊢ `∀ A ⊑ C′ → ShapeRel Φ (shapeOf (`∀ B)) (shapeOf G′)
allShape c g′ c′ Cns p =
  groundAgree p (nonStar≢★ Cns) (∀ᶜ c) (λ ()) c′ (ground≢★ g′)

------------------------------------------------------------------------
-- The right's injections
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  injRι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {ι} {Ql Qr}
    → 𝒱 d k (ι⊑ι {Φ = Φ} {ι = ι}) w δ Ql Qr
    → 𝒱 d k (ι⊑★ {Φ = Φ} {ι = ι}) w δ Ql
        (Qr ⟨ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ′} (‵ ι))
                ⦃ Ans = nonstar-ι ⦄ ⟩)
  injRι ≺ k w (κ , refl , refl) = refl , refl
  injRι ≻ zero w a = tt
  injRι ≻ (suc k) w (κ , refl , refl) = refl , refl

  -- the pair clause at `★ ⊑ ★` is `★`'s `∀★` payload at the same stage
  pair→starAll₀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′} {W Wr}
    → allPair d k (★⊑★ {Φ = pair Φ}) w δ W Wr
    → starAll d k w W
        (Wr ⟨ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ′} ∀★)
               ⦃ Ans = nonstar-∀ ⦄ ⟩)
  pair→starAll₀ d k w f =
    tt , λ e le c₀ wf T₀ eqT →
      ℰᵍ-map d _ _
        (λ le′ w″ e′ V V′ a →
          𝒱→starAt d (≤′-trans le′ le) w″
            (★-at d _ w″
              (𝒱≤-cast d (≤′-trans le′ le) ≤′-refl ★⊑★ w″ a)))
        (f e le c₀ wf T₀ eqT ★ refl)

  injR∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {Ql Qr}
    → 𝒱 d k (∀⊑∀ (★⊑★ {Φ = pair Φ})) w δ Ql Qr
    → 𝒱 d k (∀★⊑★ {Φ = Φ}) w δ Ql
        (Qr ⟨ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ′} ∀★)
                ⦃ Ans = nonstar-∀ ⦄ ⟩)
  injR∀ ≺ k w {δ} {μ′} f = pair→starAll₀ ≺ k w {δ = δ} {μ′ = μ′} f
  injR∀ ≻ zero w f = tt
  injR∀ ≻ (suc k) w {δ} {μ′} f = pair→starAll ≻ k w {δ = δ} {μ′ = μ′} f

  injBot : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ′ : Env∼ (storeR w)}
      {Ql Qr}
    → 𝒱 d k (bot-elim {Φ = Φ}) w δ Ql Qr
    → 𝒱 d k (bot⊑★ {Φ = Φ}) w δ Ql
        (Qr ⟨ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ′} ∀★)
                ⦃ Ans = nonstar-∀ ⦄ ⟩)
  injBot ≺ k w ()
  injBot ≻ k w ()

------------------------------------------------------------------------
-- A left cast against a right `c′ !` at `ι`
------------------------------------------------------------------------

-- the right's injection, after a relation at r′
injAfterι : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {B} {ι : Base} (r′ : Φ ⊢ B ⊑ ‵ ι)
    (r : Φ ⊢ B ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ′ : Env∼ (storeR w)}
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 d k r′ w₁ δ₁ Ql Qr
     → 𝒱 d k r w₁ δ₁ Ql (Qr ⟨ (injCι μ₁ ι) ⟩))
  → ∀ {Ml Mr} → ℰ d n r′ w δ Ml Mr → ℰ d n r w δ Ml (Mr ⟨ (injCι μ′ ι) ⟩)
injAfterι d n {ι = ι} r′ r w {μ′ = μ′} f R =
  ℰ-bind₂ d n r′ r w nothing (just (cast ((injCι μ′ ι)))) R
    (λ e k≤ ql qr a → ℰ-value d _ r _ ql (qr 《 inj 》) (f a))

bangι : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} {ι : Base} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ ‵ ι)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r′ : Φt ⊢ B ⊑ ‵ ι)
      (r : Φt ⊢ B ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql (Qr ⟨ (injCι μ₁ ι) ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (Vl ⟨ subst∼ (sL h) cl ⟩)
      (Vr ⟨ subst∼ (sR h)
              (_! ⦃ Gᵍ = (‵ ι) ⦄ ⦃ G∼★ = ι∼★ ⦄ c′ ⦃ Ans = Cns ⦄) ⟩)
bangι cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    with to-ground (‵ _) c′
bangι cl .(id _) ih L dr n p r′ r f w h pC vl vr hyp | same =
  injAfterι dr n r′ r w f (L dr n p r′ w h pC vl vr hyp)
bangι {C′ = C′} {ι = ι} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty ‵ ι
bangι {C′ = C′} {ι = ι} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!ι (starFreeR h) c′ C≢ eq)
bangι {C′ = C′} {ι = ι} cl c′ ih L ≺ n p r′ r f w h pC vl vr hyp
    | other C≢ | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≺ n r′ r w f
      (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bangι {C′ = C′} {ι = ι} cl c′ ih L ≻ zero p r′ r f w h pC vl vr hyp
    | other C≢ | no ne = ℰ-zero ≻ r w
bangι {C′ = C′} {ι = ι} cl c′ ih L ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vr ne)
    (injAfterι ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

------------------------------------------------------------------------
-- A left cast against a right `c′ !` at `∀★`
------------------------------------------------------------------------

-- the right's injection, after a relation at r′
injAfter∀ : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {B} (r′ : Φ ⊢ B ⊑ `∀ ★)
    (r : Φ ⊢ B ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {μ′ : Env∼ (storeR w)}
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 d k r′ w₁ δ₁ Ql Qr
     → 𝒱 d k r w₁ δ₁ Ql (Qr ⟨ (injC∀ μ₁) ⟩))
  → ∀ {Ml Mr} → ℰ d n r′ w δ Ml Mr → ℰ d n r w δ Ml (Mr ⟨ (injC∀ μ′) ⟩)
injAfter∀ d n r′ r w {μ′ = μ′} f R =
  ℰ-bind₂ d n r′ r w nothing (just (cast ((injC∀ μ′)))) R
    (λ e k≤ ql qr a → ℰ-value d _ r _ ql (qr 《 inj 》) (f a))

bang∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C B : Ty Δ}
    {C′ : Ty Δ′} (cl : ν ⊢ C ∼ B) (c′ : ν′ ⊢ C′ ∼ `∀ ★)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase cl c′ → CastCaseL cl
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r′ : Φt ⊢ B ⊑ `∀ ★)
      (r : Φt ⊢ B ⊑ ★)
  → (∀ {k} {w₁} {δ₁ : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)}
       {μ₁ : Env∼ (storeR w₁)}
       {Ql Qr} → 𝒱 dr k r′ w₁ δ₁ Ql Qr
     → 𝒱 dr k r w₁ δ₁ Ql (Qr ⟨ (injC∀ μ₁) ⟩))
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ dr n p w (srcI h) Vl Vr
  → ℰ dr n r w δ (Vl ⟨ subst∼ (sL h) cl ⟩)
      (Vr ⟨ subst∼ (sR h)
              (_! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c′ ⦃ Ans = Cns ⦄) ⟩)
bang∀ cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    with to-ground ∀★ c′
bang∀ cl .(∀ᶜ (id ★)) ih L dr n p r′ r f w h pC vl vr hyp | same =
  injAfter∀ dr n r′ r w f (L dr n p r′ w h pC vl vr hyp)
bang∀ {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ with substᵗ (σR h) C′ ≟Ty `∀ ★
bang∀ {C′ = C′} cl c′ ih L dr n p r′ r f w h pC vl vr hyp
    | other C≢ | yes eq =
  ⊥-elim (collapse!∀ (starFreeR h) c′ C≢ eq)
bang∀ {C′ = C′} cl c′ ih L ≺ n p r′ r f w h pC vl vr hyp
    | other C≢ | no ne =
  ℰ-stepR ≺ n r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≺ n r′ r w f
      (ih ≺ n p r′ w h pC (preB refl) vl vr hyp))
bang∀ {C′ = C′} cl c′ ih L ≻ zero p r′ r f w h pC vl vr hyp
    | other C≢ | no ne = ℰ-zero ≻ r w
bang∀ {C′ = C′} cl c′ ih L ≻ (suc m) p r′ r f w h pC vl vr (t , a)
    | other C≢ | no ne =
  ℰ-stepR ≻ m r w
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vr ne)
    (injAfter∀ ≻ m r′ r w f
      (ih ≻ m p r′ w h pC (preB refl) vl vr
        (t , 𝒱-down ≻ (n≤1+n m) p w (goodS h) a)))

------------------------------------------------------------------------
-- A left `inst` against a right `!`, by the ground and the target
------------------------------------------------------------------------

sb≢sf : ∀ {ι} → sb {Δ} ι ≢ sf
sb≢sf ()

sv≢sf : ∀ {X : TyVar Δ} → sv X ≢ sf
sv≢sf ()

sa≢sf : sa {Δ} ≢ sf
sa≢sf ()

sb≢sa : ∀ {ι} → sb {Δ} ι ≢ sa
sb≢sa ()

sv≢sa : ∀ {X : TyVar Δ} → sv X ≢ sa
sv≢sa ()

sf≢sa : sf {Δ} ≢ sa
sf≢sa ()

-- at `ι`: the target is `ι ⊑ ★`
instι! : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {B : Ty Δ}
    {C′ : Ty Δ′} {ι} ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ ‵ ι)
    ⦃ Cns : NonStar C′ ⦄
  → CastCase ((inst c) B≢★) c′ → CastCaseL ((inst c) B≢★)
  → CastCase ((inst c) B≢★)
      (_! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c′ ⦃ Ans = Cns ⦄)
instι! {B = B} c B≢★ c′ ⦃ Cns = a′ ⦄ ih L d n p r
    with shape-sb B (sbOf (instShape c B≢★ (‵ _) c′ a′ p))
instι! c B≢★ c′ ⦃ Cns = a′ ⦄ ih L d n p ι⊑★ | refl =
  λ w h pC pA vl vr hyp →
  bangι ((inst c) B≢★) c′ ⦃ Cns = a′ ⦄ ih L d n p ι⊑ι ι⊑★
    (λ {k} {w₁} → injRι d k w₁) w h pC vl vr hyp
