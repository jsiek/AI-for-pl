module proof.LR.ConvBase where

-- File Charter:
--   * Machinery for the reveal (`proof.LR.Reveal`) that does not depend on
--     its hypotheses:
--       - disjointness of the kinds of variables;
--       - the right side's conversion, if any, as an optional frame;
--       - at most one pure step on each side, and the stages of an
--         application's step;
--       - the application of a converted function as two binds.

open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing; Maybe)
open import Data.Nat using (_≤_; suc; zero; ℕ; _<_)
open import Data.Nat.Properties using (n≤1+n; ≤-refl)
open import Data.Empty using (⊥-elim; ⊥)
open import Data.Product using (_,_; _×_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl)
open import Types
open import Coercion
open import CastTerms using ($; Term; Value; _·_; ƛ_; Λ_)
import CastTerms as CT
open import Reduction using (_—→_; []; ↠-refl; ↠-step)
open import proof.Reduction using (composeReduction)
open import proof.TypeSafety.Progress using (progress; done; crash; step)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TermRename using (renameᵗᵐ-id)
open import Data.Unit using (⊤; tt)
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import proof.LR.Steps using (Runs; none; more)
open import proof.LR.Frame using (renameFrame; app₂; cast)
open import proof.LR.FrameProps using (frame-blame; frame-↠)
open import proof.LR.Precision
open import proof.LR.StoreSteps using (stay; done; more)
open import proof.LR.Relation
open import proof.LR.InterpProps using (Typedᴿ-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (MFrame; mplug; renameMFrame;
  arriveTyped; ℰ-anti-≻; ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-stepL; ℰ-stepR; ℰ-value)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses using (Fun; ℰ-zero)
open import proof.LR.ConvSyntax

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

↔-only-⊥ : ∀ {Φ : Corr Δ Δ′} {X Y} → Φ ∋ X ↔ Y → Φ ∋ X only → ⊥
↔-only-⊥ ↔-here ()
↔-only-⊥ (↔-pair x) (only-pair y) = ↔-only-⊥ x y
↔-only-⊥ (↔-only x) (only-only y) = ↔-only-⊥ x y
↔-only-⊥ (↔-dead x) (only-dead y) = ↔-only-⊥ x y
↔-only-⊥ (↔-gonly x) (only-gonly y) = ↔-only-⊥ x y
↔-only-⊥ (↔-rvar x) (only-rvar y) = ↔-only-⊥ x y
↔-only-⊥ ↔-link-here ()
↔-only-⊥ (↔-link x) (only-link y) = ↔-only-⊥ x y

------------------------------------------------------------------------
-- The right side's conversion
------------------------------------------------------------------------

-- the right side's conversion, if any: its store variable and
-- representation
RConv : TyCtx → Set
RConv Θ = Maybe (TyVar Θ × Ty Θ)

renRConv : ∀ {Θ Θ′} → Θ ↪ᵗ Θ′ → RConv Θ → RConv Θ′
renRConv ρ nothing = nothing
renRConv ρ (just (α′ , R)) =
  just (toRenameᵗ ρ α′ , renameᵗ (toRenameᵗ ρ) R)

-- the mode of the right side's conversion
RSpot : ∀ {Θ} → RConv Θ → Set
RSpot nothing = ⊤
RSpot (just (α′ , R)) = Spot α′

renRS : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) → RSpot rc
  → RSpot (renRConv ρ rc)
renRS ρ nothing tt = tt
renRS ρ (just (α′ , R)) s′ = renₛ ρ s′

flipRS : ∀ {Θ} (rc : RConv Θ) → RSpot rc → RSpot rc
flipRS nothing tt = tt
flipRS (just (α′ , R)) s′ = flipₛ s′

-- the frames of the right side's reveal and conceal at the type B
revFrame : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → MFrame Θ
revFrame nothing tt B = nothing
revFrame (just (α′ , R)) s′ B = just (cast (rev s′ R B))

conFrame : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → MFrame Θ
conFrame nothing tt B = nothing
conFrame (just (α′ , R)) s′ B = just (cast (con s′ R B))

revM : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → Term Θ → Term Θ
revM rc s′ B V = mplug (revFrame rc s′ B) V

conM : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → Term Θ → Term Θ
conM rc s′ B V = mplug (conFrame rc s′ B) V

-- the stages at which a conceal is needed: below N when the counted
-- side converts, up to N otherwise (`≻`, the right not converting)
ConB : ∀ {Θ} → Dir → RConv Θ → ℕ → ℕ → Set
ConB ≺ rc k N = k < N
ConB ≻ nothing k N = k ≤ N
ConB ≻ (just c) k N = k < N

infix 2 _—→?_

data _—→?_ {Δ} : Term Δ → Term Δ → Set where
  stay : ∀ {M} → M —→? M
  step : ∀ {M N} → M —→ N → M —→? N

-- a right step exactly when the right converts
RStep : ∀ {Θ} → RConv Θ → Term Θ → Term Θ → Set
RStep nothing M M′ = M ≡ M′
RStep (just c) M M′ = M —→ M′

------------------------------------------------------------------------
-- At most one pure step on each side
------------------------------------------------------------------------

ℰ-≡ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {Ml Ml′ Mr Mr′}
  → Ml ≡ Ml′ → Mr ≡ Mr′ → ℰ d n p w δ Ml Mr → ℰ d n p w δ Ml′ Mr′
ℰ-≡ d n p w δ refl refl r = r

-- the left is already a value
ℰ-stepR? : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → ∀ {Vl Mr Vr} → Mr —→? Vr → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → ℰ d n p w δ Vl Mr
ℰ-stepR? d n p w stay vl vr r = ℰ-value d n p w vl vr r
ℰ-stepR? ≺ n p w (step s) vl vr r =
  ℰ-stepR ≺ n p w s (ℰ-value ≺ n p w vl vr r)
ℰ-stepR? ≻ zero p w (step s) vl vr r = ℰ-zero ≻ p w
ℰ-stepR? ≻ (suc k) p w (step s) vl vr r =
  ℰ-stepR ≻ k p w s (ℰ-value ≻ k p w vl vr (𝒱-down ≻ (n≤1+n k) p w r))

ℰ-steps? : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → ∀ {Ml Mr Vl Vr} → Ml —→? Vl → Mr —→? Vr → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → ℰ d n p w δ Ml Mr
ℰ-steps? d n p w stay sr vl vr r = ℰ-stepR? d n p w sr vl vr r
ℰ-steps? ≺ zero p w (step s) sr vl vr r = ℰ-zero ≺ p w
ℰ-steps? ≺ (suc k) p w (step s) sr vl vr r =
  ℰ-stepL ≺ k p w s
    (ℰ-stepR? ≺ k p w sr vl vr (𝒱-down ≺ (n≤1+n k) p w r))
ℰ-steps? ≻ n p w (step s) sr vl vr r =
  ℰ-stepL ≻ n p w s (ℰ-stepR? ≻ n p w sr vl vr r)

------------------------------------------------------------------------
-- Applications of converted functions
------------------------------------------------------------------------

-- the argument, the application, and the conversion of the result
app-core : ∀ d s {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ₁ δ₂ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {Vl Vr Ul Ur} (vl : Value Vl) (vr : Value Vr)
    (FL : MFrame (ΔL w)) (FR : MFrame (storeR w))
  → Typedᴿ w (substᵗ (δr δ₁) A′) Ur
  → ℰ d s p w δ₁ Ul Ur
  → Fun d s p q w δ₁ Vl Vr
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ₁ ↑ᴵ e) Ql Qr
       → ℰ d k q w′ (δ₂ ↑ᴵ e) (mplug (renameMFrame (ρL e) FL) Ql)
           (mplug (renameMFrame (ρS e) FR) Qr))
  → ℰ d s q w δ₂ (mplug FL (Vl · Ul)) (mplug FR (Vr · Ur))
app-core d s {A′ = A′} p q w {δ₁} {δ₂} vl vr FL FR tU inner f K =
  ℰ-bind₂ d s q q w {δ₁ = δ₁} {δ₂ = δ₂} FL FR
    (ℰ-bind₂ᵀ d s p q w {δ₁ = δ₁} {δ₂ = δ₁}
      (just (app₂ _ vl)) (just (app₂ _ vr)) tU inner K₁)
    K
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Pl Pr} → Value Pl → Value Pr
    → 𝒱 d k p w′ (δ₁ ↑ᴵ e) Pl Pr
    → Typedᴿ w′ (substᵗ (δr (δ₁ ↑ᴵ e)) A′) Pr → _
  K₁ e {zero} k≤s pl pr r tP = ℰ-zero d q _
  K₁ e {suc k} k≤s pl pr r tP =
    f e k≤s _ _ pl pr (𝒱-down d (n≤1+n k) p _ r) tP

-- a typed application steps
app-runs : ∀ {w : World} {T} {L M : Term (storeR w)}
  → Typedᴿ w T (L · M) → Runs (L · M) 1
app-runs (typedᴿ T₀ eq t) with progress t
app-runs (typedᴿ T₀ eq t) | done ()
app-runs (typedᴿ T₀ eq t) | crash ()
app-runs (typedᴿ T₀ eq t) | step s = _ , _ , _ , more s none

-- `≻`, the right argument a value already: the arguments are related at
-- stage k, and the applications at stage k + 1 (at k = 0 the right's own
-- step is enough)
app-valR : ∀ k {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {T Vl Vr Ul Ur}
  → Value Vl → Value Ur → Typedᴿ w T (Vr · Ur)
  → Typedᴿ w (substᵗ (δr δ) A′) Ur
  → ℰ ≻ k p w δ Ul Ur
  → Fun ≻ (suc k) p q w δ Vl Vr
  → ℰ ≻ (suc k) q w δ (Vl · Ul) (Vr · Ur)
app-valR k p q w vl ur t tU (inj₁ (Δ″ , χs , N , none)) f = inj₁ (app-runs t)
app-valR k p q w vl ur t tU (inj₁ (Δ″ , χs , N , more s ss)) f =
  ⊥-elim (value-no-step ur s)
app-valR k p q w vl ur t tU (inj₂ (inj₁ (Δ″ , χs , b))) f =
  inj₂ (inj₁ (Δ″ , _ , composeReduction (frame-↠ (app₂ _ vl) b)
    (↠-step (frame-blame (renameFrame _ (app₂ _ vl))) ↠-refl)))
app-valR k {A′ = A′} p q w {δ} vl ur t tU
    (inj₂ (inj₂ (_ , m , le , ΔL₁ , χsL , Pl , _ , _ , _ , refl , sl , none ,
      pl , pr , Δ₁ , p₁ , ρ , st , tags , ok , r))) f =
  ℰ-anti-≻ q (frame-↠ (app₂ _ vl) sl) none st tags ok
    (ℰ-≡ ≻ (suc k) q _ _ refl (cong (_· _) (renameᵗᵐ-id _))
      (f (stepExt {w = w} χsL [] st tags ok) ≤-refl _ _ pl pr r
        (Typedᴿ-≡ (ren-rights ρ (rights δ) A′)
          (arriveTyped w _ tU ↠-refl st))))
app-valR k p q w vl ur t tU
    (inj₂ (inj₂ (_ , m , le , ΔL₁ , χsL , Pl , _ , _ , _ , eq , sl , more s ss
      , a))) f =
  ⊥-elim (value-no-step ur s)

-- the stages of an application's step: the counted side steps, unless
-- in `≻` the right does not convert
ℰ-app-steps : ∀ d {n N} {Φ : Corr Δ Δ′} {B B′} (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (rc : RConv (storeR w))
    {Ml Ml′ Mr Mr′}
  → n ≤ N → Ml —→ Ml′ → RStep rc Mr Mr′
  → (∀ {s} → s ≤ n → ConB d rc s N → ℰ d s q w δ Ml′ Mr′)
  → ℰ d n q w δ Ml Mr
ℰ-app-steps ≺ {zero} q w rc le sl sr k = ℰ-zero ≺ q w
ℰ-app-steps ≺ {suc n} q w nothing le sl refl k =
  ℰ-stepL ≺ n q w sl (k (n≤1+n n) le)
ℰ-app-steps ≺ {suc n} q w (just c) le sl sr k =
  ℰ-stepL ≺ n q w sl (ℰ-stepR ≺ n q w sr (k (n≤1+n n) le))
ℰ-app-steps ≻ {n} q w nothing le sl refl k =
  ℰ-stepL ≻ n q w sl (k ≤-refl le)
ℰ-app-steps ≻ {zero} q w (just c) le sl sr k = ℰ-zero ≻ q w
ℰ-app-steps ≻ {suc n} q w (just c) le sl sr k =
  ℰ-stepL ≻ (suc n) q w sl (ℰ-stepR ≻ n q w sr (k (n≤1+n n) le))

-- the right side of `⇒⊑★`: a function injected into `★`
funStar-map : ∀ {d n} {Φ : Corr Δ Δ′} {A B} {p : Φ ⊢ A ⊑ ★} {q : Φ ⊢ B ⊑ ★}
    {w} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
  → (∀ {Wr} → Value Wr → funRel d n p q w δ Vl Wr
       → funRel d n p q w δ′ Vl′ Wr)
  → Value Vr → funStar d n p q w δ Vl Vr → funStar d n p q w δ′ Vl′ Vr
funStar-map f (v CT.《 i 》) (inj , r) = inj , f v r
funStar-map f (CT.ƛ N) ()
funStar-map f (CT.Λ v) ()
funStar-map f (CT.$ k) ()
