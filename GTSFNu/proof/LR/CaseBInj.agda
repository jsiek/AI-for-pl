module proof.LR.CaseBInj where

-- File Charter:
--   * The right's injection and projection at a target `∀` into `★`
--     (notes/logrel-dgg.md, "Two-sided rows", (I1) and (I2)): a left
--     type `B` below `★` whose shape is a function's or `∀★`'s is also
--     below the ground (`Lift`): `⇒⊑★` lifts to `⇒⊑⇒`, a dead `∀⊑★`
--     to the pair clause at the same body read with the variable paired
--     (`dp`; `∀⊑★ ★⊑★` to `∀⊑∀ ★⊑★`), `bot⊑★` to `bot-elim`, and a
--     left-only `∀⊑` to `∀⊑` at the lifted body.
--   * (I1) `injTop`: the value relation at the lifted derivation gives
--     the relation at the original one with the right value injected,
--     at the same stage (the right's `ground` step is counted before).
--   * The converse `projTop`: from the original relation at a stage one
--     higher in `≻` (the right's untag is counted), the relation at the
--     lifted derivation without the injection.
--   * (I2) `pairToDead`, `deadToPair`: the pair clause at a body that
--     pairs the variable is the dead clause at the same body, by the
--     substitution lemma at the substitution `dead → pair` (`deadPairˢ`;
--     a dead variable occurs nowhere, so its leaf is never read).
--   * Expression plumbing: `ℰᵍ-frameR` wraps the right with a frame that
--     takes no step; `ℰᵍ-unframe` removes an injection around a right
--     value.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤′_; suc; zero; _≤_)
open import Data.Product using (_,_; _×_; map₂; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; _≡_; trans;
  subst)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝)
open import CastTerms using (Inert; Term; Value; _⟨_⟩; _《_》; $; blame)
open import Reduction using ([]; ↠-refl; ↠-step)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import Data.Unit using (tt)
open import Primitives using (κℕ)
open import proof.LR.Precision
open import proof.LR.StoreSteps using (more)
open import proof.LR.Steps using (more; none)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.PrecisionSubst using (substᵖ; PSub; σl; σr; σ↔; σo; σrv;
  ∀⊑ᴸ★⊥)
open import proof.LR.InterpProps using (𝒱-XY; 𝒱-X★)
open import proof.LR.Expression using (MFrame; mframe-steps; mframe-↠; mplug;
  renameMFrame)
open import proof.LR.Iff using (from; iff; to; _⇔_)
open import proof.LR.SubstLemma using (SubI; SubI-↑; sonly; spair; sr≡;
  𝒱-subst)
open import proof.LR.CastLemma using (𝒱-at)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses
open import proof.LR.Monotone using (injFun-rename; injAll-rename)
open import proof.LR.GroundAgree using (shapeOf; shape-in; down≡sf; down≡sa;
  nv-sv; deadShape; sf; sa)

private
  variable
    Δ Δ′ : TyCtx

-- an injection that is a value stays one under renaming
inertOf : ∀ {Θ} {V : Term Θ} {μ : Env∼ Θ} {A B} {c : μ ⊢ A ⇝ B}
  → Value (V ⟨ c ⟩) → Inert c
inertOf (v 《 i 》) = i

inertRen : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {μ : Env∼ Θ} {A B} {c : μ ⊢ A ⇝ B}
  → Inert c → Inert (renameᵐ⇝ ρ c)
inertRen ρ i = inertOf (renameᵗᵐ-preserves-Value ρ (($ (κℕ 0)) 《 i 》))

------------------------------------------------------------------------
-- (I2): a dead variable read as paired
------------------------------------------------------------------------

deadPairˢ : ∀ {Ψ : Corr Δ Δ′} → PSub (dead Ψ) (pair Ψ)
σl deadPairˢ X = ＇ X
σr deadPairˢ Y = ＇ suc Y
σ↔ deadPairˢ (↔-dead x) = X⊑Y (↔-pair x)
σo deadPairˢ (only-dead x) = X⊑★ (only-pair x)
σrv deadPairˢ (rv-dead y) = _ , refl , rv-pair y

-- the body of a dead `∀` below `★`, its variable paired with `∀★`'s
dp : ∀ {Ψ : Corr Δ Δ′} {A} → dead Ψ ⊢ A ⊑ ★ → pair Ψ ⊢ A ⊑ ★
dp {A = A} q = subst (λ C → _ ⊢ C ⊑ ★) (substᵗ-id A) (substᵖ deadPairˢ q)

------------------------------------------------------------------------
-- Lifting a left type below `★` to the ground of its shape
------------------------------------------------------------------------

data Kind : Set where
  kf ka : Kind

gTy : Kind → Ty Δ
gTy kf = ★ ⇒ ★
gTy ka = `∀ ★

IsInjK : ∀ {Θ} {μ : Env∼ Θ} {A B : Ty Θ} → Kind → μ ⊢ A ⇝ B → Set
IsInjK kf c = IsInj⇒ c
IsInjK ka c = IsInj∀ c

injK : ∀ {Θ} → Kind → Term Θ → Set
injK kf V = injFun V
injK ka V = injAll V

isInjRen : ∀ {Θ Θ′} k (ρ : Θ ↪ᵗ Θ′) {μ : Env∼ Θ} {A B : Ty Θ}
    {c : μ ⊢ A ⇝ B} → IsInjK k c → IsInjK k (renameᵐ⇝ ρ c)
isInjRen kf ρ {c = c} i = injFun-rename ρ {V = blame ⟨ c ⟩} i
isInjRen ka ρ {c = c} i = injAll-rename ρ {V = blame ⟨ c ⟩} i

data Lift : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {B} (k : Kind)
    → Φ ⊢ B ⊑ ★ → Φ ⊢ B ⊑ gTy k → Set where
  l-fun : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {q₁ : Φ ⊢ A ⊑ ★}
      {q₂ : Φ ⊢ B ⊑ ★}
    → Lift kf (⇒⊑★ q₁ q₂) (⇒⊑⇒ q₁ q₂)
  l-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} (q : dead Φ ⊢ A ⊑ ★)
    → Lift ka (∀⊑★ q) (∀⊑∀ (dp q))
  l-bot : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → Lift {Φ = Φ} ka bot⊑★ bot-elim
  l-all : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} {k} {a : NonVar A}
      {z : zero ∈ᵗ A} {q : only Φ ⊢ A ⊑ ★} {q′ : only Φ ⊢ A ⊑ gTy k}
    → Lift k q q′ → Lift k (∀⊑ a z q) (∀⊑ a z q′)

lift⇒ : ∀ {Φ : Corr Δ Δ′} {B} (r : Φ ⊢ B ⊑ ★) → shapeOf B ≡ sf
  → Σ[ r′ ∈ Φ ⊢ B ⊑ ★ ⇒ ★ ] Lift kf r r′
lift⇒ ★⊑★ ()
lift⇒ (⇒⊑★ p q) eq = ⇒⊑⇒ p q , l-fun
lift⇒ ι⊑★ ()
lift⇒ (X⊑★ o) ()
lift⇒ {B = `∀ A} (∀⊑ a z p) eq
    with lift⇒ p (down≡sf (shapeOf A) (trans (sym (shape-in z)) eq))
lift⇒ {B = `∀ A} (∀⊑ a z p) eq | p′ , L = ∀⊑ a z p′ , l-all L
lift⇒ (∀⊑★ p) eq with trans (sym (deadShape p)) eq
lift⇒ (∀⊑★ p) eq | ()
lift⇒ (∀⊑ᴸ y a z p) eq = ⊥-elim (∀⊑ᴸ★⊥ z p)
lift⇒ bot⊑★ ()

lift∀ : ∀ {Φ : Corr Δ Δ′} {B} (r : Φ ⊢ B ⊑ ★) → shapeOf B ≡ sa
  → Σ[ r′ ∈ Φ ⊢ B ⊑ `∀ ★ ] Lift ka r r′
lift∀ ★⊑★ ()
lift∀ (⇒⊑★ p q) ()
lift∀ ι⊑★ ()
lift∀ (X⊑★ o) ()
lift∀ {B = `∀ A} (∀⊑ a z p) eq
    with lift∀ p
      (down≡sa (shapeOf A) (trans (sym (shape-in z)) eq) (nv-sv a))
lift∀ {B = `∀ A} (∀⊑ a z p) eq | p′ , L = ∀⊑ a z p′ , l-all L
lift∀ (∀⊑★ p) eq = ∀⊑∀ (dp p) , l-dead p
lift∀ (∀⊑ᴸ y a z p) eq = ⊥-elim (∀⊑ᴸ★⊥ z p)
lift∀ bot⊑★ eq = bot-elim , l-bot

-- the prediction of the original derivation, for an injection at the
-- ground
injOfK : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
  → ∀ {Θ} {W : Term Θ} {μ : Env∼ Θ} {A₀ B₀} {c : μ ⊢ A₀ ⇝ B₀}
  → IsInjK k c → injOf q (W ⟨ c ⟩)
injOfK l-fun jc = jc
injOfK (l-dead q) jc = jc
injOfK l-bot jc = tt
injOfK (l-all L) jc = injOfK L jc

-- and its converse, for the body of a left-only `∀` (not `∀X.X`)
injOfA : ∀ {Φ : Corr (suc Δ) Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′}
  → Lift k q q′
  → zero ∈ᵗ B → ∀ {Θ} {V : Term Θ} → injOf q V → injK k V
injOfA l-fun z i = i
injOfA (l-dead q) z i = i
injOfA l-bot (∈-all ()) i
injOfA (l-all {z = z′} L) z i = injOfA L z′ i

------------------------------------------------------------------------
-- The right wrapped, or unwrapped, around a value
------------------------------------------------------------------------

-- the right in a frame that takes no step
ℰᵍ-frameR : ∀ d n w {VR VR′ : VRel n w} (Fr : MFrame (storeR w)) {Ml Mr}
  → (∀ {n′} (le : n′ ≤′ n) w′ (e : w′ ⊒ w) Vl Vr → Value Vr
       → VR le w′ e Vl Vr
       → Value (mplug (renameMFrame (ρS e) Fr) Vr)
         × VR′ le w′ e Vl (mplug (renameMFrame (ρS e) Fr) Vr))
  → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR′ Ml (mplug Fr Mr)
ℰᵍ-frameR ≺ n w Fr f (inj₁ r) = inj₁ r
ℰᵍ-frameR ≺ n w Fr f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-frameR ≺ n w Fr f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ ,
    χsR , Vr , eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , _ , eq , sl ,
    mframe-↠ Fr sr , vl , proj₁ fv , Δ₁ , p₁ , ρ , st , tags , ok ,
    proj₂ fv))
  where fv = f le _ _ Vl Vr vr v
ℰᵍ-frameR ≻ n w Fr f (inj₁ (Δ″ , χs , N , ss)) =
  inj₁ (Δ″ , χs , _ , mframe-steps Fr ss)
ℰᵍ-frameR ≻ n w Fr f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-frameR ≻ n w Fr f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ ,
    χsR , Vr , eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , _ , eq , sl ,
    mframe-steps Fr sr , vl , proj₁ fv , Δ₁ , p₁ , ρ , st , tags , ok ,
    proj₂ fv))
  where fv = f le _ _ Vl Vr vr v

-- a right value under a cast that is a value takes no step
ℰᵍ-unframe : ∀ d n w {VR VR′ : VRel n w} {Ml} {U : Term (storeR w)}
    {μ : Env∼ (storeR w)} {A B} {c : μ ⊢ A ⇝ B}
  → Value (U ⟨ c ⟩)
  → (∀ {n′} (le : n′ ≤′ n) w′ (e : w′ ⊒ w) Vl V {μ′ : Env∼ (storeR w′)}
       {A′ B′} (c′ : μ′ ⊢ A′ ⇝ B′) → Value (V ⟨ c′ ⟩)
       → VR le w′ e Vl (V ⟨ c′ ⟩) → VR′ le w′ e Vl V)
  → ℰᵍ d n w VR Ml (U ⟨ c ⟩) → ℰᵍ d n w VR′ Ml U
ℰᵍ-unframe ≺ n w vc f (inj₁ r) = inj₁ r
ℰᵍ-unframe ≺ n w vc f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-unframe ≺ n w {c = c} vc@(vu 《 i 》) f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      ↠-refl , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , _ , [] , _ , eq , sl ,
    ↠-refl , vl , vu , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le _ _ Vl _ c vc v))
ℰᵍ-unframe ≺ n w vc f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      ↠-step s ss , vl , vr , a))) =
  ⊥-elim (value-no-step vc s)
ℰᵍ-unframe ≻ n w vc f (inj₁ (Δ″ , χs , N , none)) =
  inj₁ (_ , _ , _ , none)
ℰᵍ-unframe ≻ n w vc f (inj₁ (Δ″ , χs , N , more s ss)) =
  ⊥-elim (value-no-step vc s)
ℰᵍ-unframe ≻ n w vc f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-unframe ≻ n w {c = c} vc@(vu 《 i 》) f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      none , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , _ , [] , _ , eq , sl ,
    none , vl , vu , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le _ _ Vl _ c vc v))
ℰᵍ-unframe ≻ n w vc f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      more s ss , vl , vr , a))) =
  ⊥-elim (value-no-step vc s)

dpI : ∀ {Ψ : Corr Δ Δ′} d {w T′} (l : Entry (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → SubI (deadPairˢ {Ψ = Ψ}) d w (extOnlyI l δ) (extPairI l T′ δ)
sr≡ (dpI d l δ) Y = refl
sonly (dpI d {T′ = T′} l δ) (only-dead x) e =
  𝒱-X★ d _ (only-pair x) _ {δ = extPairI l T′ δ ↑ᴵ e}
spair (dpI d {T′ = T′} l δ) (↔-dead x) e =
  𝒱-XY d _ (↔-pair x) _ {δ = extPairI l T′ δ ↑ᴵ e}

-- the two bodies relate the same values
dpA : ∀ d {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) {w} {T′}
    (l : Entry (ΔL w) (ΔR w)) (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → Agrees d w q (extOnlyI l δ) (dp q) (extPairI l T′ δ)
dpA d {A = A} q l δ = agrees λ m e′ →
  let h′ = 𝒱-subst d m deadPairˢ q _ (SubI-↑ (dpI d l δ) e′) in
  iff (λ r → 𝒱-at d m (substᵗ-id A) refl (substᵖ deadPairˢ q) (dp q) _
               (to h′ r))
      (λ r → from h′ (𝒱-at d m (sym (substᵗ-id A)) refl (dp q)
               (substᵖ deadPairˢ q) _ r))

pairToDead : ∀ d n {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V W}
  → allPair d n (dp q) w δ V W → allDead d n q w δ V W
pairToDead d n q w {δ} f = from (dead⇔ d n q w) λ e lt np →
  map₂ (from (ℰ-cong d _ _ (dpA d q (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))))
    (to (pair⇔ d n (dp q) w) f e lt np)

deadToPair : ∀ d n {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V W}
  → allDead d n q w δ V W → allPair d n (dp q) w δ V W
deadToPair d n q w {δ} f = from (pair⇔ d n (dp q) w) λ e lt np →
  map₂ (to (ℰ-cong d _ _ (dpA d q (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))))
    (to (dead⇔ d n q w) f e lt np)

-- the interpretation of a left-only clause's body
δO : ∀ {Δ Δ′} {w w′} (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e : w′ ⊒ w)
    (no : NewOnly w′)
  → Interp (suc Δ) Δ′ (suc (ΔL w′)) (ΔR w′)
δO δ e no = extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no)

------------------------------------------------------------------------
-- (I1), (I2): the right's injection
------------------------------------------------------------------------

-- the lifted derivation's relation, the right injected, at the same
-- stage
injTop : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
  → ∀ d m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Inert c → IsInjK k c
  → 𝒱 d m q′ w δ V W → 𝒱 d m q w δ V (W ⟨ c ⟩)

allInj : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
  → Lift k q q′ → NonVar B → zero ∈ᵗ B
  → ∀ d m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Inert c → IsInjK k c
  → allOnly d m q′ w δ V W → allOnly d m q w δ V (W ⟨ c ⟩)

injTop l-fun d m w ic jc r = jc , r
injTop (l-dead q) d m w ic jc r = jc , pairToDead d m q w r
injTop l-bot d m w ic jc ()
injTop (l-all {k = kf} {a} {z} L) d m w ic jc r =
  injOfK L jc , allInj L a z d m w ic jc r
injTop (l-all {k = ka} {a} {z} L) d m w ic jc r =
  injOfK L jc , allInj L a z d m w ic jc r

allInj {k = k} {q = q} {q′} L a z d m w {δ} {c = c} ic jc f =
  from (only⇔ d m a z q w) λ {w′} e le no →
    map₂ (ℰᵍ-frameR d _ _
      {VR = λ {m} le′ w″ e′ → 𝒱 d m q′ w″ (δO δ e no ↑ᴵ e′)}
      {VR′ = λ {m} le′ w″ e′ → 𝒱 d m q w″ (δO δ e no ↑ᴵ e′)}
      (just (cast (renameᵐ⇝ (ρS e) c)))
      (λ le′ w″ e′ Vl Vr vr r →
        let icr = inertRen (ρS e′) (inertRen (ρS e) ic) in
        (vr 《 icr 》) ,
        injTop L d _ w″ icr (isInjRen k (ρS e′) (isInjRen k (ρS e) jc)) r))
      (to (only⇔ d m a z q′ w) f e le no)

------------------------------------------------------------------------
-- The converses: the right's projection
------------------------------------------------------------------------

projTop : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
  → ∀ d m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Value (W ⟨ c ⟩) → 𝒱 d m q w δ V (W ⟨ c ⟩) → 𝒱 d m q′ w δ V W

allProj : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
  → Lift k q q′ → NonVar B → zero ∈ᵗ B
  → ∀ d m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Value (W ⟨ c ⟩)
  → allOnly d m q w δ V (W ⟨ c ⟩) → allOnly d m q′ w δ V W

projTop l-fun d m w vc r = proj₂ r
projTop (l-dead q) d m w vc r = deadToPair d m q w (proj₂ r)
projTop l-bot d m w vc ()
projTop (l-all {k = kf} {a} {z} L) d m w vc r =
  allProj L a z d m w vc (proj₂ r)
projTop (l-all {k = ka} {a} {z} L) d m w vc r =
  allProj L a z d m w vc (proj₂ r)

allProj {q = q} {q′} L a z d m w {δ} vc f =
  from (only⇔ d m a z q′ w) λ e le no →
    map₂ (ℰᵍ-unframe d _ _
      {VR = λ {m} le′ w″ e′ → 𝒱 d m q w″ (δO δ e no ↑ᴵ e′)}
      {VR′ = λ {m} le′ w″ e′ → 𝒱 d m q′ w″ (δO δ e no ↑ᴵ e′)}
      (renameᵗᵐ-preserves-Value (ρS e) vc)
      (λ le′ w″ e′ Vl V c′ vc′ r → projTop L d _ w″ vc′ r))
      (to (only⇔ d m a z q w) f e le no)
