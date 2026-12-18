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
--     takes no step; `ℰᵍ-unframe≺`, `ℰᵍ-unframe≻` remove an injection
--     around a right value (in `≻` one stage down).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≤′_; ≤′-refl; _∸_;
  s≤s; z≤n)
open import Data.Nat.Properties using (≤′⇒≤; n≤1+n; ≤-refl; ≤-trans; <⇒≤;
  s≤′s)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂; map₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝)
open import CastTerms using (Term; Value; Inert; _《_》; _⟨_⟩;
  renameᵗᵐ; $; blame)
open import Reduction using ([]; ↠-refl; ↠-step)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (none; more)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import Primitives using (κℕ)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.PrecisionSubst using (PSub; σl; σr; σ↔; σo; σrv;
  substᵖ; ∀⊑ᴸ★⊥)
open import proof.LR.Monotone using (𝒱≤-cast; Gᵇ→Gᵇ≤; Gᵇ≤→Gᵇ;
  funRel-down; allPair-down; injFun-rename; injAll-rename)
open import proof.LR.Expression using (MFrame; mplug; renameMFrame;
  mframe-steps; mframe-↠; tickR)
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; SubI; sl≡; sr≡;
  sonly; spair; SubI-↑; 𝒱-subst; 𝒱-XY; 𝒱-X★; ℰᵍ-map⁺)
open import proof.LR.CastLemma using (𝒱-at)

open import proof.LR.GroundAgree using (shapeOf; shape-in; down≡sf;
  down≡sa; nv-sv; deadShape; sf; sa)

private
  variable
    Δ Δ′ : TyCtx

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

-- `≺`: a right value under a cast that is a value takes no step
ℰᵍ-unframe≺ : ∀ n w {VR VR′ : VRel n w} {Ml} {U : Term (storeR w)}
    {μ : Env∼ (storeR w)} {A B} {c : μ ⊢ A ⇝ B}
  → Value (U ⟨ c ⟩)
  → (∀ {n′} (le : n′ ≤′ n) w′ (e : w′ ⊒ w) Vl V {μ′ : Env∼ (storeR w′)}
       {A′ B′} (c′ : μ′ ⊢ A′ ⇝ B′) → Value (V ⟨ c′ ⟩)
       → VR le w′ e Vl (V ⟨ c′ ⟩) → VR′ le w′ e Vl V)
  → ℰᵍ ≺ n w VR Ml (U ⟨ c ⟩) → ℰᵍ ≺ n w VR′ Ml U
ℰᵍ-unframe≺ n w vc f (inj₁ r) = inj₁ r
ℰᵍ-unframe≺ n w vc f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-unframe≺ n w {c = c} vc@(vu 《 i 》) f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      ↠-refl , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , _ , [] , _ , eq , sl ,
    ↠-refl , vl , vu , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le _ _ Vl _ c vc v))
ℰᵍ-unframe≺ n w vc f
    (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq , sl ,
      ↠-step s ss , vl , vr , a))) =
  ⊥-elim (value-no-step vc s)

-- `≻`: the same, and the right's untag (not taken here) is counted, so
-- the relation is read one stage down
ℰᵍ-unframe≻ : ∀ s w {VR : VRel (suc s) w} {VR′ : VRel s w} {Ml}
    {U : Term (storeR w)} {μ : Env∼ (storeR w)} {A B} {c : μ ⊢ A ⇝ B}
  → Value (U ⟨ c ⟩)
  → (∀ (le : suc s ≤′ suc s) w′ (e : w′ ⊒ w) Vl V
       {μ′ : Env∼ (storeR w′)} {A′ B′} (c′ : μ′ ⊢ A′ ⇝ B′)
       → Value (V ⟨ c′ ⟩) → VR le w′ e Vl (V ⟨ c′ ⟩)
       → VR′ ≤′-refl w′ e Vl V)
  → ℰᵍ ≻ (suc s) w VR Ml (U ⟨ c ⟩) → ℰᵍ ≻ s w VR′ Ml U
ℰᵍ-unframe≻ s w vc f (inj₁ (Δ″ , χs , N , more st ss)) =
  ⊥-elim (value-no-step vc st)
ℰᵍ-unframe≻ s w vc f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-unframe≻ s w {c = c} vc@(vu 《 i 》) f
    (inj₂ (inj₂ (zero , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , refl ,
      sl , none , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , v))) =
  inj₂ (inj₂ (zero , s , ≤′-refl , ΔL′ , χsL , Vl , _ , [] , _ , refl , sl ,
    none , vl , vu , Δ₁ , p₁ , ρ , st , tags , ok , f le _ _ Vl _ c vc v))
ℰᵍ-unframe≻ s w vc f
    (inj₂ (inj₂ (suc k , n′ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr , eq ,
      sl , more st ss , vl , vr , a))) =
  ⊥-elim (value-no-step vc st)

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

dpI : ∀ {Ψ : Corr Δ Δ′} d N {w} {T T′} (l : Entry (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → SubI (deadPairˢ {Ψ = Ψ}) d N w (extOnlyI T l δ) (extPairI T T′ l δ)
sl≡ (dpI d N l δ) zero = refl
sl≡ (dpI d N l δ) (suc X) = refl
sr≡ (dpI d N l δ) Y = refl
sonly (dpI d N {T = T} {T′} l δ) (only-dead x) e pos lt =
  𝒱-X★ d _ (only-pair x) _ {δ = extPairI T T′ l δ ↑ᴵ e}
spair (dpI d N {T = T} {T′} l δ) (↔-dead x) e lt =
  𝒱-XY d _ (↔-pair x) _ {δ = extPairI T T′ l δ ↑ᴵ e}

-- the two bodies relate the same values, at positive stages
dp⇔ : ∀ d {m} {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) {w} {T T′}
    (l : Entry (ΔL w) (ΔR w)) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {w″}
    (e′ : w″ ⊒ w) → 0 < m → ∀ {V V′}
  → 𝒱 d m q w″ (extOnlyI T l δ ↑ᴵ e′) V V′
    ⇔ 𝒱 d m (dp q) w″ (extPairI T T′ l δ ↑ᴵ e′) V V′
dp⇔ d {m} {A = A} q l δ e′ pos =
  iff (λ r → 𝒱-at d m (substᵗ-id A) refl (substᵖ deadPairˢ q) (dp q) _
               (to h′ r))
      (λ r → from h′ (𝒱-at d m (sym (substᵗ-id A)) refl (dp q)
               (substᵖ deadPairˢ q) _ r))
  where h′ = 𝒱-subst d m deadPairˢ q _ (SubI-↑ (dpI d (suc m) l δ) e′) pos
               ≤-refl

pairToDead : ∀ d n {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V W}
  → allPair d n (dp q) w δ V W → allDead d n q w δ V W
pairToDead d n q w {δ} f e le np =
  map₂ (ℰᵍ-map⁺ d _ _
    (λ le′ pos w″ e′ V V′ r →
      𝒱≤-cast d ≤′-refl (≤′-trans le′ le) q w″
        (from (dp⇔ d q (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np) e′ pos)
          (𝒱≤-cast d (≤′-trans le′ le) ≤′-refl (dp q) w″ r)))
    ) (f e le np)

deadToPair : ∀ d n {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V W}
  → allDead d n q w δ V W → allPair d n (dp q) w δ V W
deadToPair d n q w {δ} f e le np =
  map₂ (ℰᵍ-map⁺ d _ _
    (λ le′ pos w″ e′ V V′ r →
      𝒱≤-cast d ≤′-refl (≤′-trans le′ le) (dp q) w″
        (to (dp⇔ d q (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np) e′ pos)
          (𝒱≤-cast d (≤′-trans le′ le) ≤′-refl q w″ r)))
    ) (f e le np)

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

-- the interpretation of a left-only clause's body
δO : ∀ {Δ Δ′} {w w′} (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e : w′ ⊒ w)
    (no : NewOnly w′)
  → Interp (suc Δ) Δ′ (suc (ΔL w′)) (ΔR w′)
δO δ e no = extOnlyI (＇ zero) (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no)

------------------------------------------------------------------------
-- (I1), (I2): the right's injection
------------------------------------------------------------------------

mutual
  -- `≺`: the same stage
  inj≺ : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
    → ∀ m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Inert c → IsInjK k c
    → 𝒱 ≺ m q′ w δ V W → 𝒱 ≺ m q w δ V (W ⟨ c ⟩)
  inj≺ l-fun m w ic jc r = jc , r
  inj≺ (l-dead q) m w ic jc r = jc , pairToDead ≺ m q w r
  inj≺ l-bot m w ic jc ()
  inj≺ (l-all {k = kf} L) m w ic jc r =
    injOfK L jc , allInj≺ L m w ic jc r
  inj≺ (l-all {k = ka} L) m w ic jc r =
    injOfK L jc , allInj≺ L m w ic jc r

  allInj≺ : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
    → Lift k q q′
    → ∀ m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Inert c → IsInjK k c
    → allOnly ≺ m q′ w δ V W → allOnly ≺ m q w δ V (W ⟨ c ⟩)
  allInj≺ {k = k} {q = q} {q′} L m w {δ} {c = c} ic jc f {w′} e le no =
    map₂ (ℰᵍ-frameR ≺ _ _
      {VR = λ le′ w″ e′ → 𝒱≤ ≺ (≤′-trans le′ le) q′ w″ (δO δ e no ↑ᴵ e′)}
      {VR′ = λ le′ w″ e′ → 𝒱≤ ≺ (≤′-trans le′ le) q w″ (δO δ e no ↑ᴵ e′)}
      (just (cast (renameᵐ⇝ (ρS e) c)))
      (λ le′ w″ e′ Vl Vr vr a →
        (vr 《 icr e′ 》) ,
        𝒱≤-cast ≺ ≤′-refl (≤′-trans le′ le) q w″
          (inj≺ L _ w″ (icr e′)
            (isInjRen k (ρS e′) (isInjRen k (ρS e) jc))
            (𝒱≤-cast ≺ (≤′-trans le′ le) ≤′-refl q′ w″ a))))
      (f e le no)
    where
    icr : ∀ {t w″} (e′ : w″ ⊒ onlyW w′ no t)
      → Inert (renameᵐ⇝ (ρS e′) (renameᵐ⇝ (ρS e) c))
    icr e′ = inertRen (ρS e′) (inertRen (ρS e) ic)

mutual
  -- `≻`, at a body: the lifted body at stage i + 1, the body read by
  -- `Gᵇ` at i + 1
  injGb : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
    → ∀ i w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    → ∀ {μ : Env∼ (storeR w)} {A₀ B₀} {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Inert c → IsInjK k c
    → 𝒱 ≻ (suc i) q′ w δ V W → Gᵇ ≻ (suc i) q w δ V (W ⟨ c ⟩)
  injGb (l-fun {q₁ = q₁} {q₂}) i w ic jc r =
    jc , funRel-down ≻ (n≤1+n i) q₁ q₂ w r
  injGb (l-dead q) i w ic jc r =
    jc , pairToDead ≻ i q w (allPair-down ≻ (n≤1+n i) (dp q) w r)
  injGb l-bot i w ic jc ()
  injGb (l-all {k = kf} L) i w ic jc r =
    injOfK L jc , allInjG L i w ic jc r
  injGb (l-all {k = ka} L) i w ic jc r =
    injOfK L jc , allInjG L i w ic jc r

  allInjG : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
    → Lift k q q′
    → ∀ i w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    → ∀ {μ : Env∼ (storeR w)} {A₀ B₀} {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Inert c → IsInjK k c
    → allOnly ≻ (suc i) q′ w δ V W
    → allOnlyG ≻ (suc i) q w δ V (W ⟨ c ⟩)
  allInjG {k = k} {q = q} {q′} L i w {δ} {c = c} ic jc f {w′} e {n′} lq
      no =
    map₂ (ℰᵍ-frameR ≻ n′ _ {VR = VR₁ _}
      {VR′ = λ le′ w″ e′ → Gᵇ≤ ≻ (≤′-trans le′ lq) q w″ (δO δ e no ↑ᴵ e′)}
      (just (cast (renameᵐ⇝ (ρS e) c)))
      (λ le′ w″ e′ Vl Vr vr a → (vr 《 icr e′ 》) , body le′ w″ e′ a))
      (f e lq no)
    where
    icr : ∀ {t w″} (e′ : w″ ⊒ onlyW w′ no t)
      → Inert (renameᵐ⇝ (ρS e′) (renameᵐ⇝ (ρS e) c))
    icr e′ = inertRen (ρS e′) (inertRen (ρS e) ic)

    VR₁ : ∀ t → VRel n′ (onlyW w′ no t)
    VR₁ t le′ w″ e′ = 𝒱≤ ≻ (≤′-trans le′ lq) q′ w″ (δO δ e no ↑ᴵ e′)

    body : ∀ {t m} (le′ : m ≤′ n′) w″ (e′ : w″ ⊒ onlyW w′ no t) {Vl Vr}
      → VR₁ t le′ w″ e′ Vl Vr
      → Gᵇ≤ ≻ (≤′-trans le′ lq) q w″ (δO δ e no ↑ᴵ e′) Vl
          (Vr ⟨ renameᵐ⇝ (ρS e′) (renameᵐ⇝ (ρS e) c) ⟩)
    body {m = zero} le′ w″ e′ a = Gᵇ→Gᵇ≤ ≻ (≤′-trans le′ lq) q w″ tt
    body {m = suc i′} le′ w″ e′ a =
      Gᵇ→Gᵇ≤ ≻ (≤′-trans le′ lq) q w″
        (injGb L i′ w″ (icr e′)
          (isInjRen k (ρS e′) (isInjRen k (ρS e) jc))
          (𝒱≤-cast ≻ (≤′-trans le′ lq) ≤′-refl q′ w″ a))

-- (I1), (I2) at the target: the lifted derivation's relation, the
-- right injected, at the same stage
injTop : ∀ {Φ : Corr Δ Δ′} {B} {k} {r : Φ ⊢ B ⊑ ★} {r′} → Lift k r r′
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Inert c → IsInjK k c
  → 𝒱 d n r′ w δ V W → 𝒱 d n r w δ V (W ⟨ c ⟩)
injTop L ≺ n w ic jc a = inj≺ L n w ic jc a
injTop l-fun ≻ zero w ic jc a = tt
injTop (l-dead q) ≻ zero w ic jc a = tt
injTop l-bot ≻ n w ic jc ()
injTop (l-all L) ≻ zero w ic jc a = tt
injTop L@l-fun ≻ (suc j) w ic jc a = injGb L j w ic jc a
injTop L@(l-dead q) ≻ (suc j) w ic jc a = injGb L j w ic jc a
injTop L@(l-all L′) ≻ (suc j) w ic jc a = injGb L j w ic jc a

------------------------------------------------------------------------
-- The converses: the right's projection
------------------------------------------------------------------------

mutual
  proj≺ : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
    → ∀ m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Value (W ⟨ c ⟩) → 𝒱 ≺ m q w δ V (W ⟨ c ⟩) → 𝒱 ≺ m q′ w δ V W
  proj≺ l-fun m w vc r = proj₂ r
  proj≺ (l-dead q) m w vc r = deadToPair ≺ m q w (proj₂ r)
  proj≺ l-bot m w vc ()
  proj≺ (l-all {k = kf} L) m w vc r = allProj≺ L m w vc (proj₂ r)
  proj≺ (l-all {k = ka} L) m w vc r = allProj≺ L m w vc (proj₂ r)

  allProj≺ : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
    → Lift k q q′
    → ∀ m w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Value (W ⟨ c ⟩)
    → allOnly ≺ m q w δ V (W ⟨ c ⟩) → allOnly ≺ m q′ w δ V W
  allProj≺ {q = q} {q′} L m w {δ} vc f {w′} e le no =
    map₂ (ℰᵍ-unframe≺ _ _
      {VR = λ le′ w″ e′ → 𝒱≤ ≺ (≤′-trans le′ le) q w″ (δO δ e no ↑ᴵ e′)}
      {VR′ = λ le′ w″ e′ → 𝒱≤ ≺ (≤′-trans le′ le) q′ w″ (δO δ e no ↑ᴵ e′)}
      (renameᵗᵐ-preserves-Value (ρS e) vc)
      (λ le′ w″ e′ Vl V c′ vc′ a →
        𝒱≤-cast ≺ ≤′-refl (≤′-trans le′ le) q′ w″
          (proj≺ L _ w″ vc′ (𝒱≤-cast ≺ (≤′-trans le′ le) ≤′-refl q w″ a))))
      (f e le no)

mutual
  -- `≻`: the body at stage s + 1 read by `Gᵇ`, the lifted one at s
  projGb : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : Φ ⊢ B ⊑ ★} {q′} → Lift k q q′
    → ∀ s w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Value (W ⟨ c ⟩) → Gᵇ ≻ (suc s) q w δ V (W ⟨ c ⟩) → 𝒱 ≻ s q′ w δ V W
  projGb l-fun s w vc r = proj₂ r
  projGb (l-dead q) s w vc r = deadToPair ≻ s q w (proj₂ r)
  projGb l-bot s w vc ()
  projGb (l-all {k = kf} L) s w vc r = allProjG L s w vc (proj₂ r)
  projGb (l-all {k = ka} L) s w vc r = allProjG L s w vc (proj₂ r)

  allProjG : ∀ {Φ : Corr Δ Δ′} {B} {k} {q : only Φ ⊢ B ⊑ ★} {q′}
    → Lift k q q′
    → ∀ s w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
      {c : μ ⊢ A₀ ⇝ B₀} {V W}
    → Value (W ⟨ c ⟩)
    → allOnlyG ≻ (suc s) q w δ V (W ⟨ c ⟩) → allOnly ≻ s q′ w δ V W
  allProjG {q = q} {q′} L s w {δ} vc f {w′} e {n′} le no =
    map₂ (ℰᵍ-unframe≻ n′ _
      {VR = λ le′ w″ e′ → Gᵇ≤ ≻ (≤′-trans le′ (s≤′s le)) q w″
        (δO δ e no ↑ᴵ e′)}
      {VR′ = λ le′ w″ e′ → 𝒱≤ ≻ (≤′-trans le′ le) q′ w″ (δO δ e no ↑ᴵ e′)}
      (renameᵗᵐ-preserves-Value (ρS e) vc)
      (λ le₁ w″ e′ Vl V c′ vc′ a →
        𝒱≤-cast ≻ ≤′-refl (≤′-trans ≤′-refl le) q′ w″
          (projGb L n′ w″ vc′
            (Gᵇ≤→Gᵇ ≻ (≤′-trans le₁ (s≤′s le)) q w″ a))))
      (f e (s≤′s le) no)

-- at the target: one stage down in `≻`
projTop : ∀ {Φ : Corr Δ Δ′} {B} {k} {r : Φ ⊢ B ⊑ ★} {r′} → Lift k r r′
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (storeR w)} {A₀ B₀}
    {c : μ ⊢ A₀ ⇝ B₀} {V W}
  → Value (W ⟨ c ⟩) → 𝒱 d (tickR d n) r w δ V (W ⟨ c ⟩)
  → 𝒱 d n r′ w δ V W
projTop L ≺ n w vc a = proj≺ L n w vc a
projTop L@l-fun ≻ n w vc a = projGb L n w vc a
projTop L@(l-dead q) ≻ n w vc a = projGb L n w vc a
projTop l-bot ≻ n w vc ()
projTop L@(l-all L′) ≻ n w vc a = projGb L n w vc a
