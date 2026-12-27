module experimental.RuntimeImprecision.Extrinsic.CaseBInj where

-- File Charter:
--   * `proof.LR.CaseBInj` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_≤′_; suc; zero)
open import Data.Product using (_,_; _×_; map₂; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝)
open import CastTerms using (Inert; Term; Value; _⟨_⟩; _《_》)
open import Reduction using ([]; ↠-refl; ↠-step)
open import proof.LR.Precision
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.World using (more)
open import proof.LR.Steps using (more; none)
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Frame using (cast)
open import proof.LR.PrecisionSubst using (substᵖ)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (𝒱-XY;
  𝒱-X★)
open import proof.LR.Expression using (MFrame; mframe-steps; mframe-↠; mplug;
  renameMFrame)
open import proof.LR.SubstLemma using (from; iff; to)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (SubI;
  SubI-↑; sonly; spair; sr≡; 𝒱-subst)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (𝒱-at)
open import proof.LR.CaseBInj using (IsInjK; Lift; deadPairˢ; dp; inertRen;
  injOfK; isInjRen; ka; kf; l-all; l-bot; l-dead; l-fun)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Clauses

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
