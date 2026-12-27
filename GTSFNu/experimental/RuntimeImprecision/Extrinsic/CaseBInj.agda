module experimental.RuntimeImprecision.Extrinsic.CaseBInj where

-- File Charter:
--   * `proof.LR.CaseBInj` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just)
open import Data.Nat using (_<_; _≤′_; suc; zero; ≤′-refl)
open import Data.Nat.Properties using (n≤1+n; s≤′s; ≤-refl)
open import Data.Product using (_,_; _×_; map₂; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝)
open import CastTerms using (Inert; Term; Value; _⟨_⟩; _《_》)
open import Reduction using ([]; ↠-refl; ↠-step)
open import proof.LR.Precision
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Desc using (tt)
open import proof.LR.World using (more)
open import proof.LR.Steps using (more; none)
open import proof.LR.Relation using (≤′-trans; ≺; ≻)
open import proof.LR.Frame using (cast)
open import proof.LR.PrecisionSubst using (substᵖ)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (𝒱-XY;
  𝒱-X★)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (Gᵇ→Gᵇ≤;
  Gᵇ≤→Gᵇ; allPair-down; funRel-down; 𝒱≤-cast)
open import proof.LR.Expression using (MFrame; mframe-steps; mframe-↠; mplug;
  renameMFrame; tickR)
open import proof.LR.SubstLemma using (_⇔_; from; iff; to)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (SubI;
  SubI-↑; sonly; spair; sr≡; ℰᵍ-map⁺; 𝒱-subst)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (𝒱-at)
open import proof.LR.CaseBInj using (IsInjK; Lift; deadPairˢ; dp; inertRen;
  injOfK; isInjRen; ka; kf; l-all; l-bot; l-dead; l-fun)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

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

dpI : ∀ {Ψ : Corr Δ Δ′} d N {w T′} (l : Entry (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → SubI (deadPairˢ {Ψ = Ψ}) d N w (extOnlyI l δ) (extPairI l T′ δ)
sr≡ (dpI d N l δ) Y = refl
sonly (dpI d N {T′ = T′} l δ) (only-dead x) e pos lt =
  𝒱-X★ d _ (only-pair x) _ {δ = extPairI l T′ δ ↑ᴵ e}
spair (dpI d N {T′ = T′} l δ) (↔-dead x) e lt =
  𝒱-XY d _ (↔-pair x) _ {δ = extPairI l T′ δ ↑ᴵ e}

-- the two bodies relate the same values, at positive stages
dp⇔ : ∀ d {m} {Ψ : Corr Δ Δ′} {A} (q : dead Ψ ⊢ A ⊑ ★) {w} {T′}
    (l : Entry (ΔL w) (ΔR w)) (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {w″}
    (e′ : w″ ⊒ w) → 0 < m → ∀ {V V′}
  → 𝒱 d m q w″ (extOnlyI l δ ↑ᴵ e′) V V′
    ⇔ 𝒱 d m (dp q) w″ (extPairI l T′ δ ↑ᴵ e′) V V′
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

-- the interpretation of a left-only clause's body
δO : ∀ {Δ Δ′} {w w′} (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e : w′ ⊒ w)
    (no : NewOnly w′)
  → Interp (suc Δ) Δ′ (suc (ΔL w′)) (ΔR w′)
δO δ e no = extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no)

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
    icr : ∀ {t w″} (e′ : w″ ⊒ leftW w′ t)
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
    icr : ∀ {t w″} (e′ : w″ ⊒ leftW w′ t)
      → Inert (renameᵐ⇝ (ρS e′) (renameᵐ⇝ (ρS e) c))
    icr e′ = inertRen (ρS e′) (inertRen (ρS e) ic)

    VR₁ : ∀ t → VRel n′ (leftW w′ t)
    VR₁ t le′ w″ e′ = 𝒱≤ ≻ (≤′-trans le′ lq) q′ w″ (δO δ e no ↑ᴵ e′)

    body : ∀ {t m} (le′ : m ≤′ n′) w″ (e′ : w″ ⊒ leftW w′ t) {Vl Vr}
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
