module experimental.RuntimeImprecision.Extrinsic.CastCases3 where

-- File Charter:
--   * `proof.LR.CastCases3` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Fin using ()
  renaming (zero to fzero; suc to fsuc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; _≤′_; suc; zero; ℕ; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n; ≤-trans)
open import Data.Product using (_,_; map₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; subst; sym)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import CastTerms using ($; Term; Value; _⟨_⟩; _《_》; all; blame; fun; inj;
  seal; ƛ_; Λ_; νᵥ)
open import Coercion using (⌈_⌉; ⌈_⌉ˢ)
import Coercion as C
open import Reduction using (_—→_; expand; ground; tag-untag; tag-untag-bad)
open import proof.LR.Precision
open import proof.TypeSafety.Progress using (from-ground; other; same;
  to-ground)
open import proof.LR.CastLemma using (castˢ)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCaseL; CastHyp; CastHyp-↑; VarI; eL; sL; srcI; starFree; varW; σL; σR)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (Dir; ≤′-trans; ≺; ≻)
open import proof.LR.Frame using (Frame; cast; plug; renameFrame)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  ℰᵍ-map; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (
  allDeadStar-down; funRel-down; 𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-stepL; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  ℰ-stepL≤)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import experimental.RuntimeImprecision.Extrinsic.CastCases using (
  ℰ-blameStep)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CastCases3 using (collapse!ι; collapse!⇒; collapse!∀;
  collapse？ι; collapse？⇒; collapse？∀)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

------------------------------------------------------------------------
-- `★` does not read the correspondence or the interpretation
------------------------------------------------------------------------

★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} w
    {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    {V V′}
  → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ → 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
★-at ≺ k w r = r
★-at ≻ zero w r = r
★-at ≻ (suc k) w r = r

★≤-at : ∀ d {m k} (le : m ≤′ k) {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱≤ d le (★⊑★ {Φ = Φ₁}) w δ₁ V V′
  → 𝒱≤ d le (★⊑★ {Φ = Φ₂}) w δ₂ V V′
★≤-at d ≤′-refl w r = ★-at d _ w r
★≤-at d (≤′-step le) w r = ★≤-at d le w r

module _ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} where

  -- functions from `★` to `★`
  fun★-at : ∀ d n w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V W}
    → funRel d n (★⊑★ {Φ = Φ₁}) ★⊑★ w δ₁ V W
    → funRel d n (★⊑★ {Φ = Φ₂}) ★⊑★ w δ₂ V W
  fun★-at d n w f e le Wl Wr wl wr a t =
    ℰᵍ-map d _ _ (λ le′ w″ e′ V V′ → ★≤-at d (≤′-trans le′ le) w″)
      (f e le Wl Wr wl wr (★≤-at d le _ a) t)

  -- `∀X.★` with X dead, against an injection at `∀★`
  all★-at : ∀ d n w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V W}
    → Value W
    → allDeadStar d n (★⊑★ {Φ = dead Φ₁}) w δ₁ V W
    → allDeadStar d n (★⊑★ {Φ = dead Φ₂}) w δ₂ V W
  all★-at d n w (wr 《 i 》) (ij , f) =
    ij , λ e le c →
      map₂ (ℰᵍ-map d _ _ (λ le′ w″ e′ V V′ → ★≤-at d (≤′-trans le′ le) w″))
        (f e le c)
  all★-at d n w (ƛ N) ()
  all★-at d n w (Λ v) ()
  all★-at d n w ($ κ) ()

------------------------------------------------------------------------
-- Injections
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- at a base type
  injι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {ι}
      {W Vr}
    → 𝒱 d k (ι⊑★ {Φ = Φ} {ι = ι}) w δ W Vr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (idᵍ {μ = μ} (‵ ι))
               ⦃ Ans = nonstar-ι ⦄ ⌉ ⟩) Vr
  injι ≺ k w r = r
  injι ≻ zero w r = r
  injι ≻ (suc k) w r = r

  -- at `★ ⇒ ★`
  inj⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {W Vr}
    → Value Vr → 𝒱 d k (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ W Vr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (idᵍ {μ = μ} ★⇒★)
               ⦃ Ans = nonstar-⇒ ⦄ ⌉ ⟩) Vr
  inj⇒ ≺ zero w vr r = tt
  inj⇒ ≺ (suc k) w (wr 《 i 》) (ij , f) =
    ij , fun★-at ≺ k w (funRel-down ≺ (n≤1+n k) ★⊑★ ★⊑★ w f)
  inj⇒ ≺ (suc k) w (ƛ N) ()
  inj⇒ ≺ (suc k) w (Λ v) ()
  inj⇒ ≺ (suc k) w ($ κ) ()
  inj⇒ ≻ zero w vr r = r
  inj⇒ ≻ (suc k) w (wr 《 i 》) (ij , f) = ij , fun★-at ≻ k w f
  inj⇒ ≻ (suc k) w (ƛ N) ()
  inj⇒ ≻ (suc k) w (Λ v) ()
  inj⇒ ≻ (suc k) w ($ κ) ()

  -- at `∀★`
  inj∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {W Vr}
    → Value Vr → 𝒱 d k (∀⊑★ (★⊑★ {Φ = dead Φ})) w δ W Vr
    → 𝒱 d k (★⊑★ {Φ = Φ}) w δ
        (W ⟨ ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (idᵍ {μ = μ} ∀★)
               ⦃ Ans = nonstar-∀ ⦄ ⌉ ⟩) Vr
  inj∀ ≺ zero w vr r = tt
  inj∀ ≺ (suc k) w vr r =
    all★-at ≺ k w vr (allDeadStar-down ≺ (n≤1+n k) ★⊑★ w r)
  inj∀ ≻ zero w vr r = r
  inj∀ ≻ (suc k) w vr r = all★-at ≻ k w vr r

------------------------------------------------------------------------
-- A left `!` alone
------------------------------------------------------------------------

-- the left takes its `ground` step; the cast into the ground is
-- related by `ih`, and its result injected by `K`
groundStep : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {G} (q : Φ ⊢ G ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (F : Frame (ΔL w)) {Ml M Mr}
  → Ml —→ plug F M
  → (∀ {s} → s ≤ n → ℰ d s q w δ M Mr)
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ n → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ ↑ᴵ e) Ql Qr
       → ℰ d k (★⊑★ {Φ = Φ}) w′ (δ ↑ᴵ e) (plug (renameFrame (ρL e) F) Ql)
           Qr)
  → ℰ d n (★⊑★ {Φ = Φ}) w δ Ml Mr
groundStep d n q w F sl ih K =
  ℰ-stepL≤ d n ★⊑★ w sl (λ {s} s≤ →
    ℰ-bind₂ d s q ★⊑★ w (just F) nothing (ih s≤)
      (λ e k≤ ql qr r → K e (≤-trans k≤ s≤) ql qr r))

case!L : ∀ {Δ} {ν : Env∼ Δ} {A G : Ty Δ}
    ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : ν ⊢ G ∼★ ⦄ (c : ν ⊢ A ∼ G)
    ⦃ Ans : NonStar A ⦄
  → CastCaseL c → CastCaseL (c !)
-- a ground variable: the base case
case!L ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ (id (＇ _)) ih d n (X⊑★ o)
    ★⊑★ w {δ} h pC vl vr (t , a) =
  VarI.toO (varW h) o eq to★-dynamic n vl vr a
case!L ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ (id (＇ _)) ih d n (X⊑★ o)
    ★⊑★ w {δ} h pC vl vr (t , a) =
  VarI.toO (varW h) o eq to★-cross n vl vr a
case!L ⦃ Gᵍ = ＇ X ⦄ (？ c) ⦃ Ans = () ⦄ ih
case!L ⦃ Gᵍ = ＇ X ⦄ c@((inst c₀) B≢★) ⦃ Ans = Ans ⦄ ih =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)
-- a base type
case!L ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n p ★⊑★ w {δ} h pC vl vr hyp
    with to-ground (‵ ι) c
case!L ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ .(id (‵ ι)) ih d n p ★⊑★ w {δ}
    h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) vr
    (★-at d n w (injι d n w
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p ι⊑★) a)))
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty ‵ ι
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!ι (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n ι⊑★ w
    (cast ⌈ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι)) ⦃ Ans = nonstar-ι ⦄ ⌉)
    (ground ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl neq)
    (λ s≤ → ih d _ p ι⊑★ w h pC vl vr (t , 𝒱-down d s≤ p w a))
    (λ e k≤ ql qr r → ℰ-value d _ ★⊑★ _ (ql 《 inj 》) qr (injι d _ _ r))
-- `★ ⇒ ★`
case!L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n p ★⊑★ w {δ} h pC vl vr hyp
    with to-ground ★⇒★ c
case!L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ .(id ★ ↦ id ★) ih d n p ★⊑★ w
    {δ} h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) vr
    (★-at d n w (inj⇒ d n w vr
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr)
        (⊑-unique p (⇒⊑★ ★⊑★ ★⊑★)) a)))
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty ★ ⇒ ★
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!⇒ (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n (⇒⊑★ ★⊑★ ★⊑★) w
    (cast ⌈ _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★)
      ⦃ Ans = nonstar-⇒ ⦄ ⌉)
    (ground ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl neq)
    (λ s≤ → ih d _ p (⇒⊑★ ★⊑★ ★⊑★) w h pC vl vr
      (t , 𝒱-down d s≤ p w a))
    (λ e k≤ ql qr r → ℰ-value d _ ★⊑★ _ (ql 《 inj 》) qr (inj⇒ d _ _ qr r))
-- `∀★`
case!L ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n p ★⊑★ w {δ} h pC vl vr hyp
    with to-ground ∀★ c
case!L ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ .(∀ᶜ (id ★)) ih d n p ★⊑★ w
    {δ} h pC {Vl} {Vr} vl vr (t , a) | same =
  ℰ-value d n ★⊑★ w (vl 《 inj 》) vr
    (★-at d n w (inj∀ d n w vr
      (subst (λ q → 𝒱 d n q w (srcI h) Vl Vr) (⊑-unique p (∀⊑★ ★⊑★)) a)))
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G
    with substᵗ (σL h) A ≟Ty `∀ ★
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr hyp | other A≢G | yes eq =
  ⊥-elim (collapse!∀ (starFree h) c A≢G eq)
case!L {A = A} ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ c ih d n p ★⊑★ w {δ} h
    pC vl vr (t , a) | other A≢G | no neq =
  groundStep d n (∀⊑★ ★⊑★) w
    (cast ⌈ _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★)) ⦃ Ans = nonstar-∀ ⦄ ⌉)
    (ground ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl neq)
    (λ s≤ → ih d _ p (∀⊑★ ★⊑★) w h pC vl vr
      (t , 𝒱-down d s≤ p w a))
    (λ e k≤ ql qr r → ℰ-value d _ ★⊑★ _ (ql 《 inj 》) qr (inj∀ d _ _ qr r))

------------------------------------------------------------------------
-- Projections
------------------------------------------------------------------------

-- a value related at `★` is an injection
data StarView (d : Dir) (k : ℕ) (w : World)
    : Term (ΔL w) → Term (storeR w) → Set₁ where
  tagged : ∀ {H} {Hᵍ : Ground H} {μ : Env∼ (ΔL w)} {H∼★ : μ ⊢ H ∼★}
      {Hns : NonStar H} {W Vr}
    → Value W → starGround d k w Hᵍ W Vr
    → StarView d k w
        (W ⟨ C._! ⦃ Gᵍ = Hᵍ ⦄ ⦃ G∼★ = H∼★ ⦄ ⌈ idᵍ Hᵍ ⌉ ⦃ Ans = Hns ⦄ ⟩)
        Vr

starView : ∀ d k w {Vl Vr} → Value Vl → star d k w Vl Vr
  → StarView d k w Vl Vr
starView d k w (wv 《 inj 》) a = tagged wv a
starView d k w (ƛ N) ()
starView d k w (Λ v) ()
starView d k w ($ κ) ()
starView d k w (v 《 fun 》) ()
starView d k w (v 《 all 》) ()
starView d k w (v 《 νᵥ A≢★ gs 》) ()
starView d k w (v 《 seal 》) ()

-- the `★ ⇒ ★` payload of `★`, at `★⇒★ ⊑ ★`
funOfStar : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {W Vr}
  → Value Vr → funStar d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  → funStar d k (★⊑★ {Φ = Φ}) ★⊑★ w δ W Vr
funOfStar ≺ k w (wr 《 i 》) (ij , f) = ij , fun★-at ≺ k w f
funOfStar ≻ k w (wr 《 i 》) (ij , f) = ij , fun★-at ≻ k w f
funOfStar d k w (ƛ N) ()
funOfStar d k w (Λ v) ()
funOfStar d k w ($ κ) ()

-- a mismatched projection blames, the instances given explicitly
untagBad : ∀ {Θ} {V : Term Θ} {μ ν : Env∼ Θ} {G H : Ty Θ}
    {Gᵍ : Ground G} {Hᵍ : Ground H} {G∼★ : μ ⊢ G ∼★} {★∼H : ν ⊢★∼ H}
    {Gns : NonStar G} {Hns : NonStar H}
  → Value V → G ≢ H
  → V ⟨ C._! ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Ans = Gns ⦄ ⟩
      ⟨ C.？_ ⦃ Gᵍ = Hᵍ ⦄ ⦃ ★∼G = ★∼H ⦄ ⌈ idᵍ Hᵍ ⌉ ⦃ Bns = Hns ⦄ ⟩
    —→ blame
untagBad {Gᵍ = Gᵍ} {Hᵍ} {G∼★} {★∼H} {Gns} {Hns} v ne =
  tag-untag-bad ⦃ Gᵍ = Gᵍ ⦄ ⦃ Hᵍ = Hᵍ ⦄ ⦃ G∼★ = G∼★ ⦄ ⦃ ★∼H = ★∼H ⦄
    ⦃ Gns = Gns ⦄ ⦃ Hns = Hns ⦄ v ne

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- the projection `？ι` of a value related at `★`
  untagι : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {ι}
      {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (ι⊑★ {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ} (‵ ι))
                ⦃ Bns = nonstar-ι ⦄ ⌉ ⟩) Vr
  untagι d k w {ι = ι} vr
      (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      with ι′ ≟Base ι
  untagι ≺ k w {ι = ι} vr
      (tagged {Hᵍ = ‵ .ι} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      | yes refl =
    ℰ-stepL ≺ k ι⊑★ w
      (tag-untag ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ ★∼G = ★∼ι ⦄
        ⦃ Gns = nonstar-ι ⦄ wv)
      (ℰ-value ≺ k ι⊑★ w wv vr a)
  untagι ≻ k w {ι = ι} vr
      (tagged {Hᵍ = ‵ .ι} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      | yes refl =
    ℰ-stepL ≻ (suc k) ι⊑★ w
      (tag-untag ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ ★∼G = ★∼ι ⦄
        ⦃ Gns = nonstar-ι ⦄ wv)
      (ℰ-value ≻ (suc k) ι⊑★ w wv vr a)
  untagι d k w {ι = ι} vr
      (tagged {Hᵍ = ‵ ι′} {H∼★ = ι∼★} {Hns = nonstar-ι} wv a)
      | no ne =
    ℰ-blameStep d (suc k) ι⊑★ w (untagBad wv (λ { refl → ne refl }))
  untagι d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) ι⊑★ w (untagBad wv (λ ()))
  untagι d k w vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc k) ι⊑★ w (untagBad wv (λ ()))
  untagι d k w vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc k) ι⊑★ w (untagBad wv (λ ()))

  projι : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)} {ι}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (ι⊑★ {Φ = Φ} {ι = ι}) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (idᵍ {μ = μ} (‵ ι))
                ⦃ Bns = nonstar-ι ⦄ ⌉ ⟩) Vr
  projι ≺ zero w vl vr a = ℰ-zero ≺ ι⊑★ w
  projι ≺ (suc k) w vl vr a = untagι ≺ k w vr (starView ≺ (suc k) w vl a)
  projι ≻ zero w vl vr a = ℰ-zero ≻ ι⊑★ w
  projι ≻ (suc k) w vl vr a = untagι ≻ k w vr (starView ≻ (suc k) w vl a)

  -- the projection `？(★⇒★)`
  untag⇒ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ} ★⇒★)
                ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩) Vr
  untag⇒ ≺ k w vr
      (tagged {Hᵍ = ★⇒★} {H∼★ = ⇒∼★} {Hns = nonstar-⇒} wv a) =
    ℰ-stepL ≺ k (⇒⊑★ ★⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wv)
      (ℰ-value ≺ k (⇒⊑★ ★⊑★ ★⊑★) w wv vr (funOfStar ≺ k w vr a))
  untag⇒ ≻ k w vr
      (tagged {Hᵍ = ★⇒★} {H∼★ = ⇒∼★} {Hns = nonstar-⇒} wv a) =
    ℰ-stepL ≻ (suc k) (⇒⊑★ ★⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄
        ⦃ Gns = nonstar-⇒ ⦄ wv)
      (ℰ-value ≻ (suc k) (⇒⊑★ ★⊑★ ★⊑★) w wv vr (funOfStar ≻ k w vr a))
  untag⇒ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag⇒ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag⇒ d k w vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc k) (⇒⊑★ ★⊑★ ★⊑★) w (untagBad wv (λ ()))

  proj⇒ : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (⇒⊑★ (★⊑★ {Φ = Φ}) ★⊑★) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (idᵍ {μ = μ} ★⇒★)
                ⦃ Bns = nonstar-⇒ ⦄ ⌉ ⟩) Vr
  proj⇒ ≺ zero w vl vr a = ℰ-zero ≺ (⇒⊑★ ★⊑★ ★⊑★) w
  proj⇒ ≺ (suc k) w vl vr a = untag⇒ ≺ k w vr (starView ≺ (suc k) w vl a)
  proj⇒ ≻ zero w vl vr a = ℰ-zero ≻ (⇒⊑★ ★⊑★ ★⊑★) w
  proj⇒ ≻ (suc k) w vl vr a = untag⇒ ≻ k w vr (starView ≻ (suc k) w vl a)

  -- the projection `？∀★`: the payload is the relation at `∀X.★ ⊑ ★`
  untag∀ : ∀ d k w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vr → StarView d (suc k) w Vl Vr
    → ℰ d (suc k) (∀⊑★ (★⊑★ {Φ = dead Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ} ∀★)
                ⦃ Bns = nonstar-∀ ⦄ ⌉ ⟩) Vr
  untag∀ ≺ k w vr
      (tagged {Hᵍ = ∀★} {H∼★ = ∀∼★} {Hns = nonstar-∀} wv a) =
    ℰ-stepL ≺ k (∀⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
        ⦃ Gns = nonstar-∀ ⦄ wv)
      (ℰ-value ≺ k (∀⊑★ ★⊑★) w wv vr (all★-at ≺ k w vr a))
  untag∀ ≻ k w vr
      (tagged {Hᵍ = ∀★} {H∼★ = ∀∼★} {Hns = nonstar-∀} wv a) =
    ℰ-stepL ≻ (suc k) (∀⊑★ ★⊑★) w
      (tag-untag ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ ★∼G = ★∼∀ ⦄
        ⦃ Gns = nonstar-∀ ⦄ wv)
      (ℰ-value ≻ (suc k) (∀⊑★ ★⊑★) w wv vr (all★-at ≻ k w vr a))
  untag∀ d k w vr (tagged {Hᵍ = ＇ X} wv a) =
    ℰ-blameStep d (suc k) (∀⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag∀ d k w vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc k) (∀⊑★ ★⊑★) w (untagBad wv (λ ()))
  untag∀ d k w vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc k) (∀⊑★ ★⊑★) w (untagBad wv (λ ()))

  proj∀ : ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
      {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → ℰ d n (∀⊑★ (★⊑★ {Φ = dead Φ})) w δ
        (Vl ⟨ ⌈ ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (idᵍ {μ = μ} ∀★)
                ⦃ Bns = nonstar-∀ ⦄ ⌉ ⟩) Vr
  proj∀ ≺ zero w vl vr a = ℰ-zero ≺ (∀⊑★ ★⊑★) w
  proj∀ ≺ (suc k) w vl vr a = untag∀ ≺ k w vr (starView ≺ (suc k) w vl a)
  proj∀ ≻ zero w vl vr a = ℰ-zero ≻ (∀⊑★ ★⊑★) w
  proj∀ ≻ (suc k) w vl vr a = untag∀ ≻ k w vr (starView ≻ (suc k) w vl a)

------------------------------------------------------------------------
-- A left `？` alone
------------------------------------------------------------------------

-- the left's `expand` step, the projection, then the hypothesis at c
-- in the future of the projection
expandStep : ∀ {Δ} {ν : Env∼ Δ} {G B : Ty Δ} (c : ν ⊢ G ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} d n {Φs Φt : Corr Δ Δ′} (q : Φs ⊢ G ⊑ ★)
    (r : Φt ⊢ B ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) ★
  → ∀ {Ml M Vr} → Typedᴿ w ★ Vr
  → Ml —→ castˢ (eL h) (subst∼ (sL h) c) M
  → (∀ {s} → s ≤ n → ℰ d s q w (srcI h) M Vr)
  → ℰ d n r w δ Ml Vr
expandStep c ih d n q r w {δ} h pC t sl inner =
  ℰ-stepL≤ d n r w sl (λ {s} s≤ →
    ℰ-bind₂ᵀ d s q r w {δ₁ = srcI h} {δ₂ = δ}
      (just (cast (⌈ subst∼ (sL h) c ⌉ˢ (eL h)))) nothing t (inner s≤)
      (λ e {k} k≤ {Ql} {Qr} ql qr r′ tq →
        ℰᵍ-≡ (sym (castRen (ρL e) (sL h) (eL h) c Ql)) refl
          (ih d k q r _ (CastHyp-↑ h e) (PreB-↑ pC e) ql qr (tq , r′))))

case？L : ∀ {Δ} {ν : Env∼ Δ} {G B : Ty Δ}
    ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄ (c : ν ⊢ G ∼ B)
    ⦃ Bns : NonStar B ⦄
  → CastCaseL c → CastCaseL (？ c)
-- a ground variable: the base case
case？L ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ (id (＇ _)) ih d n ★⊑★
    (X⊑★ o) w {δ} h pC vl vr (t , a) =
  VarI.fromO (varW h) o eq from★-dynamic n vl vr a
case？L ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ (id (＇ _)) ih d n ★⊑★
    (X⊑★ o) w {δ} h pC vl vr (t , a) =
  VarI.fromO (varW h) o eq from★-cross n vl vr a
case？L ⦃ Gᵍ = ＇ X ⦄ (_! c) ⦃ Bns = () ⦄ ih
case？L ⦃ Gᵍ = ＇ X ⦄ c@((gen c₀) A≢★) ⦃ Bns = Bns ⦄ ih =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)
-- a base type
case？L ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground (‵ ι) c
case？L ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ .(id (‵ ι)) ih d n ★⊑★ r w
    {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique ι⊑★ r)
    (projι d n w vl vr (★-at d n w a))
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty ‵ ι
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？ι (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n ι⊑★ r w h pC t
    (expand ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → projι d _ w vl vr (𝒱-down d s≤ ★⊑★ w a))
-- `★ ⇒ ★`
case？L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground ★⇒★ c
case？L ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ .(id ★ ↦ id ★) ih d n ★⊑★ r
    w {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (⇒⊑★ ★⊑★ ★⊑★) r)
    (proj⇒ d n w vl vr (★-at d n w a))
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty ★ ⇒ ★
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？⇒ (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n (⇒⊑★ ★⊑★ ★⊑★) r w h pC t
    (expand ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → proj⇒ d _ w vl vr (𝒱-down d s≤ ★⊑★ w a))
-- `∀★`: the payload is the relation at `∀X.★ ⊑ ★` (the dead clause)
case？L ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ} h pC vl vr hyp
    with from-ground ∀★ c
case？L ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ .(∀ᶜ (id ★)) ih d n ★⊑★ r
    w {δ} h pC vl vr (t , a) | same =
  subst (λ q → ℰ d n q w δ _ _) (⊑-unique (∀⊑★ ★⊑★) r)
    (proj∀ d n w vl vr (★-at d n w a))
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G
    with substᵗ (σL h) B ≟Ty `∀ ★
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr hyp | other B≢G | yes eq =
  ⊥-elim (collapse？∀ (starFree h) c B≢G (sym eq))
case？L {B = B} ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ c ih d n ★⊑★ r w {δ}
    h pC vl vr (t , a) | other B≢G | no neq =
  expandStep c ih d n (∀⊑★ ★⊑★) r w h pC t
    (expand ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ vl
      (λ eq → neq (sym eq)))
    (λ s≤ → proj∀ d _ w vl vr (𝒱-down d s≤ ★⊑★ w a))
