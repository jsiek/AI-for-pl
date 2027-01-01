module proof.LR.DropId where

-- File Charter:
--   * Dropping a right identity cast, or a right identity function
--     proxy, from the cast lemma (notes/logrel-dgg.md, "The cast lemma:
--     the case table": the rows `↦` against `id ★` and `!` against
--     `(idᵍ G)!`).
--   * In `≻` a drop is not free: the right's steps are counted, and a
--     right side that takes fewer steps must be related at a higher
--     stage.  Example: every application of the proxy
--     `(ƛ x) ⟨ id ★ ↦ id ★ ⟩` takes three counted right steps more than
--     one of `ƛ x`.  So neither row follows from the induction hypothesis
--     at c against the right identity, which relates `Vl ⟨ c ⟩` to the
--     right value behind identity steps.
--   * What the rows need instead: the cast lemma with the left cast
--     alone (`proof.LR.CastLemma`, `CastCaseL`; the right value does
--     not move).  Both rows follow from it: `dropIdR` (any left cast
--     against `id ★`) and `proof.LR.CastCases4`, `row⇒`, `row∀`.
--   * Its `↦` heads, from `CastCaseL` at the two halves, with no stage
--     lost (the step that the hypothesis at c against `id ★` could not
--     give): `caseL↦` into `⇒⊑⇒`, `caseL↦★` into `⇒⊑★` (the right's
--     function behind its injection, typed by `typed⇒`); both through
--     `funL`.

open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; suc)
open import Data.Nat.Properties using (≤-refl; n≤1+n; ≤-trans)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (cong; refl; sym)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; renameᵐ⇝; ⌈_⌉ˢ)
open import CastTerms
open import Reduction
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Precision
open import proof.LR.Steps
open import proof.LR.RuntimeImprecision
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Monotone using (funRel-down; funRel-mono)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-stepL; ℰ-value;
  tickR)
open import proof.LR.ConvBase using (app-core; app-valR)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre-typed; preB; pre≡)
open import proof.LR.InterpProps using (Typedᴿ-≡; ℰᵍ-≡)
open import proof.LR.CastLemma using (castˢ; CastCaseL; CastHyp; CastHyp-↑; eL;
  flipHyp; sL; srcI; σR)
open import proof.LR.CastCases2 using (castRen; PreB-cod; PreB-dom)
open import proof.LR.World
open import proof.LR.Clauses
open import proof.LR.Iff using (from; to)

------------------------------------------------------------------------
-- The left cast alone at a function cast
------------------------------------------------------------------------

-- the wrapped function's application, after the left's `β-⇒`: only the
-- left's cast argument takes steps, and `≻` does not count them
appL : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {T Vl Vr Ul Ur}
  → Value Vl → Value Vr → Value Ur → Typedᴿ w T (Vr · Ur)
  → Typedᴿ w (substᵗ (δr δ) A′) Ur
  → ℰ d k p w δ Ul Ur
  → (∀ {s} → s ≤ suc k → Fun d s p q w δ Vl Vr)
  → ℰ d (tickR d k) q w δ (Vl · Ul) (Vr · Ur)
appL ≺ k p q w vl vr ur t tU r f =
  app-core ≺ k p q w vl vr nothing nothing tU r (f (n≤1+n k))
    (λ e k≤ ql qr r → ℰ-value ≺ _ q _ ql qr r)
appL ≻ k p q w vl vr ur t tU r f = app-valR k p q w vl ur t tU r (f ≤-refl)

-- the left's step, counted in `≺`
stepL : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml N Mr}
  → Ml —→ N → ℰ d (tickR d k) p w δ N Mr → ℰ d (suc k) p w δ Ml Mr
stepL ≺ k = ℰ-stepL ≺ k
stepL ≻ k = ℰ-stepL ≻ (suc k)

-- the wrapped left function against the same right function
funL : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → Typedᴿ w (substᵗ (δr δ) (C ⇒ D)) Vr
  → funRel dr n p₁ p₂ w (srcI h) Vl Vr
  → funRel dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
funL {C = C} {D} c d ihc ihd dr n p₁ p₂ r₁ r₂ w {δ} h pC {Vl} {Vr}
    vl vr t f = from (fun⇔ dr n r₁ r₂ w) go
  where
  go : Fun dr n r₁ r₂ w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
  go {w′} e {k} lt Wl Wr wl wr a tW =
    ℰᵍ-≡ (sym (cong (_· Wl) (castRen (ρL e) (sL h) (eL h) (c ↦ d) Vl′))) refl
      (stepL dr k r₂ w′ (β-⇒ vl′ wl)
        (ℰ-bind₂ᵀ dr _ p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′}
          (just (cast (⌈ dL ⌉ˢ (eL h′)))) nothing tApp
          (appL dr k p₁ p₂ w′ vl′ vr′ wr tApp tW inner funAt)
          Kd))
    where
    δ′ = δ ↑ᴵ e
    δ′s = srcI h ↑ᴵ e
    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    cL = subst∼ (sL (flipHyp h′)) c
    dL = subst∼ (sL h′) d

    pC′ = PreB-↑ pC e
    pCdom = PreB-dom pC′
    pCcod = PreB-cod pC′

    tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
    tF = Typedᴿ-≡ (ren-rights (ρR e) (rights δ) (C ⇒ D))
      (Typedᴿ-mono e t)

    tApp : Typedᴿ w′ (substᵗ (δr δ′) D) (Vr′ · Wr)
    tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
      (⊢· (pre-typed pC′ tF) (pre-typed pCdom tW))

    inner : ℰ dr k p₁ w′ δ′s (castˢ (eL (flipHyp h′)) cL Wl) Wr
    inner =
      ihc dr k r₁ p₁ w′ (flipHyp h′) pCdom wl wr
        (tW , a)

    funAt : ∀ {s} → s ≤ suc k → Fun dr s p₁ p₂ w′ δ′s Vl′ Vr′
    funAt {s} s≤ = to (fun⇔ dr s p₁ p₂ w′)
      (funRel-down dr (≤-trans s≤ lt) p₁ p₂ w′ (funRel-mono dr n p₁ p₂ e f))

    Kd : ∀ {w″} (e″ : w″ ⊒ w′) {j} → j ≤ tickR dr k → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 dr j p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
      → ℰ dr j r₂ w″ (δ′ ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ dL ⌉ˢ (eL h′)) ⟩) Qr
    Kd e″ {j} j≤ {Ql} {Qr} ql qr r tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h′) (eL h′) d Ql)) refl
        (ihd dr j p₂ r₂ _ (CastHyp-↑ h′ e″) (PreB-↑ pCcod e″) ql qr
          (tq , r))

-- into `⇒⊑⇒`
caseL↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    {C D : Ty Δ′} (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A′ ⊑ C) (r₂ : Φt ⊢ B′ ⊑ D) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → PreB w (rights δ) (σR h) (C ⇒ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑⇒ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑⇒ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w (vl 《 fun 》) vr
    (funL c d ihc ihd dr n p₁ p₂ r₁ r₂ w h pC vl vr t f)

-- a right value injected at `★ ⇒ ★` holds a function of type `★ ⇒ ★`
typed⇒ : ∀ {w : World} {Wr : Term (storeR w)} {μ} {A B}
    {cr : μ ⊢ A ⇝ B} → Inert cr → IsInj⇒ cr
  → Typedᴿ w ★ (Wr ⟨ cr ⟩) → Typedᴿ w (★ ⇒ ★) Wr
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ ★ refl (⊢⟨⟩ tw _ _)) =
  typedᴿ (★ ⇒ ★) refl tw
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (＇ X) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (‵ ι) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (A ⇒ B) () tr)
typed⇒ (inj ⦃ Gᵍ = ★⇒★ ⦄) tt (typedᴿ (`∀ A) () tr)
typed⇒ (inj ⦃ Gᵍ = ＇ X ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ‵ ι ⦄) () t
typed⇒ (inj ⦃ Gᵍ = ∀★ ⦄) () t

-- into `⇒⊑★`: the right's function behind its injection at `★ ⇒ ★`
caseL↦★ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A A′ B B′ : Ty Δ}
    (c : flipᵐ ν ⊢ A′ ∼ A) (d : ν ⊢ B ∼ B′)
  → CastCaseL c → CastCaseL d
  → ∀ dr n {Φs Φt : Corr Δ Δ′} (p₁ : Φs ⊢ A ⊑ ★) (p₂ : Φs ⊢ B ⊑ ★)
      (r₁ : Φt ⊢ A′ ⊑ ★) (r₂ : Φt ⊢ B′ ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt dr w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑★ p₁ p₂) w (srcI h) Vl Vr
  → ℰ dr n (⇒⊑★ r₁ r₂) w δ (castˢ (eL h) (subst∼ (sL h) (c ↦ d)) Vl) Vr
caseL↦★ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h vl vr@(wv 《 i 》)
    (t , ij , f) =
  ℰ-value dr n (⇒⊑★ r₁ r₂) w (vl 《 fun 》) vr
    (ij , funL c d ihc ihd dr n p₁ p₂ r₁ r₂ w h (preB refl) vl wv
      (typed⇒ i ij t) f)
caseL↦★ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h vl (ƛ N) (t , ())
caseL↦★ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h vl (Λ v) (t , ())
caseL↦★ c d ihc ihd dr n p₁ p₂ r₁ r₂ w h vl ($ κ) (t , ())
