module experimental.RuntimeImprecision.Extrinsic.CompatCast where

-- File Charter:
--   * `proof.LR.CompatCast` over runtime imprecision: the compatibility
--     lemmas for the cast rules, `⟨⟩⊑⟨⟩` from the cast lemma and `⊑⟨⟩`
--     from the right cast alone.
--   * The cast lemma's hypotheses at the fundamental lemma's
--     interpretation (`hypF`): the source's entries are the target's, and
--     the casts are read through the store embeddings ηL and ηR, at the
--     seal environment `none`.  So the cast term is the renaming that
--     closing the term applies (`subst-ren`).
--   * The base cases at the variables (`varFund`): every cast at Z is
--     `id α`, `α!` or `？α` at Z's store name α (`Shape`), and α's tag is
--     Z's leaf, behind a right tag if Z is paired (`VarFacts`).

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉; renameᵐ⇝; SealEnv; flipˢ)
  renaming (none to noneˢ)
import Coercion as C
open import proof.Coercion using (⌈⌉-valid)
open import CastTerms using (Term; Value; _⟨_⟩; ⊢⟨⟩; _《_》; inj)
open import Elaborate using (dynamic-function-cast)
open import proof.CompileTyping using (dynamic-function-cast-eager)
open import proof.LR.EagerCast using (Eager)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation using (Dir)
open import proof.LR.Frame using (cast)
open import proof.LR.ConvBase using (↔-only-⊥)
open import proof.LR.SubstLemma using (to; from)
open import proof.LR.CastSubst using (_≅ᶜ_; ≅-sym; ≅ᶜ-⟨⟩; renAfter; idE;
  subst-ren; ig-ren; ig-idE)
open import proof.LR.CastLemma using (sealok-none; castˢ; ≅ᶜ-⟨⟩ˢ; evE; keepE;
  sealE)
open import proof.LR.CompatCast using (Shape; shapeRen; shapeFlip; tagForm;
  projForm; keptM; keptF; cast-comp; ren-twice)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (ℰᵍ-≡;
  𝒱-XY; 𝒱-X★; star-X; entry-≡)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-value)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  preB)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma
  hiding (run; σL; σR)
open import experimental.RuntimeImprecision.Extrinsic.CastLemmaR using (
  castLemmaR)
open import experimental.RuntimeImprecision.Extrinsic.CastCases3 using (
  starView)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  selfO-id; selfP-id; selfPL-id)
open import experimental.RuntimeImprecision.Extrinsic.CaseLGen using (untagAt)
open import experimental.RuntimeImprecision.Extrinsic.Case7Gen using (tagV)
open import experimental.RuntimeImprecision.Extrinsic.CaseGenGen using (untagP)
open import experimental.RuntimeImprecision.Extrinsic.CompatBase

open Shape

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Tags and projections at a store variable
------------------------------------------------------------------------

module _ (d : Dir) (w : World) {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} where

  -- `α!` alone: related at `★` through α's tag, the source's leaf
  tagO* : ∀ k {X₀} (o : Φs ∋ X₀ only) {α} → tag w α ≡ leaf δs X₀
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢ ＇ α ∼★)
    → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
        (λ V → V ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V)
  tagO* k o {α} eqT g = castRel λ {Vl} {Vr} vl vr a →
    ℰ-value d k (★⊑★ {Φ = Φt}) w {δt}
      (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》) vr
      (to (star-X d k w α {Vl} {Vr})
        (entry-≡ d k w {Vl = Vl} {Vr} (sym eqT)
          (from (𝒱-X★ d k o w {δs} {Vl} {Vr}) a)))

  -- `α!` against `β′!`, α's tag behind the right tag at β′
  tagP* : ∀ k {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀) {α β′}
    → tag w α ≡ tagE (leaf δs X₀) (toRenameᵗ (ιʷ w) β′)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢ ＇ α ∼★) {μ′ : Env∼ (storeR w)}
      (g′ : μ′ ⊢ ＇ β′ ∼★)
    → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
        (λ V → V ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V ⟨ C._! ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
  tagP* k x {α} {β′} eqT g g′ = castRel λ {Vl} {Vr} vl vr a →
    ℰ-value d k (★⊑★ {Φ = Φt}) w {δt}
      (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》)
      (vr 《 inj ⦃ Gᵍ = ＇ β′ ⦄ ⦃ G∼★ = g′ ⦄ ⦃ Gns = nonstar-X ⦄ 》)
      (to (star-X d k w α {Vl})
        (entry-≡ d k w {Vl = Vl} (sym eqT)
          (tagV d k w _ g′ refl vl (from (𝒱-XY d k x w {δs}) a))))

  -- `？α` alone
  projO* : ∀ k {X₀} (o : Φt ∋ X₀ only) {α} → tag w α ≡ leaf δt X₀
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢★∼ ＇ α)
    → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
        (λ V → V ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V)
  projO* k o eqT g = castRel λ vl vr a →
    untagAt d k w o eqT vr (starView d k w vl a)

  -- `？α` against `？β′`
  projP* : ∀ k {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀) {α β′}
    → tag w α ≡ tagE (leaf δt X₀) (toRenameᵗ (ιʷ w) β′)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢★∼ ＇ α) {μ′ : Env∼ (storeR w)}
      (g′ : μ′ ⊢★∼ ＇ β′)
    → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
        (λ V → V ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V ⟨ C.？_ ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
  projP* k x eqT g g′ = castRel λ vl vr a →
    untagP d k w x eqT refl vr (starView d k w vl a)

------------------------------------------------------------------------
-- The base cases at the variables
------------------------------------------------------------------------

-- each variable is a store variable whose tag is its leaf
record VarFacts (Φ : Corr Δ Δ′) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (βL : TyVar Δ → TyVar (ΔL w))
    (βR : TyVar Δ′ → TyVar (storeR w)) : Set₁ where
  field
    tagPV : ∀ {Z Y} → Φ ∋ Z ↔ Y
      → tag w (βL Z) ≡ tagE (leaf δ Z) (toRenameᵗ (ιʷ w) (βR Y))
    tagOV : ∀ {Z} → Φ ∋ Z only → tag w (βL Z) ≡ leaf δ Z

open VarFacts

factsF : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → VarFacts Φ w δ (toRenameᵗ ηL) (toRenameᵗ ηR)
tagPV (factsF f) = tagP f
tagOV (factsF f) = tagO f

VarFacts-↑ : ∀ {Φ : Corr Δ Δ′} {w w′ : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {βL βR} → VarFacts Φ w δ βL βR → (e : w′ ⊒ w)
  → VarFacts Φ w′ (δ ↑ᴵ e) (λ Z → toRenameᵗ (ρL e) (βL Z))
      (λ Y → toRenameᵗ (ρS e) (βR Y))
tagPV (VarFacts-↑ {δ = δ} {βL = βL} {βR} v e) {Z} {Y} x =
  trans (tags≡ e (βL Z))
    (trans (cong (renE (ρL e) (ρR e)) (tagPV v x))
      (trans (cong (λ E → tagE E _) (sym (leaf-ren (ρL e) (ρR e) δ Z)))
        (cong (tagE (leaf (δ ↑ᴵ e) Z)) (coh e (βR Y)))))
tagOV (VarFacts-↑ {δ = δ} {βL = βL} v e) {Z} o =
  trans (tags≡ e (βL Z))
    (trans (cong (renE (ρL e) (ρR e)) (tagOV v o))
      (sym (leaf-ren (ρL e) (ρR e) δ Z)))

-- moving a cast relation along equal casts
CastRel-≡ : ∀ d k {Φs Φt : Corr Δ Δ′} {A A′ B B′} {p : Φs ⊢ A ⊑ A′}
    {r : Φt ⊢ B ⊑ B′} {w} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {fl fl′ : Term (ΔL w) → Term (ΔL w)}
    {fr fr′ : Term (storeR w) → Term (storeR w)}
  → (∀ V → fl V ≡ fl′ V) → (∀ V → fr V ≡ fr′ V)
  → CastRel d k p r w δs δt fl fr → CastRel d k p r w δs δt fl′ fr′
CastRel-≡ d k el er c =
  castRel λ vl vr a → ℰᵍ-≡ (el _) (er _) (CastRel.run c vl vr a)

module _ (d : Dir) {Φ : Corr Δ Δ′} (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {βL βR}
    (vf : VarFacts Φ w δ βL βR)
    {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {νL νCL : Env∼ (ΔL w)}
    {νR νCR : Env∼ (storeR w)}
    {σL : Δ ⇒ˢ ΔL w} {σR : Δ′ ⇒ˢ storeR w}
    {sL : SubstEnv∼ ν νL σL} {sR : SubstEnv∼ ν′ νR σR}
    (hL : Shape sL βL) (hR : Shape sR βR)
    (eL : SealEnv νL νCL) (eR : SealEnv νR νCR)
    (mL : ∀ Z → νCL ‼ βL Z ≡ νL ‼ βL Z)
    (mR : ∀ Y → νCR ‼ βR Y ≡ νR ‼ βR Y) where

  private
    -- the casts at hand, read through their shapes
    viaL : ∀ {A B A′ B′} {c : νL ⊢ A ∼ B} {c′ : νL ⊢ A′ ∼ B′} → c ≅ᶜ c′
      → ∀ V → castˢ eL c′ V ≡ castˢ eL c V
    viaL h V = ≅ᶜ-⟨⟩ˢ V eL eL refl (≅-sym h)

    viaR : ∀ {A B A′ B′} {c : νR ⊢ A ∼ B} {c′ : νR ⊢ A′ ∼ B′} → c ≅ᶜ c′
      → ∀ V → castˢ eR c′ V ≡ castˢ eR c V
    viaR h V = ≅ᶜ-⟨⟩ˢ V eR eR refl (≅-sym h)

    cg : ∀ {Θ} {M : Term Θ} {μ : Env∼ Θ} {A B} {c c′ : μ ⊢ A ⇝ B}
      → c ≡ c′ → M ⟨ c′ ⟩ ≡ M ⟨ c ⟩
    cg refl = refl

  varFund : VarI Φ Φ d w δ δ sL eL sR eR
  VarI.selfP varFund {Z} {Y′} x x′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (viaR (shSelf hR Y′))
      (selfP-id d k x x′ w refl)
  VarI.selfPL varFund {Z} x x′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (λ V → refl)
      (selfPL-id d k x x′ w refl)
  VarI.selfO varFund {Z} o o′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (λ V → refl)
      (selfO-id d k o o′ w refl)
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k
      with shTo hL Z eq t | shTo hR Y′ eq′ t′
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      with tagForm eL (mL Z) gl | tagForm eR (mR Y′) gr
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      | gl′ , fl | gr′ , fr =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V))
      (λ V → trans (cg fr) (viaR hr V))
      (tagP* d w k x (tagPV vf x) gl′ gr′)
  VarI.toO varFund {Z} o eq t k with shTo hL Z eq t
  VarI.toO varFund {Z} o eq t k | gl , hl with tagForm eL (mL Z) gl
  VarI.toO varFund {Z} o eq t k | gl , hl | gl′ , fl =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V)) (λ V → refl)
      (tagO* d w k o (tagOV vf o) gl′)
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k
      with shFrom hL Z eq t | shFrom hR Y′ eq′ t′
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      with projForm eL (mL Z) gl | projForm eR (mR Y′) gr
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      | gl′ , fl | gr′ , fr =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V))
      (λ V → trans (cg fr) (viaR hr V))
      (projP* d w k x (tagPV vf x) gl′ gr′)
  VarI.fromO varFund {Z} o eq t k with shFrom hL Z eq t
  VarI.fromO varFund {Z} o eq t k | gl , hl with projForm eL (mL Z) gl
  VarI.fromO varFund {Z} o eq t k | gl , hl | gl′ , fl =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V)) (λ V → refl)
      (projO* d w k o (tagOV vf o) gl′)
  VarI.genTo varFund x o eq′ t′ k = ⊥-elim (↔-only-⊥ x o)
  VarI.genFrom varFund o x eq′ t′ k = ⊥-elim (↔-only-⊥ x o)

------------------------------------------------------------------------
-- The cast lemma's hypotheses
------------------------------------------------------------------------

module _ (d : Dir) {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  hypF : ∀ {ν ν′} → CastHyp Φ Φ d w δ ν ν′
  hypF {ν} {ν′} = record
    { σL = λ X → ＇ toRenameᵗ ηL X
    ; sL = renAfter {ν′ = renameEnv∼ ηL ν} (toRenameᵗ ηL)
        (renameEnv∼-preserves ηL ν) idE
    ; eL = noneˢ
    ; σR = λ Y → ＇ toRenameᵗ ηR Y
    ; sR = renAfter {ν′ = renameEnv∼ ηR ν′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) idE
    ; eR = noneˢ
    ; es = entries δ
    ; starFree = λ Z ne ()
    ; starFreeR = λ Y ne ()
    ; okR = sealok-none
    ; igR = ig-ren (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) ig-idE
    ; rvN = λ { (inj₁ y) → ⊥-elim (rv-noRv y)
              ; (inj₂ y) → ⊥-elim (rv-noRv y) }
    ; var = λ e″ kL kR →
        varFund d _ (VarFacts-↑ (factsF f) e″)
          (shapeRen {ν₀ = renameEnv∼ ηL ν} {ν = evE kL} (toRenameᵗ ηL)
            (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) (keepE kL))
          (shapeRen {ν₀ = renameEnv∼ ηR ν′} {ν = evE kR} (toRenameᵗ ηR)
            (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) (keepE kR))
          (sealE kL) (sealE kR)
          (λ Z → keptM kL (toRenameᵗ ηL Z))
          (λ Y → keptM kR (toRenameᵗ ηR Y))
    ; varF = λ e″ kL kR →
        varFund d _ (VarFacts-↑ (factsF f) e″)
          (shapeFlip {ν₀ = renameEnv∼ ηL ν} {ν = evE kL} (toRenameᵗ ηL)
            (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) (keepE kL))
          (shapeFlip {ν₀ = renameEnv∼ ηR ν′} {ν = evE kR} (toRenameᵗ ηR)
            (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) (keepE kR))
          (flipˢ (sealE kL)) (flipˢ (sealE kR))
          (λ Z → keptF kL (toRenameᵗ ηL Z))
          (λ Y → keptF kR (toRenameᵗ ηR Y))
    }

  -- every right type's preimage in the store
  preF : ∀ B → PreB w (rights δ) (λ Y → ＇ toRenameᵗ ηR Y) B
  preF B = preB (trans (substᵗ-cong B (δr≡ f))
    (sym (renameᵗ-subst (toRenameᵗ (ιʷ w)) (λ Y → ＇ toRenameᵗ ηR Y) B)))

------------------------------------------------------------------------
-- The cast lemma at the fundamental lemma's interpretations
------------------------------------------------------------------------

module _ (castLemma : CastLemma) where

  castAt : ∀ d n {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {w : World} {ηL ηR}
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
      {C A : Ty Δ} {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
    → Eager c → Eager c′ → (p : Φ ⊢ C ⊑ C′) (r : Φ ⊢ A ⊑ A′)
    → FundI Φ w ηL ηR δ → ∀ {Vl Vr} → Value Vl → Value Vr
    → 𝒱 d n p w δ Vl Vr → Typedᴿ w (substᵗ (δr δ) C′) Vr
    → ℰ d n r w δ (Vl ⟨ ⌈ renameᵐᶜ ηL c ⌉ ⟩) (Vr ⟨ ⌈ renameᵐᶜ ηR c′ ⌉ ⟩)
  castAt d n {w = w} {ηL} {ηR} {δ} {ν} {ν′} {C′ = C′} {A′ = A′} c c′ ec ec′
      p r f {Vl} {Vr} vl vr a t =
    ℰᵍ-≡
      (≅ᶜ-⟨⟩ Vl (subst-ren (toRenameᵗ ηL) (renameEnv∼-preserves ηL ν) c))
      (≅ᶜ-⟨⟩ Vr
        (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR ν′) c′))
      (castLemma c c′ ec ec′ d n p r w (hypF d f) (preF d f C′)
        (preF d f A′) vl vr (t , a))

  ----------------------------------------------------------------------
  -- ⟨⟩ ⊑ ⟨⟩
  ----------------------------------------------------------------------

  compat-⟨⟩ : ∀ {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
      {M M′ C C′ A A′ p}
      {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    → Φ ∣ γ ⊨ M ⊑ M′ ⦂ C ⊑ C′ ∶ p
    → (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′) → Eager c → Eager c′
    → (r : Φ ⊢ A ⊑ A′)
    → Φ ∣ γ ⊨ M ⟨ ⌈ c ⌉ ⟩ ⊑ M′ ⟨ ⌈ c′ ⌉ ⟩ ⦂ A ⊑ A′ ∶ r
  typedR (compat-⟨⟩ h c c′ ec ec′ r) =
    ⊢⟨⟩ (typedR h) ⌈ c′ ⌉ (⌈⌉-valid c′ ec′)
  run (compat-⟨⟩ {C′ = C′} {p = p} h c c′ ec ec′ r) d n w ηL ηR δ f σL σR
      G =
    ℰ-bind₂ᵀ d n p r w (just (cast (renameᵐ⇝ ηL ⌈ c ⌉)))
      (just (cast (renameᵐ⇝ ηR ⌈ c′ ⌉))) (closeTyped d n (typedR h) f G)
      (run h d n w ηL ηR δ f σL σR G) K
    where
    K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
      → Value Vl → Value Vr → 𝒱 d n′ p w′ (δ ↑ᴵ e) Vl Vr
      → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) C′) Vr
      → ℰ d n′ r w′ (δ ↑ᴵ e)
          (Vl ⟨ renameᵐ⇝ (ρL e) (renameᵐ⇝ ηL ⌈ c ⌉) ⟩)
          (Vr ⟨ renameᵐ⇝ (ρS e) (renameᵐ⇝ ηR ⌈ c′ ⌉) ⟩)
    K e {n′} le {Vl} {Vr} vl vr a t =
      ℰᵍ-≡
        (trans (sym (≅ᶜ-⟨⟩ Vl (cast-comp (ρL e) ηL c)))
          (sym (ren-twice (ρL e) ηL c Vl)))
        (trans (sym (≅ᶜ-⟨⟩ Vr (cast-comp (ρS e) ηR c′)))
          (sym (ren-twice (ρS e) ηR c′ Vr)))
        (castAt d n′ c c′ ec ec′ p r (FundI-↑ f e) vl vr a t)

------------------------------------------------------------------------
-- ⊑ ⟨⟩
------------------------------------------------------------------------

compat-⊑⟨⟩ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ A p}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ ★ ∶ p
  → (r : Φ ⊢ A ⊑ ★ ⇒ ★)
  → Φ ∣ γ ⊨ M ⊑ M′ ⟨ ⌈ dynamic-function-cast ⌉ ⟩ ⦂ A ⊑ ★ ⇒ ★ ∶ r
typedR (compat-⊑⟨⟩ h r) =
  ⊢⟨⟩ (typedR h) ⌈ dynamic-function-cast ⌉
    (⌈⌉-valid dynamic-function-cast dynamic-function-cast-eager)
run (compat-⊑⟨⟩ {p = p} h r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n p r w nothing
    (just (cast (renameᵐ⇝ ηR ⌈ dynamic-function-cast ⌉)))
    (run h d n w ηL ηR δ f σL σR G)
    (λ {w′} e {n′} le vl vr a → castLemmaR d n′ p r w′ vl vr a)
