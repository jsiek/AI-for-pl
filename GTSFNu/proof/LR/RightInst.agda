module proof.LR.RightInst where

-- File Charter:
--   * The row `rightInstAll` of option Q (notes/step2-q-check.md, "The
--     one row for a right `ν̅`"): any left cast c against the right's
--     `inst c′` (embedded as `ν̅`), from any source p into the right's
--     `∀` to any target r.  `path` finds the right binder's partner in
--     p: `∀⊑∀` (`here`), below left-only (`∀⊑`) and linked (`∀⊑ᴸ`)
--     binders; `bot-elim` is impossible (its body `★` has no variable).
--   * The right takes `β-ν̅`, then allocates β₁ := ★ (`alloc2`), arriving
--     in w₁; the left does not move.  At w₁ the left value and `Vr •`
--     are related at `linkAt π` (lemma L, after the right runs `Vr •` to
--     a value, `ℰ-runR`), with the new `rvar` read as β₁.
--     The casts are bound around that (`ℰ-bind₂ᵀ`), and the induction
--     hypothesis at c against c′ is used from `linkAt π` to the target
--     r read under the new `rvar` (`wkRv`), with the hypotheses `h₁`:
--     the left as the cast's, the right's `inst` variable read as β₁
--     (`inst-SubstEnv∼`, sealed by `sealed⁺`).  Example: at
--     `∀X.X→X ⊑ ∀X.X→X` cast on the left to `∀X.X→X` and on the right
--     to `★→★`, the right body cast is `β₁♭★ ↦ β₁♯★`.
--   * `VarI-extRv`: VarI under one more right variable bound by `rvar`
--     on both sides, from VarI before it; no membership names the new
--     variable, so every field is the old one moved.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (≤-trans; n≤1+n; n<1+n;
  +-monoʳ-<)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using () renaming (_∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; SealEnv; sealed⁺; ν̅ᵐ; ν̅ᶜ_;
  renameᵐ⇝; flipˢ) renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; ν:=_∙_⟨_⟩; blame;
  ⊢•)
open import Reduction using (StoreChanges; bind; []; _∷_; _—→_; _—→[_]_;
  β-ν̅; ν-step)
open import proof.Coercion using (sealok-inst)
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq;
  toRename-wk-eq)
open import proof.TermRename using (_≈ᶜ_; castPacked; rename⇝-≈;
  toRenameᵗ-∘′)
open import proof.TypeSafety.InstValue using (inst-value)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-trans; steps; renameTy-∘;
  renameTy-id; renameEntry-∘)
open import proof.LR.InterpProps using (_≈ᴵ_; δl≡; δr≡; leaf≡; 𝒱-resp;
  entry-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-stepR; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; pre≡; pre-typed; PreB-↑; ∀-inj)
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly;
  renRv; renᵖ)
open import proof.LR.SubstLemma using (to; from; 𝒱-ren; RenI; rl≡; rr≡;
  rleaf; RenI-↑; 𝒱-XY; 𝒱-X★)
open import proof.LR.CastSubst using (Agree; aself; agree-ren; agree-flip;
  ≅-sym; sr-≅; ig-inst)
open import proof.LR.CastLemma using (CastCase; CastHyp; CastHyp-↑; sL;
  eL; sR; eR; σR; νL; νCL; νR; νCR; ls; srcI; castˢ; EnvAt; envAt; evE;
  evC; keepE; keepC; sealE; atE; VarI; CastRel; CastRel-map; ★⊑★-at;
  toW; fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ; ren≡★; agree-id; ℰ-runR; RunB;
  arrW; arrE; arrTags; arrOk; antiR₁⁺; ℰ-conv; 𝒱-at; _⟪_⟫)
import proof.LR.CastLemma as CL
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CastRows using (Below; CaseAt)
open import proof.LR.EagerCast using (Eager; e-inst)
open import proof.Consistency using (castSize)
open import proof.LR.CaseLInst using (instB★)
open import proof.LR.Case6Var using (sucEnvAt; instAgree)
open import proof.LR.GroundAgree using (pair←; sole-here)
open import proof.LR.LemmaL using (Path; here; under-only; under-link;
  linkAt; LStage; L; module Run)

------------------------------------------------------------------------
-- VarI under one more `rvar`
------------------------------------------------------------------------

private
  mvXY : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Y₁ Z₂ Y₂} (x₁ : Ψ₁ ∋ Z₁ ↔ Y₁) (x₂ : Ψ₂ ∋ Z₂ ↔ Y₂)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑Y x₁) w δ₁ V V′ → 𝒱 d m (X⊑Y x₂) w δ₂ V V′
  mvXY d m w x₁ x₂ eq a =
    to (𝒱-XY d m x₂ w) (entry-≡ d m w eq (from (𝒱-XY d m x₁ w) a))

  mvX★ : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Z₂} (o₁ : Ψ₁ ∋ Z₁ only) (o₂ : Ψ₂ ∋ Z₂ only)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑★ o₁) w δ₁ V V′ → 𝒱 d m (X⊑★ o₂) w δ₂ V V′
  mvX★ d m w o₁ o₂ eq a =
    to (𝒱-X★ d m o₂ w) (entry-≡ d m w eq (from (𝒱-X★ d m o₁ w) a))

-- the left unchanged, one more right variable of any mode vR; the old
-- variables are VarI before it, through agreeing environments and equal
-- entries
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp Δ (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {vR : Var∼} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ σL₂ : Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ ν νL₂ σL₂} {sR₂ : SubstEnv∼ (vR ∷ᵛ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s Z)
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t Z)
    (aL : Agree (λ X → X) sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-rvar x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x = mvXY d _ w (↔-rvar x) x (sym (lvs _))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-rvar x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e =
      mvXY d _ w′ x (↔-rvar x) (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-rvar o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o = mvX★ d _ w (only-rvar o) o (sym (lvs _))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-rvar o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e =
      mvX★ d _ w′ o (only-rvar o) (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    starR : ∀ {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (★⊑★ {Φ = Φt}) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (★⊑★ {Φ = rvar Φt}) w′ (δ₂t ↑ᴵ e) V V′
    starR w′ e a = ★⊑★-at d _ w′ a

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ Z) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y V → castˢ eR₁ (SubstEnv∼.self sR₁ Y) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ (suc Y)) V
    selfR Y V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ Z eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y eq t) V ≡ castˢ eR₂ (toW sR₂ (suc Y) eq t) V
    toR Y eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V ≡ castˢ eL₂ (fromW sL₂ Z eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y eq t) V
        ≡ castˢ eR₂ (fromW sR₂ (suc Y) eq t) V
    fromR Y eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y eq eq t))

  VarI-extRv : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → VarI (rvar Φs) (rvar Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extRv v) (↔-rvar {X = Z} {Y = Y′} x) (↔-rvar x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extRv v) (↔-rvar {X = Z} x) (↔-rvar x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extRv v) (only-rvar {X = Z} o) (only-rvar o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-extRv v) (↔-rvar {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (vP x) starR (toL Z eq t) (toR Y′ eq′ t′)
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extRv v) (only-rvar {X = Z} o) eq t k =
    CastRel-map d k w (vO o) starR (toL Z eq t) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extRv v) (↔-rvar {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x) (fromL Z eq t)
      (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extRv v) (only-rvar {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o) (fromL Z eq t)
      (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extRv v) (↔-rvar {X = Z} {Y = Y′} x) (only-rvar o)
      eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z) (toR Y′ eq′ t′)
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extRv v) (only-rvar {X = Z} o) (↔-rvar {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z) (fromR Y′ eq′ t′)
      (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- Small pieces
------------------------------------------------------------------------

-- the target read under the new `rvar`
wkRv : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → CRen Φ (rvar Φ)
ρl wkRv X = X
ρr wkRv Y = suc Y
ren↔ wkRv x = ↔-rvar x
renOnly wkRv o = only-rvar o
renRv wkRv y = rv-rvar y

-- the left side of a derivation into a type that is not a variable and
-- mentions a variable is not a variable either
nonVarL : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} {Y : TyVar Δ′} → Φ ⊢ A ⊑ B
  → NonVar B → Y ∈ᵗ B → NonVar A
nonVarL ★⊑★ b z = nonvar-star
nonVarL ι⊑ι b z = nonvar-base
nonVarL (X⊑Y x) () z
nonVarL (⇒⊑⇒ p q) b z = nonvar-fun
nonVarL (∀⊑∀ p) b z = nonvar-all
nonVarL (⇒⊑★ p q) b z = nonvar-fun
nonVarL ι⊑★ b z = nonvar-base
nonVarL (X⊑★ o) b ()
nonVarL (∀⊑ a z′ p) b z = nonvar-all
nonVarL (∀⊑ᴸ y a z′ p) b z = nonvar-all
nonVarL (∀⊑★ p) b z = nonvar-all
nonVarL bot-elim b z = nonvar-all
nonVarL bot⊑★ b z = nonvar-all

-- `★` has no variable
∈★ : ∀ {Δ} {X : TyVar Δ} → X ∈ᵗ ★ → ⊥
∈★ ()

-- the right binder's partner, when the binder's variable occurs: p is
-- `∀⊑∀`, or a left-only or linked binder above such a p (`bot-elim`'s
-- right body `★` has no variable)
path : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C B} (p : Φ ⊢ C ⊑ `∀ B)
  → zero ∈ᵗ B → NonVar B → Path p
path (∀⊑∀ q) z′ b = here (nonVarL q b z′) (pair← q sole-here z′)
path (∀⊑ a z q) z′ b = under-only (path q z′ b)
path (∀⊑ᴸ y a z q) z′ b = under-link (path q z′ b)
path bot-elim () b

-- casts under one term are equal
private
  inj : ∀ {Θ} {μ : Env∼ Θ} {A B A′ B′} {M M′ : Term Θ}
      {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ A′ ⇝ B′}
    → M ⟨ c ⟩ ≡ M′ ⟨ c′ ⟩ → c ≈ᶜ c′
  inj refl = refl

-- the right's two first steps at the cast: a pure step, then an
-- allocation (from case 6)
alloc2 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {Mr Mr₀ : Term (storeR w)} {T} {Mr′ : Term (suc (storeR w))}
    {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Mr —→ Mr₀ → Mr₀ —→[ bind T ] Mr′
  → (st : Steps (pre w) (bind T ∷ []) p₁ ρ)
  → (∀ {s} → s ≤ n → ℰ d s q (arrW w st) (δ ↑ᴵ arrE w st) Ml Mr′)
  → ℰ d n q w δ Ml Mr
alloc2 ≺ n q w s₁ s₂ st k =
  ℰ-stepR ≺ n q w s₁
    (antiR₁⁺ ≺ q s₂ st (arrTags w _) (arrOk w _) (λ le _ → k le))
alloc2 ≻ zero q w s₁ s₂ st k = ℰ-zero ≻ q w
alloc2 ≻ (suc n) q w s₁ s₂ st k =
  ℰ-stepR ≻ n q w s₁
    (antiR₁⁺ ≻ q s₂ st (arrTags w _) (arrOk w _)
      (λ le _ → k (≤-trans le (n≤1+n n))))

-- the stage lemma L needs, within the run's budget
lstage≤ : ∀ d {K m s n} → RunB d K m s → s ≤ n → LStage d m K ≤ n
lstage≤ ≺ b le = ≤-trans b le
lstage≤ ≻ b le = ≤-trans b le

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module Row {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C : Ty Δ} {A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c : ν ⊢ C ∼ A)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p : Φs ⊢ C ⊑ `∀ C₁′) (r : Φt ⊢ A ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′))
    (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr)
    (hyp : 𝒱ᵀ d n p w (srcI h) Vl Vr)
  where

  -- where the right binder's partner sits in p
  π₀ : Path p
  π₀ = path p z′ Anv′

  C₁′≢★ : C₁′ ≢ ★
  C₁′≢★ eq = ∈★ (subst (zero ∈ᵗ_) eq z′)

  -- the source at the bodies, and the target under the new `rvar`
  pL : rvar Φs ⊢ C ⊑ C₁′
  pL = linkAt π₀

  r′ : rvar Φt ⊢ A ⊑ ⇑ᵗ B′
  r′ = subst (λ T → rvar Φt ⊢ T ⊑ ⇑ᵗ B′) (renameᵗ-id A) (renᵖ wkRv r)

  -- the left's cast
  cL : _ ⊢ substᵗ (δl δ) C ⇝ substᵗ (δl δ) A
  cL = ⌈ subst∼ (sL h) c ⌉ˢ (eL h)

  -- the right's body type and its `ν̅` cast
  A₀ : Ty (suc (storeR w))
  A₀ = substᵗ (extsᵗ (σR h)) C₁′

  nvA : NonVar A₀
  nvA = substNonVar (extsᵗ (σR h)) Anv′

  zA : zero ∈ᵗ A₀
  zA = subst-∈ᵗ z′ var-∈

  cI : instᵐ (νR h) ⊢ A₀ ∼ ⇑ᵗ (substᵗ (σR h) B′)
  cI = subst-right-∼ (substᵗ-shift (σR h) B′)
    (subst∼ (inst-SubstEnv∼ (sR h)) c′)

  eR₁ : SealEnv (instᵐ (νR h)) (ν̅ᵐ (νCR h))
  eR₁ = sealed⁺ ∷ˢ eR h

  cR : ν̅ᵐ (νCR h) ⊢ A₀ ⇝ ⇑ᵗ (substᵗ (σR h) B′)
  cR = ⌈ cI ⌉ˢ eR₁

  -- the right's value is typed at the cast's store
  typedVr : _
  typedVr = pre-typed preC (proj₁ hyp)

  -- the right's store after the allocation embeds the old one as `suc`
  wkS : ∀ {Θ} (Y : TyVar Θ) → toRenameᵗ (id↪ᵗ ∘↪ wk↪ᵗ) Y ≡ suc Y
  wkS Y = trans (sym (toRenameᵗ-∘′ id↪ᵗ wk↪ᵗ Y))
    (trans (toRename-id-eq _) (toRename-wk-eq Y))

  module AtNo (ne : substᵗ (σR h) B′ ≢ ★)
      {K Θ₂} {χs : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
      (run : (Vr •) —→^ K [ χs ] P) (vP : Value P)
    where

    MR : Term (storeR w)
    MR = Vr ⟨ (ν̅ᶜ_ ⦃ nvA ⦄ ⦃ zA ⦄ cR) ne ⟩

    stepν̅ : MR —→ (ν:= ★ ∙ Vr ⟨ cR ⟩)
    stepν̅ = β-ν̅ ⦃ Anv = nvA ⦄ ⦃ z∈A = zA ⦄ vr ne

    stepν : (ν:= ★ ∙ Vr ⟨ cR ⟩) —→[ bind ★ ] ((Vr •) ⟨ cR ⟩)
    stepν = ν-step vr

    -- after the allocation, at the world w₁ it arrives at
    module Alloc {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
        (st : Steps (pre w) (bind ★ ∷ []) p₁ ρ₁) where

      w₁ : World
      w₁ = arrW w st

      e₁ : w₁ ⊒ w
      e₁ = arrE w st

      -- β₁, the allocated name, in w₁'s scope
      β₁ : TyVar (ΔR w₁)
      β₁ = toRenameᵗ (ιʷ w₁) zero

      -- the target at the bodies: the left as the cast's, the new
      -- `rvar` as β₁
      δ₁ : Interp Δ (suc Δ′) (ΔL w₁) (ΔR w₁)
      δ₁ = interp (δl δ)
        ((＇ β₁) •ˢ (λ Y → renameᵗ (toRenameᵗ (ρR e₁)) (δr δ Y)))
        (λ X → renameEntry id↪ᵗ (ρR e₁) (leaf δ X))

      -- the target, read back
      tgt : RenI (wkRv {Φ = Φt}) (δ ↑ᴵ e₁) δ₁
      rl≡ tgt X = renameTy-id (δl δ X)
      rr≡ tgt Y = refl
      rleaf tgt X = refl

      -- the old store names, one up
      hS : ∀ Y → toRenameᵗ (ρS e₁) Y ≡ suc Y
      hS = wkS

      -- β₁ and the old right names, from the cast's scope
      π : suc (ΔR w) ⇒ʳ ΔR w₁
      π zero = β₁
      π (suc Y) = toRenameᵗ (ρR e₁) Y

      eπ : ∀ Y → δr δ₁ Y ≡ renameᵗ π (extsᵗ (δr δ) Y)
      eπ zero = refl
      eπ (suc Y) = sym (renameᵗ-comp suc π (δr δ Y))

      eι : ∀ Y → π (extᵗ (toRenameᵗ (ιʷ w)) Y) ≡ toRenameᵗ (ιʷ w₁) Y
      eι zero = refl
      eι (suc Y) = trans (coh e₁ Y) (cong (toRenameᵗ (ιʷ w₁)) (hS Y))

      preC₁ : PreB w₁ (δr δ₁) (extsᵗ (σR h)) C₁′
      pre≡ preC₁ =
        trans (substᵗ-cong C₁′ eπ)
          (trans (sym (renameᵗ-subst π (extsᵗ (δr δ)) C₁′))
            (trans (cong (renameᵗ π) (∀-inj (pre≡ preC)))
              (trans (renameᵗ-comp (extᵗ (toRenameᵗ (ιʷ w))) π
                       (substᵗ (extsᵗ (σR h)) C₁′))
                (renameᵗ-cong (substᵗ (extsᵗ (σR h)) C₁′) eι))))

      preA₁ : PreB w₁ (δr δ₁) (extsᵗ (σR h)) (⇑ᵗ B′)
      pre≡ preA₁ =
        trans (substᵗ-rename _ suc B′)
          (trans (sym (renameᵗ-subst (toRenameᵗ (ρR e₁)) (δr δ) B′))
            (trans (cong (renameᵗ (toRenameᵗ (ρR e₁))) (pre≡ preA))
              (trans (renameᵗ-comp (toRenameᵗ (ιʷ w)) (toRenameᵗ (ρR e₁))
                       (substᵗ (σR h) B′))
                (trans (renameᵗ-cong (substᵗ (σR h) B′)
                         (λ Y → eι (suc Y)))
                  (trans (sym (renameᵗ-comp suc (toRenameᵗ (ιʷ w₁))
                                (substᵗ (σR h) B′)))
                    (cong (renameᵗ (toRenameᵗ (ιʷ w₁)))
                      (sym (substᵗ-shift (σR h) B′))))))))

      -- an old `rvar`'s store name β₀, read in w₁ as `suc β₀`
      rvOld : ∀ {T U} → CL.RvAt w T U (νCR h)
        → CL.RvAt w₁ (renameᵗ suc T) (renameᵗ (toRenameᵗ (ρR e₁)) U)
            (ν̅ᵐ (νCR h))
      rvOld = CL.rvN-at e₁ {νC = νCR h} {νC′ = ν̅ᵐ (νCR h)} suc hS
        (λ β eq → cong (renameᵗ suc) eq) (λ X eq → cong (renameᵗ _) eq)
        (λ β → refl)

      -- the old variables in a future of w₁, from the hypotheses there
      module V {w″} (e″ : w″ ⊒ w₁) (kL : EnvAt (ρL e″) (νL h) (νCL h))
          (kR : EnvAt (ρS e″) (instᵐ (νR h)) (ν̅ᵐ (νCR h)))
        where

        E₂ : w″ ⊒ w
        E₂ = ⊒-trans e″ e₁

        hL : ∀ X → toRenameᵗ (ρL E₂) X ≡ toRenameᵗ (ρL e″) X
        hL X = trans (sym (toRenameᵗ-∘′ (ρL e″) id↪ᵗ X))
          (cong (toRenameᵗ (ρL e″)) (toRename-id-eq X))

        hR : ∀ X → toRenameᵗ (ρS e″) (suc X) ≡ toRenameᵗ (ρS E₂) X
        hR X = trans (cong (toRenameᵗ (ρS e″)) (sym (hS X)))
          (toRenameᵗ-∘′ (ρS e″) (ρS e₁) X)

        kL₁ : EnvAt (ρL E₂) (νL h) (νCL h)
        kL₁ = envAt
          (λ X → trans (cong (evE kL ‼_) (hL X)) (keepE kL X))
          (λ X → trans (cong (evC kL ‼_) (hL X)) (keepC kL X))
          (sealE kL)

        kR₁ : EnvAt (ρS E₂) (νR h) (νCR h)
        kR₁ = sucEnvAt (ρS E₂) hR kR

        aL : Agree (λ X → X) (atE kL₁ (sL h)) (atE kL (sL h))
        aL = agree-ren {ν₂ = evE kL} {ν₃ = evE kL} (toRenameᵗ id↪ᵗ)
          (toRenameᵗ (ρL e″)) (toRenameᵗ (ρL E₂))
          (λ X → cong (νL h ‼_) (toRename-id-eq X)) (keepE kL)
          (keepE kL₁) refl (toRenameᵗ-∘′ (ρL e″) id↪ᵗ)
          (agree-id (sL h) (λ X → cong (νL h ‼_) (toRename-id-eq X)))

        aR = instAgree (ρS E₂) hR kR (sR h)

        lv : ∀ l → renameEntry (ρL E₂) (ρR E₂) l
          ≡ renameEntry (ρL e″) (ρR e″) (renameEntry id↪ᵗ (ρR e₁) l)
        lv l = sym (renameEntry-∘ (ρL e″) id↪ᵗ (ρR e″) (ρR e₁) l)

        var₁ : VarI (rvar Φs) (rvar Φt) d w″
          ((δ₁ ⟪ (λ Z → renameEntry id↪ᵗ (ρR e₁) (ls h Z)) ⟫) ↑ᴵ e″)
          (δ₁ ↑ᴵ e″) (atE kL (sL h)) (sealE kL)
          (atE kR (inst-SubstEnv∼ (sR h))) (sealE kR)
        var₁ = VarI-extRv d w″ (λ Z → lv (ls h Z)) (λ Z → lv (leaf δ Z))
          aL aR (CL.var h E₂ kL₁ kR₁)

        varF₁ : VarI (rvar Φt) (rvar Φs) d w″ (δ₁ ↑ᴵ e″)
          ((δ₁ ⟪ (λ Z → renameEntry id↪ᵗ (ρR e₁) (ls h Z)) ⟫) ↑ᴵ e″)
          (flip-SubstEnv∼ (atE kL (sL h))) (flipˢ (sealE kL))
          (flip-SubstEnv∼ (atE kR (inst-SubstEnv∼ (sR h))))
          (flipˢ (sealE kR))
        varF₁ = VarI-extRv d w″ (λ Z → lv (leaf δ Z)) (λ Z → lv (ls h Z))
          (agree-flip aL) (agree-flip aR) (CL.varF h E₂ kL₁ kR₁)

      -- the hypotheses at the bodies
      h₁ : CastHyp (rvar Φs) (rvar Φt) d w₁ δ₁ ν (instᵐ ν′)
      h₁ = record
        { sL = sL h
        ; eL = eL h
        ; σR = extsᵗ (σR h)
        ; sR = inst-SubstEnv∼ (sR h)
        ; eR = eR₁
        ; ls = λ Z → renameEntry id↪ᵗ (ρR e₁) (ls h Z)
        ; starFree = CL.starFree h
        ; starFreeR = λ
            { zero ne₀ ()
            ; (suc Y) ne₀ eq → CL.starFreeR h Y ne₀ (ren≡★ suc eq) }
        ; okR = sealok-inst (CL.okR h)
        ; igR = ig-inst (CL.igR h)
        ; rvN = λ
            { (inj₁ rv-here) → zero , refl , refl , refl
            ; (inj₂ rv-here) → zero , refl , refl , refl
            ; (inj₁ (rv-rvar y)) → rvOld (CL.rvN h (inj₁ y))
            ; (inj₂ (rv-rvar y)) → rvOld (CL.rvN h (inj₂ y)) }
        ; var = λ e″ kL kR → V.var₁ e″ kL kR
        ; varF = λ e″ kL kR → V.varF₁ e″ kL kR
        }

      -- the right's `V •`, typed at the bodies
      typed : Typedᴿ w₁ (substᵗ (δr (srcI h₁)) C₁′) (Vr •)
      typed = typedᴿ A₀ (pre≡ preC₁) (⊢• typedVr vr)

      -- lemma L at the arrival of the right's run, read at h₁'s source
      module AtRun {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂ : Δ₁ ↪ᵗ Δ₂}
          (st₂ : Steps p₁ χs p₂ ρ₂) where

        open Run w st st₂ using (Gw; e₂; δG)

        eqv : δG (srcI h) ≈ᴵ (srcI h₁ ↑ᴵ e₂)
        δl≡ eqv X =
          trans (sym (renameTy-∘ (ρL e₂) id↪ᵗ (δl δ X)))
            (cong (renameᵗ (toRenameᵗ (ρL e₂))) (renameTy-id (δl δ X)))
        δr≡ eqv zero = cong ＇_ (sym (coh e₂ zero))
        δr≡ eqv (suc Y) = sym (renameTy-∘ (ρR e₂) (ρR e₁) (δr δ Y))
        leaf≡ eqv X = sym (renameEntry-∘ (ρL e₂) id↪ᵗ (ρR e₂) (ρR e₁) (ls h X))

        atRun : ∀ {m s} → RunB d K m s → s ≤ n
          → 𝒱 d m pL Gw (srcI h₁ ↑ᴵ e₂) Vl P
        atRun {m} b s≤n =
          𝒱-resp d m pL Gw eqv
            (L d m π₀ C₁′≢★ w st st₂ vr run vP
              (𝒱-down d (lstage≤ d b s≤n) p w (proj₂ hyp)))

      -- the left value and `Vr •` at the bodies' source
      atBodies : ∀ {s} → s ≤ n → ℰ d s pL w₁ (srcI h₁) Vl (Vr •)
      atBodies s≤n =
        ℰ-runR d pL w₁ vl run vP
          (λ st₂ {m} b → AtRun.atRun st₂ b s≤n)

      -- the casts at the bodies, renamed into a future of w₁
      castL : ∀ {w″} (e″ : w″ ⊒ w₁) (Q : Term (ΔL w″))
        → Q ⟨ renameᵐ⇝ (ρL e″) cL ⟩
          ≡ castˢ (eL (CastHyp-↑ h₁ e″)) (subst∼ (sL (CastHyp-↑ h₁ e″)) c) Q
      castL e″ Q = castRen (ρL e″) (sL h) (eL h) c Q

      castR : ∀ {w″} (e″ : w″ ⊒ w₁) (Q : Term (storeR w″))
        → Q ⟨ renameᵐ⇝ (ρS e″) cR ⟩
          ≡ castˢ (eR (CastHyp-↑ h₁ e″))
              (subst∼ (sR (CastHyp-↑ h₁ e″)) c′) Q
      castR e″ Q =
        trans (cong (castPacked Q)
                (rename⇝-≈ (toRenameᵗ (ρS e″))
                  (renameEnv∼-preserves (ρS e″) (ν̅ᵐ (νCR h))) P′))
          (castRen (ρS e″) (inst-SubstEnv∼ (sR h)) eR₁ c′ Q)
        where
        P′ : cR ≈ᶜ ⌈ subst∼ (inst-SubstEnv∼ (sR h)) c′ ⌉ˢ eR₁
        P′ = inj (≅ᶜ-⟨⟩ˢ blame eR₁ eR₁ refl
          (sr-≅ (substᵗ-shift (σR h) B′)
            (subst∼ (inst-SubstEnv∼ (sR h)) c′)))

      back : ∀ {w″} (e″ : w″ ⊒ w₁) {m w‴} (e‴ : w‴ ⊒ w″) {V V′}
        → 𝒱 d m r′ w‴ ((δ₁ ↑ᴵ e″) ↑ᴵ e‴) V V′
        → 𝒱 d m r w‴ (((δ ↑ᴵ e₁) ↑ᴵ e″) ↑ᴵ e‴) V V′
      back e″ {m} {w‴} e‴ x =
        from (𝒱-ren d m (wkRv {Φ = Φt}) r w‴ (RenI-↑ (RenI-↑ tgt e″) e‴))
          (𝒱-at d m (sym (renameᵗ-id A)) refl r′ (renᵖ wkRv r) w‴ x)

      -- the casts bound around the bodies, the induction hypothesis
      -- between them
      body : ∀ {s} → s ≤ n
        → ℰ d s r w₁ (δ ↑ᴵ e₁) (Vl ⟨ cL ⟩) ((Vr •) ⟨ cR ⟩)
      body {s} s≤n =
        ℰ-bind₂ᵀ d s pL r w₁ {δ₁ = srcI h₁} {δ₂ = δ ↑ᴵ e₁}
          (just (cast cL)) (just (cast cR)) typed (atBodies s≤n)
          (λ {w″} e″ {n″} n″≤s {Ql} {Qr} ql qr x tv →
            ℰ-conv d n″ r′ r w″ (λ w‴ e‴ y → back e″ e‴ y)
              (subst₂ (ℰ d n″ r′ w″ (δ₁ ↑ᴵ e″)) (sym (castL e″ Ql))
                (sym (castR e″ Qr))
                (ih d n″ pL r′ w″ (CastHyp-↑ h₁ e″) (PreB-↑ preC₁ e″)
                  (PreB-↑ preA₁ e″) ql qr (tv , x))))

    -- the row, after the right's instance is known not to be `★`
    main : ℰ d n r w δ (Vl ⟨ cL ⟩) MR
    main with steps (pre w) (bind ★ ∷ [])
    main | Δ₁ , p₁ , ρ₁ , st =
      alloc2 d n r w stepν̅ stepν st (Alloc.body st)
-- The row for a right `ν̅`: any left cast c against the right's
-- `inst c′`, from any source p into the right's `∀` (the right binder's
-- partner found by `path`) to any target r, from the induction
-- hypothesis at c against c′.
rightInstAll : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c : ν ⊢ C ∼ A) ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ `∀ C₁′) (r : Φt ⊢ A ⊑ B′)
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C₁′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((inst c′) B≢★)) Vr)
rightInstAll {B′ = B′} c c′ B≢★ ih p r d n w h preC preA vl vr hyp
    with substᵗ (σR h) B′ ≟Ty ★
rightInstAll {B′ = B′} c ⦃ Anv′ ⦄ ⦃ z′ ⦄ c′ B≢★ ih p r d n w h preC preA
    vl vr hyp | yes eq =
  ⊥-elim (instB★ Anv′ z′ c′ B≢★ (σR h) eq)
rightInstAll {B′ = B′} c c′ B≢★ ih p r d n w h preC preA vl vr hyp
    | no ne
    with inst-value vr (Row.typedVr c c′ B≢★ ih d n p r w h preC preA vl
           vr hyp)
           (Row.nvA c c′ B≢★ ih d n p r w h preC preA vl vr hyp)
           (Row.zA c c′ B≢★ ih d n p r w h preC preA vl vr hyp)
rightInstAll {B′ = B′} c c′ B≢★ ih p r d n w h preC preA vl vr hyp
    | no ne | K , Θ₂ , χs , P , run , vP =
  Row.AtNo.main c c′ B≢★ ih d n p r w h preC preA vl vr hyp ne run vP

-- every row against a right `inst`: the hypothesis at the whole left
-- cast against the right's body, by `rightInstAll`
rightInstRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (c : ν ⊢ C ∼ A)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → Eager c → Eager ((inst c′) B≢★)
  → Below (castSize c + castSize ((inst c′) B≢★))
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ `∀ C₁′) (r : Φt ⊢ A ⊑ B′)
  → CaseAt c ((inst c′) B≢★) p r
rightInstRow c c′ B≢★ e (e-inst e′) ih p r d n =
  rightInstAll c c′ B≢★
    (ih c c′ e e′ (+-monoʳ-< (castSize c) (n<1+n (castSize c′)))) p r d n
