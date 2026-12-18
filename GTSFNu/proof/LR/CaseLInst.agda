module proof.LR.CaseLInst where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `inst` (case 4), from a source `∀⊑` (X left-only): the right value
--     does not move.  Example: left `(Λ ƛ x) ⟨inst (？X ↦ X!)⟩`, right
--     `ƛ y`, from `∀X.X→X ⊑ ★→★` to `★→★ ⊑ ★→★`.
--   * The left runs `V ⟨ν̅ c⟩ —→ ν:=★. V ⟨c⟩` (`β-ν̅`, pure) and then
--     allocates α := `★` (`ν-step`; counted in `≺` only, `νOnly≺`,
--     `νOnly≻`), arriving at `(V •) ⟨c⟩` in `onlyW w no t`.  The new
--     name's entry is `no₀`'s, `seals α [] [] (★⊑★)`; the tag t is the
--     source clause's at that name (fix A+, notes/step2-f2-options.md).
--   * The induction hypothesis is at the body c itself, under the
--     hypotheses `hypInst`: the bound variable is the new name, of mode
--     `X∼★`, sealed (`sealed⁺`).  Its tag `α!` embeds as the unseal
--     `α♭`, and `W ⟨α♯⟩ ⟨α♭⟩ —→ W` gives back the entry's contents at
--     `★⊑★` (`toNew`); flipped, its projection embeds as the seal `α♯`
--     (`fromNew`).  The old variables are the hypotheses' own
--     (`VarI-ext`).
--   * The target `⇑ B` under `only Φt` is B under `Φt` with the new
--     name dropped (`Body.conv`, by `𝒱-ren` at `wk-onlyᴿ`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺;
  sealed⁻; _‼ˢ_; flipˢ; tagVar; projVar; renameᵐ⇝; ev-var-target; _♯_;
  ν̅ᶜ_; ν̅ᵐ) renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; ν:=_∙_⟨_⟩; _《_》;
  seal)
open import Reduction using (_—→_; β-ν̅; seal-unseal)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; onlyW⊒;
  renameEntry-∘)
open import proof.LR.InterpProps using (ℰᵍ-≡; _≈ᴵ_; ≈ᴵ-trans; ℰ-resp;
  ↑ᴵ-refl; ↑ᴵ-resp; ↑ᴼ-resp; extOnlyI-resp; entry-≡; 𝒱-resp)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (ℰ-zero; sealedL-inv)
open import proof.LR.IdentityCast using (toℰ; selfO-id)
open import proof.LR.SubstLemma using (to; from; 𝒱-X★; 𝒱-ren; 𝒱-substR;
  RenI; rl≡; rr≡; rleaf; RenI-↑)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; agree-ren; agree-flip; ren-≅; irr; hrefl)
open import proof.LR.CastLemma using (okR; igR; rvN-only)
open import proof.LR.CastLemma using (CastCaseL; CastHyp; sL; sR; σR; eL;
  eR; ls; starFree; starFreeR; var; varF; srcI; castˢ; CastRel; EnvAt;
  envAt; evE; evC; keepE; keepC; sealE; atE; VarI-ext; CastHyp-↑; ren≡★;
  _⟪_⟫; ★⊑★-at; ℰ-conv; nv⊑var; agree-id)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (𝒱→only; wkAt; δT; δS; δB; δB≈;
  srcOnly≈; PreB-only; Typedᴿ-only)
open import proof.LR.CompatLamOnly using (no₀)
open import proof.LR.TyAppReveal using (νOnly≺; νOnly≻; entrySealL)
open import proof.LR.RevealSubst using (G→allOnly)
open import proof.TypeInTermSubst using (toRename-id-eq; renameᵗ-id)
open import proof.TermRename using (toRenameᵗ-∘′)

------------------------------------------------------------------------
-- Shapes
------------------------------------------------------------------------

-- the body of an `inst` does not cast into a variable, so its target,
-- not `★`, is not read as `★`
instB★ : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ} {Θ}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → B ≢ ★
  → (σ : Δ ⇒ˢ Θ) → substᵗ σ B ≡ ★ → ⊥
instB★ {B = ★} nv z c ne σ eq = ne refl
instB★ {B = ＇ X} nv z c ne σ eq =
  ev-var-target c (nonvar-occurs-nonstar nv z) nv
instB★ {B = ‵ ι} nv z c ne σ ()
instB★ {B = B₁ ⇒ B₂} nv z c ne σ ()
instB★ {B = `∀ B₁} nv z c ne σ ()

-- a type below a base type has no variables
⊑ι-closed : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A ι} → Φ ⊢ A ⊑ ‵ ι
  → ∀ {X} → X ∈ᵗ A → ⊥
⊑ι-closed ι⊑ι ()
⊑ι-closed (∀⊑ Anv z p) (∈-all x) = ⊑ι-closed p x
⊑ι-closed (∀⊑ᴸ y Anv z p) (∈-all x) = ⊑ι-closed p x

-- the source's left-only clause, or stage 0 (`≻` into `★`)
onlyOr0 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A C′} (a : NonVar A)
    (z : zero ∈ᵗ A) (p : only Φ ⊢ A ⊑ C′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒱 d n (∀⊑ a z p) w δ Vl Vr → allOnly d n p w δ Vl Vr ⊎ n ≡ zero
onlyOr0 ≺ n {C′ = ★} a z p w (i , f) = inj₁ f
onlyOr0 ≻ zero {C′ = ★} a z p w g = inj₂ refl
onlyOr0 ≻ (suc k) {C′ = ★} a z p w (i , g) =
  inj₁ (G→allOnly a z p k w g)
onlyOr0 d n {C′ = ＇ Y} a z p w v = ⊥-elim (nv⊑var p a)
onlyOr0 d n {C′ = ‵ ι} a z p w v = ⊥-elim (⊑ι-closed p z)
onlyOr0 d n {C′ = C₁ ⇒ C₂} a z p w v =
  inj₁ (𝒱→only d n a z p (λ ()) w v)
onlyOr0 d n {C′ = `∀ C₁} a z p w v = inj₁ (𝒱→only d n a z p (λ ()) w v)

-- a cast at evidence moved along an equation of its target
castSR : ∀ {Θ} {μ ν : Env∼ Θ} {A B B′} (eq : B ≡ B′) (c : μ ⊢ A ∼ B)
    (s : SealEnv μ ν) (M : Term Θ)
  → M ⟨ ⌈ subst-right-∼ eq c ⌉ˢ s ⟩ ≡ M ⟨ ⌈ c ⌉ˢ s ⟩
castSR refl c s M = refl

inner : ∀ {Θ} {μ : Env∼ Θ} {A B} {c : μ ⊢ A ⇝ B} {V : Term Θ}
  → Value (V ⟨ c ⟩) → Value V
inner (v 《 i 》) = v

------------------------------------------------------------------------
-- The new name
------------------------------------------------------------------------

-- `★` against `★`: the new name's contents
core★ : ∀ {ΘL ΘR} → Desc ΘL ΘR
core★ = desc (★⊑★ {Φ = []}) []ᵛ []ᵛ

-- the tag at the new name is an unseal
unseal-at : ∀ {Θ} {μ ν μ₀ : Env∼ Θ} (s : SealEnv μ ν) {X u v}
    (x : Sealed u v) (eq : u ≡ X∼★) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Ans} ⦃ m : μ₀ ‼ X ≡ X♯ ⦄ {W : Term Θ} → Value W
  → W ⟨ _♯_ {μ = μ₀} X ★ ⦃ m ⦄ ⟩
      ⟨ tagVar {X = X} s x eq νX (id (＇ X)) Ans ⟩ —→ W
unseal-at s kept refl νX () vW
unseal-at s sealed⁺ refl νX refl vW = seal-unseal ⦃ m′ = νX ⦄ vW
unseal-at s sealed⁻ () νX vX vW

-- the projection at the new name is a seal
seal-value : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {X u v}
    (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Bns} {V : Term Θ} → Value V
  → Value (V ⟨ projVar {X = X} s x eq νX (id (＇ X)) Bns ⟩)
seal-value s kept refl νX () v
seal-value s sealed⁻ refl νX refl v = v 《 seal ⦃ m = νX ⦄ 》
seal-value s sealed⁺ () νX vX v

seal-entry : ∀ d k (w : World) {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν)
    {X u v} (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Bns V Vr} → contents d k w (modeOf {ΔR w} d []) core★ V Vr
  → entry d k w (seals X [] [] core★)
      (V ⟨ projVar {X = X} s x eq νX (id (＇ X)) Bns ⟩) Vr
seal-entry d k w s kept refl νX () r
seal-entry d k w s sealed⁻ refl νX refl r = (refl , refl) , r
seal-entry d k w s sealed⁺ () νX vX r

-- related `★` values are the contents
toContents : ∀ d k (w : World) {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V Vr}
  → 𝒱 d k (★⊑★ {Φ = Φ}) w δ V Vr
  → contents d k w (modeOf {ΔR w} d []) core★ V Vr
toContents ≺ zero w r = tt
toContents ≺ (suc k) w {Φ = Φ} {δ} {V} {Vr} r =
  𝒱-down ≺ (n≤1+n k) (★⊑★ {Φ = Φ}) w {δ} {V} {Vr} r
toContents ≻ zero w r = tt
toContents ≻ (suc k) w r = r

-- one left step to the contents
unsealℰ : ∀ d k (w : World) {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml W Vr}
  → Ml —→ W → Value W → Value Vr
  → contents d k w (modeOf {ΔR w} d []) core★ W Vr
  → ℰ d k (★⊑★ {Φ = Φ}) w δ Ml Vr
unsealℰ ≺ zero w st vW vr r = ℰ-zero ≺ ★⊑★ w
unsealℰ ≺ (suc k) w st vW vr r =
  ℰ-stepL ≺ k ★⊑★ w st (ℰ-value ≺ k ★⊑★ w vW vr r)
unsealℰ ≻ zero w st vW vr r = ℰ-zero ≻ ★⊑★ w
unsealℰ ≻ (suc k) w st vW vr r =
  ℰ-stepL ≻ (suc k) ★⊑★ w st (ℰ-value ≻ (suc k) ★⊑★ w vW vr r)

-- the tag at the new name, alone
toNew : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φs ∋ X₀ only) {α}
  → leaf δs X₀ ≡ seals α [] [] core★
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Ans}
  → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s x eq νX (id (＇ α)) Ans ⟩) (λ V → V)
toNew d k w o {α} lq s x eq νX vX vl vr a
    with sealedL-inv (entrySealL {α = α} {R = ★}
           {P = contents d k w (modeOf {ΔR w} d []) core★} (λ r → r)
           (entry-≡ d k w lq (from (𝒱-X★ d k o w) a)))
toNew d k w o {α} lq s x eq νX vX vl vr a
    | W , (μ , m , refl) , r =
  unsealℰ d k w (unseal-at s x eq νX vX ⦃ m ⦄ (inner vl)) (inner vl) vr r

-- the projection at the new name, alone
fromNew : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → leaf δt X₀ ≡ seals α [] [] core★
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Bns}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
      (λ V → V ⟨ projVar {X = α} s x eq νX (id (＇ α)) Bns ⟩) (λ V → V)
fromNew d k w {Φs = Φs} {δs = δs} o lq s x eq νX vX vl vr a =
  ℰ-value d k (X⊑★ o) w (seal-value s x eq νX vX vl) vr
    (to (𝒱-X★ d k o w) (entry-≡ d k w (sym lq)
      (seal-entry d k w s x eq νX vX
        (toContents d k w {Φ = Φs} {δ = δs} a))))

------------------------------------------------------------------------
-- Environments under an `inst` binder
------------------------------------------------------------------------

-- an environment's `inst` extension has the environment's casts, shifted
agree-inst : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = instᵐ νE} suc (λ Y → refl) s)
      (inst-SubstEnv∼ s)
aself (agree-inst s) X = hrefl
ato (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

module _ {Θ Θ′} {νE νC : Env∼ Θ} {ρ : suc Θ ↪ᵗ Θ′} (π : Θ ↪ᵗ Θ′)
    (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (instᵐ νE) (ν̅ᵐ νC)) where

  -- the old variables keep their modes along π
  instEnvAt : EnvAt π νE νC
  instEnvAt = envAt
    (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
    (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
    (sealE k)

  instAgree : ∀ {Δ} {μ : Env∼ Δ} {σ} (s : SubstEnv∼ μ νE σ)
    → Agree suc (atE instEnvAt s) (atE k (inst-SubstEnv∼ s))
  instAgree s = agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ)
    (toRenameᵗ π) (λ Y → refl) (keepE k) (keepE instEnvAt) refl hπ
    (agree-inst s)

------------------------------------------------------------------------
-- The hypotheses under the `inst` binder
------------------------------------------------------------------------

-- the parts of the hypotheses under a left-only binder that do not
-- depend on the bound variable's mode, in a future of `onlyW w no t`
module Fut {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (no : NewOnly w)
    (t : Tag (suc (ΔL w)) (ΔR w)) {w‴} (e‴ : w‴ ⊒ onlyW w no t)
    (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

  E : w‴ ⊒ w
  E = ⊒-trans e‴ (onlyW⊒ w no t)

  private
    hR : ∀ Y → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y) ≡ toRenameᵗ (ρS E) Y
    hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

    kid : ∀ Y → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y ≡ CastHyp.νR h ‼ Y
    kid Y = cong (CastHyp.νR h ‼_) (toRename-id-eq Y)

  kR₁ : EnvAt (ρS E) (CastHyp.νR h) (CastHyp.νCR h)
  kR₁ = envAt
    (λ Y → trans (cong (evE kR ‼_)
        (trans (sym (hR Y)) (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y))))
      (keepE kR Y))
    (λ Y → trans (cong (evC kR ‼_)
        (trans (sym (hR Y)) (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y))))
      (keepC kR Y))
    (sealE kR)

  aR : Agree (λ Y → Y) (atE kR₁ (sR h)) (atE kR (sR h))
  aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
    (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E)) kid (keepE kR) (keepE kR₁)
    refl hR (agree-id (sR h) kid)

  lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
    ≡ leaf ((δB h no t ⟪ leaf (δS h no t) ⟫) ↑ᴵ e‴) (suc Z)
  lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (ls h Z))

  lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δB h no t ↑ᴵ e‴) (suc Z)
  lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (leaf δ Z))

  -- the new name
  α : TyVar (ΔL w‴)
  α = toRenameᵗ (ρL e‴) zero

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (t : Tag (suc (ΔL w)) (ΔR w)) where

  private
    nw = no₀ w

  hypInst : CastHyp (only Φs) (only Φt) d (onlyW w nw t) (δB h nw t)
    (instᵐ ν) ν′
  hypInst = record
    { sL = inst-SubstEnv∼ (sL h)
    ; eL = sealed⁺ ∷ˢ eL h
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; ls = leaf (δS h nw t)
    ; starFree = λ
        { zero ne ()
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvN-only h
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ onlyW w nw t)
        (kL : EnvAt (ρL e‴) (instᵐ (CastHyp.νL h)) (ν̅ᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      open Fut h nw t e‴ kR

      kL₁ : EnvAt (ρL E) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = instEnvAt (ρL E) (wkAt (ρL e‴)) kL

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (inst-SubstEnv∼ (sL h)))
      aL = instAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)

      vF : flipᵐ (evC kL) ‼ α ≡ X♯
      vF = trans (flipᵐ-‼ (evC kL) α) (cong flipVar∼ (keepC kL zero))

      var₂ = VarI-ext d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl to★-dynamic →
          toNew d k w‴ only-here refl (sealE kL) (sealE kL ‼ˢ α) _ refl
            (keepC kL zero) })
        (λ k → λ { refl () })

      varF₂ = VarI-ext d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → selfO-id d k only-here only-here w‴ refl)
        (λ k → λ { refl () })
        (λ k → λ { refl from★-dynamic →
          fromNew d k w‴ only-here refl (flipˢ (sealE kL))
            (flipˢ (sealE kL) ‼ˢ α) _ refl vF })

------------------------------------------------------------------------
-- The allocation
------------------------------------------------------------------------

-- `β-ν̅`, then the left's allocation of the new name
allocInst : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {C C′} (r : Φ ⊢ C ⊑ C′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {μ : Env∼ (ΔL w)}
    {Al : Ty (suc (ΔL w))} {Bl : Ty (ΔL w)} {c₁ : ν̅ᵐ μ ⊢ Al ⇝ ⇑ᵗ Bl}
    {Anv : NonVar Al} {zA : zero ∈ᵗ Al} (ne : Bl ≢ ★) {Vl Vr}
  → Value Vl
  → (∀ {m} → m ≤′ n → Σ[ t ∈ Tag (suc (ΔL w)) (ΔR w) ]
       ℰ d m r (onlyW w (no₀ w) t) (δ ↑ᴼ no₀ w) ((Vl •) ⟨ c₁ ⟩) Vr)
  → ℰ d n r w δ (Vl ⟨ (ν̅ᶜ_ ⦃ Anv ⦄ ⦃ zA ⦄ c₁) ne ⟩) Vr
allocInst ≺ zero r w {Anv = Anv} {zA} ne vl f = ℰ-zero ≺ r w
allocInst ≺ (suc zero) r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≺ zero r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne) (ℰ-zero ≺ r w)
allocInst ≺ (suc (suc m)) r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≺ (suc m) r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne)
    (νOnly≺ m r w (no₀ w) (proj₁ b) vl (proj₂ b))
  where b = f (≤′-step (≤′-step ≤′-refl))
allocInst ≻ n r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≻ n r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne)
    (νOnly≻ n r w (no₀ w) (proj₁ b) vl (proj₂ b))
  where b = f ≤′-refl

------------------------------------------------------------------------
-- The body
------------------------------------------------------------------------

module Main {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (ih : CastCaseL c)
    (d : Dir) {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′)
    (r : Φt ⊢ B ⊑ C′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)}
    (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  nw = no₀ w

  module Body (t : Tag (suc (ΔL w)) (ΔR w)) where

    W₀ = onlyW w nw t
    h₂ = hypInst h t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)

    RI : RenI (wk-onlyᴿ {Ψ = Φt}) (δ ↑ᴼ nw) (δT h nw t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the target `⇑ B` under `only Φt` is B under Φt
    conv : ∀ {w″} (e″ : w″ ⊒ W₀) {m} w′ (e : w′ ⊒ w″) {V V′}
      → 𝒱 d m (wk-onlyᵖ r) w′ ((δB h nw t ↑ᴵ e″) ↑ᴵ e) V V′
      → 𝒱 d m r w′ (((δ ↑ᴼ nw) ↑ᴵ e″) ↑ᴵ e) V V′
    conv e″ {m} w′ e a =
      from (𝒱-ren d m wk-onlyᴿ r w′ (RenI-↑ (RenI-↑ RI e″) e))
        (from (𝒱-substR d m (renameᵗ-id C′) (renᵖ wk-onlyᴿ r) w′)
          (𝒱-resp d m (wk-onlyᵖ r) w′
            (↑ᴵ-resp (↑ᴵ-resp (δB≈ h nw t) e″) e) a))

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} {Ql Qr} → Value Ql → Value Qr
      → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r w″ ((δ ↑ᴼ nw) ↑ᴵ e″) (Ql ⟨ renameᵐ⇝ (ρL e″) cB ⟩) Qr
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰ-conv d k (wk-onlyᵖ r) r w″ (conv e″)
        (ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql)) refl
          (ih d k p₁ (wk-onlyᵖ r) w″ (CastHyp-↑ h₂ e″)
            (PreB-↑ (PreB-only h nw t preC) e″) ql qr (tq , q)))

    core : ∀ {s} → ℰ d s p₁ W₀ (srcI h₂) (Vl •) Vr
      → ℰ d s r W₀ (δ ↑ᴼ nw) ((Vl •) ⟨ cB ⟩) Vr
    core {s} cl =
      ℰ-bind₂ᵀ d s p₁ r W₀ {δ₁ = srcI h₂} {δ₂ = δ ↑ᴼ nw}
        (just (cast cB)) nothing
        (Typedᴿ-only h nw t {B = C′} tyR) cl
        (λ e″ k≤ → K e″)

  -- the source clause at the new name, its tag, and the body
  body : ∀ {N m} (le : m ≤′ N) → allOnly d N p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) (ΔR w) ]
        ℰ d m r (onlyW w nw t) (δ ↑ᴼ nw)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (δl δ) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (sealed⁺ ∷ˢ eL h) ⟩) Vr
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (δl δ) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          refl (Body.core t cl)
    where
    tr = f (⊒-refl w) le nw
    t = proj₁ tr
    hs : extOnlyI (＇ zero) (entryᴼ nw) ((srcI h ↑ᴵ ⊒-refl w) ↑ᴼ nw)
      ≈ᴵ srcI (hypInst h t)
    hs = ≈ᴵ-trans (extOnlyI-resp (↑ᴼ-resp (↑ᴵ-refl {w = w} (srcI h)) nw))
      (srcOnly≈ h nw t)
    cl = ℰ-resp d m p₁ (onlyW w nw t) hs
      (toℰ d le p₁ (onlyW w nw t)
        (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr)))

------------------------------------------------------------------------
-- Case 4
------------------------------------------------------------------------

-- case 4: a left `inst` alone, from a source `∀⊑` (X left-only)
caseLInst : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (a : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (r : Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) ((inst c) B≢★)) Vl) Vr
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    with substᵗ (δl δ) B ≟Ty ★
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (δl δ) eq)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne with onlyOr0 d n a z p₁ w (proj₂ hyp)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne | inj₁ f =
  allocInst d n r w ne vl
    (λ le → Main.body c ih d p₁ r w h pC (proj₁ hyp) le f)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne | inj₂ refl = ℰ-zero d r w
