module proof.LR.CaseLInst where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `inst` (case 4), from a source `∀⊑` (X left-only): the right value
--     does not move.  Example: left `(Λ ƛ x) ⟨inst (？X ↦ X!)⟩`, right
--     `ƛ y`, from `∀X.X→X ⊑ ★→★` to `★→★ ⊑ ★→★`.
--   * The left runs `V ⟨ν̅ c⟩ —→ ν:=★. V ⟨c⟩` (`β-ν̅`, pure) and then
--     allocates α := `★` (`ν-step`; counted in `≺` only, `νOnly≺`,
--     `νOnly≻`), arriving at `(V •) ⟨c⟩` in `leftW w t`.  The new
--     name's entry is `no₀`'s, `sealᴸ α ★ D`, D the closure of `★⊑★`;
--     the tag t is the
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

open import Data.Empty using (⊥-elim; ⊥)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; suc; zero)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺;
  sealed⁻; _‼ˢ_; flipˢ; tagVar; projVar; renameᵐ⇝; ν̅ᶜ_; ν̅ᵐ; ev-var-target;
  _♯_) renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; seal)
open import Reduction using (_—→_; β-ν̅; seal-unseal)
open import proof.TermRename using (renameᵗᵐ-id; toRenameᵗ-∘′)
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  keepC; keepE; ren≡★; sealE; 𝒱→only; castRel; CastCaseL; CastHyp; CastHyp-↑;
  CastRel; VarI-ext; _⟪_⟫; agree-id; eL; eR; es; igR; okR; rvN-only; sL; sR;
  srcI; starFree; starFreeR; var; varF; σL; σR; ℰ-conv)
open import proof.LR.Case7Body using (wkAt; PreB-only; Typedᴿ-only; δS; δT)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (entry-≡; ℰ-resp; ℰᵍ-≡; 𝒱-X★; SealedAt;
  sealedL-inv)
open import proof.LR.Expression using (ℰ-bind₂ᵀ; ℰ-stepL; ℰ-value)
open import proof.LR.ConvBase using (stay; step; ℰ-steps?)
open import proof.LR.IdentityCast using (selfO-id)
open import proof.LR.Iff using (from; to)
open import proof.LR.SubstLemma using (RenI; RenI-↑; rleaf; rr≡; 𝒱-ren;
  𝒱-substR)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren; renAfter;
  aself; ato; afrom; acto; acfrom; ren-≅; irr; hrefl)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.CompatLamOnly using (core★; no₀)
open import proof.LR.TyAppReveal using (νOnly≺; νOnly≻)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.StoreSteps using (stay)
open import proof.LR.Clauses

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

-- a cast at evidence moved along an equation of its target
castSR : ∀ {Θ} {μ ν : Env∼ Θ} {A B B′} (eq : B ≡ B′) (c : μ ⊢ A ∼ B)
    (s : SealEnv μ ν) (M : Term Θ)
  → M ⟨ ⌈ subst-right-∼ eq c ⌉ˢ s ⟩ ≡ M ⟨ ⌈ c ⌉ˢ s ⟩
castSR refl c s M = refl

inner : ∀ {Θ} {μ : Env∼ Θ} {A B} {c : μ ⊢ A ⇝ B} {V : Term Θ}
  → Value (V ⟨ c ⟩) → Value V
inner (v 《 i 》) = v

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
-- The new name
------------------------------------------------------------------------

seal-entry : ∀ d k (w : World) {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν)
    {X u v} (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Bns V Vr} → 𝒱ᴿ d k w core★ V Vr
  → SealedAt d k w (sealᴸ X ★ core★)
      (V ⟨ projVar {X = X} s x eq νX (id (＇ X)) Bns ⟩) Vr
seal-entry d k w s kept refl νX () r
seal-entry d k w s sealed⁻ refl νX refl r = (refl , refl) , r
seal-entry d k w s sealed⁺ () νX vX r

-- one left step to the contents
unsealℰ : ∀ d k (w : World) {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml W Vr}
  → Ml —→ W → Value W → Value Vr
  → 𝒱ᴿ d k w core★ W Vr
  → ℰ d k (★⊑★ {Φ = Φ}) w δ Ml Vr
unsealℰ d k w {Φ = Φ} {δ} st vW vr r =
  ℰ-steps? d k (★⊑★ {Φ = Φ}) w {δ} (step st) stay vW vr r

-- the tag at the new name, alone
toNew : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φs ∋ X₀ only) {α}
  → leaf δs X₀ ≡ sealᴸ α ★ core★
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Ans}
  → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s x eq νX (id (＇ α)) Ans ⟩) (λ V → V)
toNew d k w {Φt = Φt} {δs} {δt} o {α} lq s x eq νX vX = castRel go
  where
  go : ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k (X⊑★ o) w δs Vl Vr
    → ℰ d k (★⊑★ {Φ = Φt}) w δt
        (Vl ⟨ tagVar {X = α} s x eq νX (id (＇ α)) _ ⟩) Vr
  go {Vl} {Vr} vl vr a
      with sealedL-inv {Vl = Vl}
          (entry-≡ d k w {Vl = Vl} {Vr} lq (from (𝒱-X★ d k o w {δs}) a))
  go vl vr a | W , (μ , m , refl) , r =
    unsealℰ d k w {Φ = Φt} {δt} (unseal-at s x eq νX vX ⦃ m ⦄ (inner vl))
        (inner vl) vr r

-- the projection at the new name, alone
fromNew : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → leaf δt X₀ ≡ sealᴸ α ★ core★
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Bns}
  → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
      (λ V → V ⟨ projVar {X = α} s x eq νX (id (＇ α)) Bns ⟩) (λ V → V)
fromNew d k w {δt = δt} o lq s x eq νX vX = castRel λ {Vl} {Vr} vl vr a →
  ℰ-value d k (X⊑★ o) w {δt} (seal-value s x eq νX vX vl) vr
    (to (𝒱-X★ d k o w {δt}) (entry-≡ d k w (sym lq)
      (seal-entry d k w s x eq νX vX {V = Vl} {Vr} a)))

------------------------------------------------------------------------
-- The hypotheses under the `inst` binder
------------------------------------------------------------------------

-- the parts of the hypotheses under a left-only binder that do not
-- depend on the bound variable's mode, in a future of `leftW w t`
module Fut {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) {w‴} (e‴ : w‴ ⊒ leftW w t)
    (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

  E : w‴ ⊒ w
  E = ⊒-trans e‴ (leftW⊒ w t)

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
    ≡ leaf ((δT h no t ⟪ entries (δS h no t) ⟫) ↑ᴵ e‴) (suc Z)
  lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

  lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δT h no t ↑ᴵ e‴) (suc Z)
  lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

  -- the new name
  α : TyVar (ΔL w‴)
  α = toRenameᵗ (ρL e‴) zero

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    nw = no₀ w

  hypInst : CastHyp (only Φs) (only Φt) d (leftW w t) (δT h nw t)
    (instᵐ ν) ν′
  hypInst = record
    { σL = extsᵗ (σL h)
    ; sL = inst-SubstEnv∼ (sL h)
    ; eL = sealed⁺ ∷ˢ eL h
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries (δS h nw t)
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
    module V {w‴} (e‴ : w‴ ⊒ leftW w t)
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
  → (∀ {m} → m ≤ n → Σ[ t ∈ Entry (suc (ΔL w)) (ΔR w) ]
       ℰ d m r (leftW w t) (δ ↑ᴼ no₀ w) ((Vl •) ⟨ c₁ ⟩) Vr)
  → ℰ d n r w δ (Vl ⟨ (ν̅ᶜ_ ⦃ Anv ⦄ ⦃ zA ⦄ c₁) ne ⟩) Vr
allocInst ≺ zero r w {Anv = Anv} {zA} ne vl f = ℰ-zero ≺ r w
allocInst ≺ (suc zero) r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≺ zero r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne) (ℰ-zero ≺ r w)
allocInst ≺ (suc (suc m)) r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≺ (suc m) r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne)
    (νOnly≺ m r w (no₀ w) (proj₁ b) vl (proj₂ b))
  where b = f (≤-trans (n≤1+n m) (n≤1+n (suc m)))
allocInst ≻ n r w {Anv = Anv} {zA} ne vl f =
  ℰ-stepL ≻ n r w (β-ν̅ ⦃ Anv = Anv ⦄ ⦃ z∈A = zA ⦄ vl ne)
    (νOnly≻ n r w (no₀ w) (proj₁ b) vl (proj₂ b))
  where b = f ≤-refl

------------------------------------------------------------------------
-- The body
------------------------------------------------------------------------

module Main {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (ih : CastCaseL c)
    (d : Dir) {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′)
    (r : Φt ⊢ B ⊑ C′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)}
    (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  nw = no₀ w

  module Body (t : Entry (suc (ΔL w)) (ΔR w)) where

    W₀ = leftW w t
    h₂ = hypInst h t
    cB = ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)

    RI : RenI (wk-onlyᴿ {Ψ = Φt}) (δ ↑ᴼ nw) (δT h nw t)
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the target `⇑ B` under `only Φt` is B under Φt
    conv : ∀ {w″} (e″ : w″ ⊒ W₀) {m} w′ (e : w′ ⊒ w″) {V V′}
      → 𝒱 d m (wk-onlyᵖ r) w′ ((δT h nw t ↑ᴵ e″) ↑ᴵ e) V V′
      → 𝒱 d m r w′ (((δ ↑ᴼ nw) ↑ᴵ e″) ↑ᴵ e) V V′
    conv e″ {m} w′ e a =
      from (𝒱-ren d m wk-onlyᴿ r w′ (RenI-↑ (RenI-↑ RI e″) e))
        (from (𝒱-substR d m (renameᵗ-id C′) (renᵖ wk-onlyᴿ r) w′)
          a)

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
  body : ∀ {N m} (le : m ≤ N) → Only d N p₁ w (srcI h) Vl Vr
    → Σ[ t ∈ Entry (suc (ΔL w)) (ΔR w) ]
        ℰ d m r (leftW w t) (δ ↑ᴼ nw)
          ((Vl •) ⟨ ⌈ subst-right-∼ (substᵗ-shift (σL h) B)
                       (subst∼ (inst-SubstEnv∼ (sL h)) c) ⌉ˢ
                     (sealed⁺ ∷ˢ eL h) ⟩) Vr
  body {m = m} le f =
    t , ℰᵍ-≡ (sym (castSR (substᵗ-shift (σL h) B)
                 (subst∼ (inst-SubstEnv∼ (sL h)) c) (sealed⁺ ∷ˢ eL h)
                 (Vl •)))
          refl (Body.core t cl)
    where
    tr = f (⊒-refl w) le nw
    t = proj₁ tr
    hs : extOnlyI (entryᴼ nw) ((srcI h ↑ᴵ ⊒-refl w) ↑ᴼ nw)
      ≡ srcI (hypInst h t)
    hs = (cong (extOnlyI _) (cong (_↑ᴼ nw) (↑ᴵ-refl {w = w} (srcI h))))
    cl = ℰ-resp d m p₁ (leftW w t) hs
      (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr))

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
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) ((inst c) B≢★)) Vl) Vr
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    with substᵗ (σL h) B ≟Ty ★
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (σL h) eq)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne =
  allocInst d n r w ne vl
    (λ le → Main.body c ih d p₁ r w h pC (proj₁ hyp) le
      (𝒱→only d n a z p₁ w (proj₂ hyp)))
