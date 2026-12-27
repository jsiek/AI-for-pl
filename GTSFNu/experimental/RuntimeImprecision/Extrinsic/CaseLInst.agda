module experimental.RuntimeImprecision.Extrinsic.CaseLInst where

-- File Charter:
--   * `proof.LR.CaseLInst` over runtime imprecision: the
--     definitions there that depend on worlds or interpretations.  The
--     others are imported.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤′_; suc; zero; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using ()
  renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Relation.Nullary using (no; yes)
open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺;
  sealed⁻; _‼ˢ_; flipˢ; tagVar; projVar; renameᵐ⇝; ν̅ᶜ_; ν̅ᵐ)
  renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _•; _⟨_⟩)
open import Reduction using (_—→_; β-ν̅)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Precision
open import proof.TypeInTermSubst using (renameᵗ-id; toRename-id-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  keepC; keepE; nv⊑var; ren≡★; sealE)
open import experimental.RuntimeImprecision.Extrinsic.CastLemma using (
  CastCaseL; CastHyp; CastHyp-↑; CastRel; VarI-ext; _⟪_⟫; agree-id; eL; eR; es;
  igR; okR; rvN-only; sL; sR; srcI; starFree; starFreeR; var; varF; σL; σR;
  ℰ-conv)
open import proof.LR.Case7Body using (wkAt)
open import experimental.RuntimeImprecision.Extrinsic.Case7Body using (
  PreB-only; Typedᴿ-only; δS; δT; 𝒱→only)
open import proof.LR.PrecisionSubst using (renᵖ; wk-onlyᴿ; wk-onlyᵖ)
open import proof.LR.Desc using (tt)
open import proof.LR.Relation using (Dir; ≺; ≻)
open import proof.LR.Frame using (cast)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  entry-≡; ℰ-resp; ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-bind₂ᵀ; ℰ-stepL; ℰ-value)
open import proof.LR.ConvBase using (sealedL-inv)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.IdentityCast using (
  selfO-id; toℰ)
open import proof.LR.SubstLemma using (from; to)
open import experimental.RuntimeImprecision.Extrinsic.SubstLemma using (RenI;
  RenI-↑; rleaf; rr≡; 𝒱-X★; 𝒱-ren; 𝒱-substR)
open import experimental.RuntimeImprecision.Extrinsic.ConvLemma using (PreB;
  PreB-↑)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import experimental.RuntimeImprecision.Extrinsic.CompatLamOnly using (
  core★; no₀)
open import experimental.RuntimeImprecision.Extrinsic.TyAppReveal using (
  entrySealL; νOnly≺; νOnly≻)
open import experimental.RuntimeImprecision.Extrinsic.RevealSubst using (
  G→allOnly)
open import proof.LR.CaseLInst using (castSR; inner; instAgree; instB★;
  instEnvAt; seal-value; unseal-at; ⊑ι-closed)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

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

------------------------------------------------------------------------
-- The new name
------------------------------------------------------------------------

seal-entry : ∀ d k (w : World) {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν)
    {X u v} (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v) → v ≡ X♯
  → ∀ {Bns V Vr} → 𝒟 d k w core★ V Vr
  → ℰnt d k w (sealᴸ X ★ core★)
      (V ⟨ projVar {X = X} s x eq νX (id (＇ X)) Bns ⟩) Vr
seal-entry d k w s kept refl νX () r
seal-entry d k w s sealed⁻ refl νX refl r = (refl , refl) , r
seal-entry d k w s sealed⁺ () νX vX r

-- related `★` values are the contents
toContents : ∀ d k (w : World) {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V Vr}
  → 𝒱 d k (★⊑★ {Φ = Φ}) w δ V Vr
  → 𝒟 d k w core★ V Vr
toContents ≺ zero w r = tt
toContents ≺ (suc k) w {Φ = Φ} {δ} {V} {Vr} r =
  𝒱-down ≺ (n≤1+n k) (★⊑★ {Φ = Φ}) w {δ} {V} {Vr} r
toContents ≻ zero w r = tt
toContents ≻ (suc k) w r = r

-- one left step to the contents
unsealℰ : ∀ d k (w : World) {Δ Δ′} {Φ : Corr Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml W Vr}
  → Ml —→ W → Value W → Value Vr
  → 𝒟 d k w core★ W Vr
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
  → leaf δs X₀ ≡ sealᴸ α ★ core★
  → ∀ {μ ν : Env∼ (ΔL w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X♯ → ∀ {Ans}
  → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
      (λ V → V ⟨ tagVar {X = α} s x eq νX (id (＇ α)) Ans ⟩) (λ V → V)
toNew d k w o {α} lq s x eq νX vX vl vr a
    with sealedL-inv (entrySealL {d} {k} {w}
           (entry-≡ d k w lq (from (𝒱-X★ d k o w) a)))
toNew d k w o {α} lq s x eq νX vX vl vr a
    | W , (μ , m , refl) , r =
  unsealℰ d k w (unseal-at s x eq νX vX ⦃ m ⦄ (inner vl)) (inner vl) vr r

-- the projection at the new name, alone
fromNew : ∀ d k w {Δ Δ′} {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {X₀} (o : Φt ∋ X₀ only) {α}
  → leaf δt X₀ ≡ sealᴸ α ★ core★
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
  → (∀ {m} → m ≤′ n → Σ[ t ∈ Entry (suc (ΔL w)) (ΔR w) ]
       ℰ d m r (leftW w t) (δ ↑ᴼ no₀ w) ((Vl •) ⟨ c₁ ⟩) Vr)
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
          (a))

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
    cl = ℰ-resp d m p₁ (leftW w t) hs (toℰ d le p₁ (leftW w t)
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
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) ((inst c) B≢★)) Vl) Vr
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    with substᵗ (σL h) B ≟Ty ★
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (σL h) eq)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne with onlyOr0 d n a z p₁ w (proj₂ hyp)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne | inj₁ f =
  allocInst d n r w ne vl
    (λ le → Main.body c ih d p₁ r w h pC (proj₁ hyp) le f)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne | inj₂ refl = ℰ-zero d r w
