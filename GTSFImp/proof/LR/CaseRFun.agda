module proof.LR.CaseRFun where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `↦`,
--     from `⇒⊑⇒` to `⇒⊑⇒` (`caseFunR`): `proof.LR.CastCases2`, `case↦↦`,
--     with the left's cast absent.  The right proxy is a value; applied,
--     only the right takes `β-⇒` (counted in `≻`: adding a right step
--     costs nothing, `ℰ-stepR≤`), then the hypothesis at the domain cast
--     (at `flipHypR`, from the target to the source), the left function
--     against the right one (`app-core`), and the hypothesis at the
--     codomain cast, in the application's future (`CastHypR-↑`).
--   * Example: left `ƛ x`, right `(ƛ y) ⟨(ℕ!) ↦ (？ℕ)⟩`, from
--     `ℕ→ℕ ⊑ ★→★` to `ℕ→ℕ ⊑ ℕ→ℕ`; at the argument 3 the right runs
--     `β-⇒`, `3 ⟨ℕ!⟩`, `β`, `tag-untag` to 3, the left `β` to 3.

open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; ≤′-refl)
open import Data.Nat.Properties using (≤-trans; ≤′⇒≤)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _·_; renameᵗᵐ; _《_》;
  fun; ⊢⟨⟩; ⊢·)
open import Reduction using (β-⇒)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.InterpProps using (ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Monotone using (𝒱≤-cast; 𝒱-down; funRel-mono;
  funRel-down)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; Typedᴿ-mono)
open import proof.LR.ConvBase using (app-core)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; pre-typed)
open import proof.LR.IdentityCast using (fromℰ)
open import proof.LR.IdentityCastR using (ℰ-stepR≤)
open import proof.LR.CastCases2 using (to⇒; from⇒; castRen; PreB-dom;
  PreB-cod; typedCast)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRHyp using (flipHypR; CastHypR-↑)

caseFunR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C C′ D D′ : Ty Δ′}
    (c′ : flipᵐ ν′ ⊢ C′ ∼ C) (d′ : ν′ ⊢ D ∼ D′)
  → CastCaseR c′ → CastCaseR d′
  → ∀ dr n {Δ} {Φs Φt : Corr Δ Δ′} {A B}
      (p₁ : Φs ⊢ A ⊑ C) (p₂ : Φs ⊢ B ⊑ D)
      (r₁ : Φt ⊢ A ⊑ C′) (r₂ : Φt ⊢ B ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt dr w δ ν′)
  → PreB w (δr δ) (σR h) (C ⇒ D) → PreB w (δr δ) (σR h) (C′ ⇒ D′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ dr n (⇒⊑⇒ p₁ p₂) w (srcIR h) Vl Vr
  → ℰ dr n (⇒⊑⇒ r₁ r₂) w δ Vl (Vr ⟨ subst∼ (sR h) (c′ ↦ d′) ⟩)
caseFunR {C = C} {C′} {D} c′ d′ ihc ihd dr n p₁ p₂ r₁ r₂ w {δ} h pC pA
    {Vl} {Vr} vl vr (t , f) =
  ℰ-value dr n (⇒⊑⇒ r₁ r₂) w vl (vr 《 fun 》) (to⇒ dr g)
  where
  f′ = from⇒ dr f

  g : funRel dr n r₁ r₂ w δ Vl (Vr ⟨ subst∼ (sR h) (c′ ↦ d′) ⟩)
  g {w′} e {n′} le Wl Wr wl wr a tW =
    ℰᵍ-≡ refl (sym (cong (_· Wr) (castRen (ρS e) (sR h) (c′ ↦ d′) Vr′)))
      (fromℰ dr le r₂ w′
        (ℰ-stepR≤ dr n′ r₂ w′ (β-⇒ vr′ wr) (λ {s} s≤ →
          ℰ-bind₂ᵀ dr s p₂ r₂ w′ {δ₁ = δ′s} {δ₂ = δ′} nothing
            (just (cast dR)) tApp
            (app-core dr s p₁ p₂ w′ vl′ vr′ nothing nothing tU
              (inner s≤) (funAt s≤)
              (λ e″ k≤ ql qr r → ℰ-value dr _ p₂ _ ql qr r))
            (Kd s))))
    where
    δ′ = δ ↑ᴵ e
    δ′s = srcIR h ↑ᴵ e
    h′ = CastHypR-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    cR = subst∼ (sR (flipHypR h′)) c′
    dR = subst∼ (sR h′) d′

    pC′ = PreB-↑ pC e
    pA′ = PreB-↑ pA e
    pCdom = PreB-dom pC′
    pCcod = PreB-cod pC′
    pAdom = PreB-dom pA′
    pAcod = PreB-cod pA′

    tU : Typedᴿ w′ (substᵗ (δr δ′) C) (Wr ⟨ cR ⟩)
    tU = typedCast pAdom pCdom tW cR

    tF : Typedᴿ w′ (substᵗ (δr δ′) (C ⇒ D)) Vr′
    tF = Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) (C ⇒ D))
      (Typedᴿ-mono e t)

    tApp : Typedᴿ w′ (substᵗ (δr δ′) D) (Vr′ · (Wr ⟨ cR ⟩))
    tApp = typedᴿ (substᵗ (σR h′) D) (pre≡ pCcod)
      (⊢· (pre-typed pC′ tF) (⊢⟨⟩ (pre-typed pAdom tW) cR))

    inner : ∀ {s} → s ≤ n′ → ℰ dr s p₁ w′ δ′s Wl (Wr ⟨ cR ⟩)
    inner {s} s≤ =
      ihc dr s r₁ p₁ w′ (flipHypR h′) pAdom pCdom wl wr
        (tW , 𝒱-down dr s≤ r₁ w′ (good h′)
                (𝒱≤-cast dr le ≤′-refl r₁ w′ a))

    funAt : ∀ {s} → s ≤ n′ → funRel dr s p₁ p₂ w′ δ′s Vl′ Vr′
    funAt s≤ = funRel-down dr (≤-trans s≤ (≤′⇒≤ le)) p₁ p₂ w′
      (funRel-mono dr n p₁ p₂ e f′)

    Kd : ∀ s {w″} (e″ : w″ ⊒ w′) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 dr k p₂ w″ (δ′s ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δ′ ↑ᴵ e″)) D) Qr
      → ℰ dr k r₂ w″ (δ′ ↑ᴵ e″) Ql (Qr ⟨ renameᵐᶜ (ρS e″) dR ⟩)
    Kd s e″ {k} k≤ {Ql} {Qr} ql qr r tq =
      ℰᵍ-≡ refl (sym (castRen (ρS e″) (sR h′) d′ Qr))
        (ihd dr k p₂ r₂ _ (CastHypR-↑ h′ e″) (PreB-↑ pCcod e″)
          (PreB-↑ pAcod e″) ql qr (tq , r))
