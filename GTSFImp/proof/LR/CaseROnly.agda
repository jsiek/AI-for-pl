module proof.LR.CaseROnly where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) from `∀⊑` to `∀⊑`
--     (X left-only on both sides) at a right value cast g whose two types
--     are not `★` (`↦`, `∀ᶜ`, `gen`): `MainOR`, case 7's `MainO` with the
--     left cast absent.
--   * At the target's clause (descriptor cd, type T) only the left
--     instantiates; the left term `Vl ⦂∀ … [ T ]` is the same in the goal
--     and in the hypothesis's clause at cd, so no step is taken.  A bind
--     around the right's cast, then the lemma at the same cast g and the
--     bodies p₁, r₁ (`ih`, recursion on the derivation), its hypotheses
--     extended by the clause's variable, left-only on both sides with the
--     same leaf (`VarIR-ext`, `selfOR` the identity).
--   * Example: left `Λ ƛ x`, right `(ƛ y) ⟨id ★ ↦ id ★⟩`, at
--     `∀X.X→X ⊑ ★→★` on both sides: at a clause the left instantiates,
--     the right proxy is unchanged, and the bodies `X→X ⊑ ★→★` are
--     related by the lemma at `↦` (`proof.LR.CaseRFun`, `caseFunR`).

open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-refl; ≤-trans)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _⦂∀_[_]; renameᵗᵐ)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡; ≈ᴵ-sym;
  ↑ᴵ-trans; leaf≈; ≈ˡ-sym; ≈ˡ-trans; _≈ˡ_)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  onlyLeafS-good; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; mplug;
  renameMFrame; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB; PreB-↑; _↑ˢ_; FreshP-↑;
  FreshO-↑; both)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.CastSubst using (Agree; renAfter; agree-ren;
  agree-flip; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; ren-after; ren-≅)
open import proof.LR.CastLemma using (ℰ-down; ren≡★; renSE; only→𝒱;
  agree-refl; _⟪_⟫)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.Case6 using (to-∘∘; here→)
open import proof.LR.Case7 using (𝒱→only)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRHyp using (VarIR-ext)

module MainOR {Δ Δ′} {ν′ : Env∼ Δ′} {A₁ : Ty (suc Δ)} {C′ T′ : Ty Δ′}
    (g : ν′ ⊢ C′ ∼ T′) (C≢★ : C′ ≢ ★) (T≢★ : T′ ≢ ★)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A₁) (z : zero ∈ᵗ A₁) (p₁ : only Φs ⊢ A₁ ⊑ C′)
    (Anv′ : NonVar A₁) (z′ : zero ∈ᵗ A₁) (r₁ : only Φt ⊢ A₁ ⊑ T′)
    (ih : ∀ k → CaseAtR g d k p₁ r₁)
    (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcIR h) Vl Vr)
  where

  -- the right's cast, at w
  cr : νR h ⊢ substᵗ (σR h) C′ ∼ substᵗ (σR h) T′
  cr = subst∼ (sR h) g

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (oc : OnlyS cd) where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    L : Leaf (ΔL w′) (ΔR w′)
    L = sem (onlyLeafS d le cd)

    -- the target's and the source's interpretation of the bodies: the
    -- same new leaf
    δt₁ δS₁ : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δt₁ = extOnlyI T L δe
    δS₁ = extOnlyI T L (srcIR h ↑ᴵ e)

    Ml : Term (ΔL w′)
    Ml = renameᵗᵐ ρ Vl ⦂∀ substᵗ (extsᵗ (δl δe)) A₁ [ T ]

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extOnlyI {T = T} {δ = srcIR h ↑ᴵ e} (onlyLeafS-good d le cd)
      (GoodI-↑ {δ = srcIR h} (goodS h) e)

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extOnlyI {T = T} {δ = δe} (onlyLeafS-good d le cd)
      (GoodI-↑ {δ = δ} (good h) e)

    -- the hypothesis's clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w′ δS₁ Ml Vr′
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-map d n′ w′
          (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
          (𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp) e le cd oc))

    typedH : Typedᴿ w′ (substᵗ (δr δS₁) C′) Vr′
    typedH = Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
      (Typedᴿ-mono e (proj₁ hyp))

    module IH {w″} (e″ : w″ ⊒ w′) where

      sR₂ = renSE (ρS e″) (renSE ρs (sR h))

      hyp₂ : CastHypR (only Φs) (only Φt) d w″ (δt₁ ↑ᴵ e″) ν′
      hyp₂ = record
        { σR = (σR h ↑ˢ e) ↑ˢ e″
        ; sR = sR₂
        ; ls = leaf (δS₁ ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δt₁} gt₁ e″
        ; goodS = GoodI-↑ {δ = δS₁} gS₁ e″
        ; freshP = λ
            { (↔-only {X = Z} x) → FreshP-↑ {d = d} e″ {L = leaf δe Z}
                {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)) }
        ; freshO = λ
            { only-here → FreshO-↑ {d = d} e″ {L = L}
                (proj₂ (oracle-all d n′) le ≤-refl cd)
            ; (only-only {X = Z} o) → FreshO-↑ {d = d} e″ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)) }
        ; freshR = λ
            { (↔-only {X = Z} x) → FreshR-↑ {d = d} e″ {L = leaf δe Z}
                (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
        ; freshPS = λ
            { (↔-only {X = Z} x) → FreshP-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { only-here → FreshO-↑ {d = d} e″ {L = L}
                (proj₂ (oracle-all d n′) le ≤-refl cd)
            ; (only-only {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { (↔-only {X = Z} x) → FreshR-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z}
                (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
        ; starFreeR = λ Y ne′ eq → starFreeR h Y ne′
            (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e″)) eq))
        ; varR = λ e‴ eν → Var.var₂ e‴ eν
        ; varRF = λ e‴ eν → Var.varF₂ e‴ eν
        }
        where
        νe : Env∼ (storeR w′)
        νe = renameEnv∼ ρs (νR h)

        module Var {w‴} (e‴ : w‴ ⊒ w″) {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
              ≡ renameEnv∼ (ρS e″) νe ‼ Y) where

          e₃ : w‴ ⊒ w′
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = ⊒-trans e₃ e

          δ₂t δ₂s : Interp (suc Δ) Δ′ (ΔL w‴) (ΔR w‴)
          δ₂t = (δt₁ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δt₁ ↑ᴵ e″) ⟪ leaf (δS₁ ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

          lvs : ∀ Z → leaf (srcIR h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcIR h ↑ᴵ e) e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans (srcIR h) e₃ e) Z))

          prs = renameEnv∼-preserves ρs (νR h)

          π₃ : storeR w ⇒ʳ storeR w″
          π₃ X = toRenameᵗ (ρS e″) (toRenameᵗ ρs X)

          e₃′ : ∀ X → renameEnv∼ (ρS e″) νe ‼ π₃ X ≡ νR h ‼ X
          e₃′ X = trans (renameEnv∼-preserves (ρS e″) νe (toRenameᵗ ρs X))
            (prs X)

          a₁ : Agree (λ Y → Y) (renAfter {ν′ = renameEnv∼ (ρS e″) νe} π₃ e₃′
                 (sR h)) sR₂
          a₁ = agree-ren {ν₂ = renameEnv∼ (ρS e″) νe}
            {renameEnv∼ (ρS e″) νe} (toRenameᵗ ρs) (toRenameᵗ (ρS e″)) π₃
            prs (renameEnv∼-preserves (ρS e″) νe) e₃′ refl (λ X → refl)
            (agree-refl (renSE ρs (sR h)))

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
          pw₂ = to-∘∘ (ρS e‴) (ρS e″) ρs

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (π₃ Y)) (e₃′ Y))

          aR : Agree (λ Y → Y)
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

          var₂ : VarIR (only Φs) (only Φt) d w‴ δ₂s δ₂t
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarIR-ext d w‴ lvs lv aR (varR h E′ eν′)
            (λ k a → here→ d k w‴ refl a)

          varF₂ : VarIR (only Φt) (only Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarIR-ext d w‴ lv lvs (agree-flip aR) (varRF h E′ eν′)
            (λ k a → here→ d k w‴ refl a)

      preC₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) (σR hyp₂) C′
      preC₂ = PreB-↑ (PreB-↑ preC e) e″

      preA₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) (σR hyp₂) T′
      preA₂ = PreB-↑ (PreB-↑ preA e) e″

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ subst∼ (sR hyp₂) g ⟩
          ≡ Q ⟨ renameᵐᶜ (ρS e″) (renameᵐᶜ ρs cr) ⟩
      castR₂ Q =
        ≅ᶜ-⟨⟩ Q
          (≅-sym (rns ρ″ e₂ (ren-after ρ″ e₂ (renSE ρs (sR h))) g)
          ⟫ ren-≅ e₂ e₂ (≅-sym (rns ρsv prs (ren-after ρsv prs (sR h)) g)))
        where
        ρ″ = toRenameᵗ (ρS e″)
        ρsv = toRenameᵗ ρs
        prs = renameEnv∼-preserves ρs (νR h)
        e₂ = renameEnv∼-preserves (ρS e″) (renameEnv∼ ρs (νR h))

    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) nothing) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast (renameᵐᶜ ρs cr)))) Qr)
    K e″ {k} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ refl (IH.castR₂ e″ Qr)
        (ih k _ (IH.hyp₂ e″) (IH.preC₂ e″) (IH.preA₂ e″) ql qr (t , q))

    out : ℰ d n′ r₁ w′ δt₁ Ml (renameᵗᵐ ρs (Vr ⟨ cr ⟩))
    out =
      ℰ-bind₂ᵀ d n′ p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        nothing (just (cast (renameᵐᶜ ρs cr))) typedH
        (clauseH ≤-refl)
        (λ e″ k≤ ql qr q t → K e″ k≤ ql qr q t)

  -- the right's cast is a value at the right's value
  goal : (∀ {Θ} {νR : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
           {V : Term Θ} → Value V → Value (V ⟨ subst∼ s g ⟩))
    → ℰ d n (∀⊑ Anv′ z′ r₁) w δ Vl (Vr ⟨ cr ⟩)
  goal gv =
    ℰ-value d n (∀⊑ Anv′ z′ r₁) w vl (gv (sR h) vr)
      (only→𝒱 d n Anv′ z′ r₁ T≢★ w
        (λ e le cd oc →
          ℰᵍ-map d _ _
            (λ l w″ e′ V V′ a → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
            (Clause.out e le cd oc)))
