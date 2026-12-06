module proof.LR.CaseRInst where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `inst`:
--     the row `rowInstR` of `proof.LR.CastInductionR`, at every pair of
--     derivations.  It is `proof.LR.CaseBClose`'s `RightInst` with the
--     left cast absent: the right allocates α′ := `★` and runs its
--     instantiation, revealed, to a value P (`irRun`); the value-level
--     case 6 (`proof.LR.CaseBV6`, `v6`) relates the left value to P at
--     the source closed at `★` (`closeQ`); the lemma at the smaller cast
--     `c [ ★/0 ]ᶜ` finishes.
--   * Example: left `Λ ƛ x` at `∀X.X→X`, right `(Λ ƛ y) ⟨inst c⟩` with
--     c from `Y→Y` to `★→★`, from `∀X.X→X ⊑ ∀Y.Y→Y` to
--     `∀X.X→X ⊑ ★→★`.  The right takes `β-inst` (α′ := `★`) and runs
--     `(Λ ƛ y) ⦂∀ [α′]`, revealed, to a value P at `★→★`; the left value
--     is related to P at `∀X.X→X ⊑ ★→★` (`v6`), then the lemma at
--     `c [ ★/0 ]ᶜ` relates it to `P ⟨c [ ★/0 ]ᶜ⟩`.  No case analysis on
--     the derivations: the same argument covers source `∀⊑∀` and `∀⊑`,
--     and target `∀⊑` and `∀⊑∀`.

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; ⊢•)
open import Reduction using (StoreChanges; bind; _—→[_]_; β-inst)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_; steps→↠; embedᶜˢ)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.ConvLemma using (PreB; pre≡; pre-typed; PreB-↑;
  _↑ˢ_; stᴬ)
open import proof.LR.ConvRight using (worldR; extR; tagsR; okBindR)
open import proof.LR.CastLemma using (arrW; arrE; arrTags; antiR₁⁺;
  AllocB)
open import proof.LR.EagerCast using (Eager; e-inst)
open import proof.Consistency using (castSize)
open import proof.LR.FrameProps using (frame-steps)
open import proof.TypeInTermSubst using (typing-shiftᵗ-bind;
  toRename-id-eq; toRename-wk-eq)
open import proof.LR.CastSubst using (module CastR; Agree; renAfter;
  agree-ren; agree-flip; eager-close; castSize-close-≤)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (↑ᴵ-trans; ≈ᴵ-sym; 𝒱-resp; ℰ-resp;
  ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Expression using (arriveTyped)
open import proof.LR.Case6 using (PreB-open; retype)
open import proof.TypeSafety.Preservation using (reveal-zero-typing;
  applyBody-open-zero)
open import proof.LR.SubstLemma using (substᵗ-∘)
open import proof.LR.CastCases using (subst∼-inst)
open import proof.LR.CaseBClose using (closeQ; Ir; irRun; V6; vst;
  ℰ-runTo; vstB)
open import proof.LR.CaseBV6 using (v6)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRHyp using (CastHypR-↑; VarIR-≅)

------------------------------------------------------------------------
-- The right's `inst` alone
------------------------------------------------------------------------

module RightInstR {Δ Δ′} {ν′ : Env∼ Δ′} {C : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCaseR (c₁′ [ ★/0 ]ᶜ))
    (d : Dir) (v6d : V6 d) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (q : Φs ⊢ C ⊑ `∀ C₁′) (r : Φt ⊢ C ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′))
    (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n q w (srcIR h) Vl Vr)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  A₀ : Ty (suc (storeR w))
  A₀ = substᵗ (extsᵗ σ₀) C₁′

  Anv₀ : NonVar A₀
  Anv₀ = substNonVar (extsᵗ σ₀) Anv′

  z₀ : zero ∈ᵗ A₀
  z₀ = subst-∈ᵗ z′ var-∈

  cwI : instᵐ (νR h) ⊢ A₀ ∼ ⇑ᵗ (substᵗ σ₀ B′)
  cwI = subst-right-∼ (substᵗ-shift σ₀ B′)
    (subst∼ (inst-SubstEnv∼ (sR h)) c₁′)

  w₁ : World
  w₁ = worldR w ★

  e₁ : w₁ ⊒ w
  e₁ = extR w ★

  G₀ = ↑ᶜ (cwI [ ★/0 ]ᶜ)

  Mr₁ : Term (suc (storeR w))
  Mr₁ = Ir Vr A₀ ⟨ G₀ ⟩

  -- the right's instantiation is typed in the store binding α′ to `★`
  typedIr : Typedᴿ w₁ (substᵗ (δr (δ ↑ᴵ e₁)) (C₁′ [ ★ ]ᵗ)) (Ir Vr A₀)
  typedIr = typedᴿ (⇑ᵗ (A₀ [ ★ ]ᵗ))
    (trans (pre≡ PB) (cong (renameᵗ (toRenameᵗ (ιʷ w₁))) eqT))
    (reveal-zero-typing A₀ ★
      (retype (applyBody-open-zero A₀)
        (⊢• (typing-shiftᵗ-bind (pre-typed preC (proj₁ hyp))))))
    where
    PB : PreB w₁ (δr (δ ↑ᴵ e₁)) (σ₀ ↑ˢ e₁) (C₁′ [ ★ ]ᵗ)
    PB = PreB-open (PreB-↑ preC e₁)

    pwS : ∀ X → toRenameᵗ (ρS e₁) X ≡ suc X
    pwS X = trans (toRenameᵗ-∘ id↪ᵗ wk↪ᵗ X)
      (trans (toRename-id-eq _) (toRename-wk-eq X))

    pw : ∀ X → substᵗ (σ₀ ↑ˢ e₁) (singleSubᵗ ★ X)
      ≡ ⇑ᵗ (substᵗ (singleSubᵗ ★) (extsᵗ σ₀ X))
    pw zero = refl
    pw (suc Y) = trans (renameᵗ-cong (σ₀ Y) pwS)
      (cong ⇑ᵗ (sym (shift-openᵗ (σ₀ Y) ★)))

    eqT : substᵗ (σ₀ ↑ˢ e₁) (C₁′ [ ★ ]ᵗ) ≡ ⇑ᵗ (A₀ [ ★ ]ᵗ)
    eqT = trans (substᵗ-∘ (σ₀ ↑ˢ e₁) (singleSubᵗ ★) C₁′)
      (trans (substᵗ-cong C₁′ pw)
        (trans (sym (renameᵗ-subst suc
                       (λ X → substᵗ (singleSubᵗ ★) (extsᵗ σ₀ X)) C₁′))
          (cong ⇑ᵗ (sym (substᵗ-∘ (singleSubᵗ ★) (extsᵗ σ₀) C₁′)))))

  -- at the arrival of the right's run: the lemma at `c₁′ [ ★/0 ]ᶜ`
  module Arr {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂}
      {P : Term Θ₂} (run : Ir Vr A₀ —→^ K₀ [ χs₀ ] P) (vP : Value P)
      {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂} (st : Steps (pre w₁) χs₀ p₂ ρ₂)
    where

    a : World
    a = arrW w₁ st

    E : a ⊒ w
    E = ⊒-trans (arrE w₁ st) e₁

    ρ″ : suc (storeR w) ↪ᵗ Θ₂
    ρ″ = embedᶜˢ χs₀

    module CR = CastR (sR h) ρ″

    ρSE : ∀ Y → toRenameᵗ (ρS E) Y ≡ CR.ρC Y
    ρSE Y = trans (toRenameᵗ-∘ ρ″ (id↪ᵗ ∘↪ wk↪ᵗ) Y)
      (cong (toRenameᵗ ρ″)
        (trans (toRenameᵗ-∘ id↪ᵗ wk↪ᵗ Y) (toRename-id-eq _)))

    hσ : ∀ X → CR.σC X ≡ (σ₀ ↑ˢ E) X
    hσ X = trans (CR.σC-eq X)
      (renameᵗ-cong (σ₀ X) (λ Y → sym (ρSE Y)))

    h↑ : CastHypR Φs Φt d a (δ ↑ᴵ E) ν′
    h↑ = CastHypR-↑ h E

    module Var {w″} (e″ : w″ ⊒ a) {νR′ : Env∼ (storeR w″)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e″) Y ≡ CR.νC ‼ Y) where

      E′ : w″ ⊒ w
      E′ = ⊒-trans e″ E

      ρSeq : ∀ X → toRenameᵗ (ρS e″) (CR.ρC X) ≡ toRenameᵗ (ρS E′) X
      ρSeq X = trans (cong (toRenameᵗ (ρS e″)) (sym (ρSE X)))
        (sym (toRenameᵗ-∘ (ρS e″) (ρS E) X))

      eν₀ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν₀ Y = trans (cong (νR′ ‼_) (sym (ρSeq Y)))
        (trans (eν (CR.ρC Y)) (CR.eC Y))

      aR : Agree (λ Y → Y)
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν₀ (sR h))
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e″)) eν (CR.envR hσ))
      aR = agree-ren {ν₂ = νR′} {νR′} CR.ρC (toRenameᵗ (ρS e″))
        (toRenameᵗ (ρS E′)) CR.eC eν eν₀ refl ρSeq (CR.envR-old hσ)

      var₂ = VarIR-≅ d w″ (≈ᴵ-sym (↑ᴵ-trans (srcIR h) e″ E))
        (≈ᴵ-sym (↑ᴵ-trans δ e″ E)) (λ Y → refl) aR (varR h E′ eν₀)

      varF₂ = VarIR-≅ d w″ (≈ᴵ-sym (↑ᴵ-trans δ e″ E))
        (≈ᴵ-sym (↑ᴵ-trans (srcIR h) e″ E)) (λ Y → refl) (agree-flip aR)
        (varRF h E′ eν₀)

    -- the hypotheses at the arrival, the right's casts those of the run
    hA : CastHypR Φs Φt d a (δ ↑ᴵ E) ν′
    hA = record h↑
      { νR = CR.νC
      ; sR = CR.envR hσ
      ; varR = λ e″ eν → Var.var₂ e″ eν
      ; varRF = λ e″ eν → Var.varF₂ e″ eν
      }

    preCa : PreB a (δr (δ ↑ᴵ E)) (σ₀ ↑ˢ E) (C₁′ [ ★ ]ᵗ)
    preCa = PreB-open (PreB-↑ preC E)

    preAa : PreB a (δr (δ ↑ᴵ E)) (σ₀ ↑ˢ E) B′
    preAa = PreB-↑ preA E

    typedP : Typedᴿ a (substᵗ (δr (δ ↑ᴵ E)) (C₁′ [ ★ ]ᵗ)) P
    typedP = Typedᴿ-≡ eqTy
      (arriveTyped w₁ _ {tags = arrTags w₁ ρ₂} typedIr (steps→↠ run) st)
      where
      eqTy : renameᵗ (toRenameᵗ ρ₂) (substᵗ (δr (δ ↑ᴵ e₁)) (C₁′ [ ★ ]ᵗ))
        ≡ substᵗ (δr (δ ↑ᴵ E)) (C₁′ [ ★ ]ᵗ)
      eqTy = trans (renameᵗ-subst (toRenameᵗ ρ₂) _ (C₁′ [ ★ ]ᵗ))
        (substᵗ-cong (C₁′ [ ★ ]ᵗ) (λ Y →
          trans (renameᵗ-comp (toRenameᵗ (ρR e₁)) (toRenameᵗ ρ₂) (δr δ Y))
            (renameᵗ-cong (δr δ Y)
              (λ X → sym (toRenameᵗ-∘ ρ₂ (ρR e₁) X)))))

    -- the source relates the left value to P at the closed source
    hypA : ∀ {m} → 𝒱 d (vst d K₀ m) q w (srcIR h) Vl Vr
      → 𝒱 d m (closeQ Anv′ z′ q) a (srcIR hA) Vl P
    hypA a₀ = 𝒱-resp d _ (closeQ Anv′ z′ q) a
      (↑ᴵ-trans (srcIR h) (arrE w₁ st) e₁)
      (v6d Anv′ z′ q w σ₀ (goodS h) (freshRS h) preC vl vr (proj₁ hyp) run
        vP st a₀)

    atArr : ∀ {m} → 𝒱 d (vst d K₀ m) q w (srcIR h) Vl Vr
      → ℰ d m r a ((δ ↑ᴵ e₁) ↑ᴵ arrE w₁ st) Vl (P ⟨ renameᵐᶜ ρ″ G₀ ⟩)
    atArr a₀ =
      ℰ-resp d _ r a (≈ᴵ-sym (↑ᴵ-trans δ (arrE w₁ st) e₁))
        (ℰᵍ-≡ refl (CR.castR hσ c₁′ P)
          (ih d _ (closeQ Anv′ z′ q) r a hA preCa preAa vl vP
            (typedP , hypA a₀)))

  -- after the right's allocation
  after : ∀ {s} → s ≤ n → AllocB d s n → ℰ d s r w₁ (δ ↑ᴵ e₁) Vl Mr₁
  after s≤n up with irRun Anv₀ z₀ vr (pre-typed preC (proj₁ hyp))
  after s≤n up | K₀ , Θ₂ , χs₀ , P , run , vP =
    ℰ-runTo d r w₁ (frame-steps (cast G₀) run)
      (λ st b → Arr.atArr run vP st
        (𝒱-down d (vstB d b s≤n up) q w (goodS h) (proj₂ hyp)))

  goal : ℰ d n r w δ Vl (Vr ⟨ subst∼ (sR h) ((inst c₁′) B≢★) ⟩)
  goal with subst∼-inst (sR h) c₁′ B≢★
  goal | ne , eq =
    subst (λ cc → ℰ d n r w δ Vl (Vr ⟨ cc ⟩)) (sym eq)
      (antiR₁⁺ d r stepR (stᴬ w ★) (tagsR w ★) (okBindR w ★) after)
    where
    stepR : Vr ⟨ (inst_ ⦃ Anv₀ ⦄ ⦃ z₀ ⦄ cwI) ne ⟩ —→[ bind ★ ] Mr₁
    stepR = β-inst ⦃ Anv = Anv₀ ⦄ ⦃ z∈A = z₀ ⦄ vr ne

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

-- by the lemma at `c [ ★/0 ]ᶜ`, below the `inst`'s size, at every pair
-- of derivations
rowInstR : ∀ {Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ′)} {B : Ty Δ′}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    (c : instᵐ ν′ ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
  → Eager ((inst c) B≢★)
  → (∀ {Δ″} {ν″ : Env∼ Δ″} {S T : Ty Δ″} (c″ : ν″ ⊢ S ∼ T) → Eager c″
       → castSize c″ < castSize ((inst c) B≢★) → CastCaseR c″)
  → CastCaseR ((inst c) B≢★)
rowInstR c B≢★ (e-inst e) ih d n p r w h pC pA vl vr hyp =
  RightInstR.goal c B≢★
    (ih (c [ ★/0 ]ᶜ) (eager-close c e) (s≤s (castSize-close-≤ c)))
    d (v6 d) n p r w h pC pA vl vr hyp
