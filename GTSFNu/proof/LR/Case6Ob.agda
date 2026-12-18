module proof.LR.Case6Ob where

-- File Charter:
--   * Case 6's obligations at every clause (`Case6.Assemble.Ob`), and
--     case 6 itself, `case6R`: left `∀ᶜ c₁`, right `inst c₁′` (`ν̅`),
--     from `∀⊑∀ p₁` to `∀⊑ … r₁` (notes/step2-design.md, F2).
--   * At a clause (new left name α at w′₀, the right's α″ := ★
--     allocated in its store) the bodies' hypotheses `h₂` read the left
--     binder as α (`ext-SubstEnv∼`, renamed into w′₀) and the right's
--     `inst` variable as α″ (`inst-SubstEnv∼`, sealed by `sealed⁺`).  The
--     source interpretation is the hypothesis's pair clause `δS`; the
--     target `δT` has α left-only at the clause's entry.  Example: at
--     `∀X.X→X ⊑ ∀X.X→X` cast to `∀X.X→X ⊑ ★→★`, the left body cast is
--     `id α ↦ id α` and the right's is `α″♭★ ↦ α″♯★` (`Case6Var`).
--   * The casts at the bodies are the skeleton's casts renamed
--     (`castL`, `castR`, by `castRen`); the old variables move along the
--     clause's worlds (`var₂`, `varF₂`, by `VarI-ext6`).
--   * `case6R` also takes the preimage of the right's target type B′,
--     which the bodies' hypotheses need at `⇑ B′` (`preA₂`).

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Product using (proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; rename⇝; SealEnv; sealed⁺;
  keepˢ; ν̅ᵐ; _⊢♯_; renameᵐ⇝; flipˢ; _‼ˢ_) renaming (_∷_ to _∷ˢ_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; blame; renameᵗᵐ)
open import Reduction using (StoreChanges; bind; []; _∷_)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-wk-eq; toRename-id-eq)
open import proof.TermRename using (renameᵗᵐ-id; _≈ᶜ_; castPacked;
  rename⇝-≈; rename⇝-cong; toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (⊒-trans; pairW⊒; renameEntry-∘;
  renameTy-∘; renameTy-id; ∘↪-idʳ)
open import proof.LR.InterpProps using (_≈ᴵ_; δl≡; δr≡; leaf≡;
  Typedᴿ-≡)
open import proof.LR.Expression using (Typedᴿ-mono)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.SubstLemma using (RenI; rl≡; rr≡; rleaf)
open import proof.LR.CastSubst using (agree-ren; agree-flip; sr-≅)
open import proof.Coercion using (sealok-inst)
open import proof.LR.CastSubst using (ig-inst)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; eL; sR; eR;
  σR; ls; var; varF; νL; νCL; νR; νCR; srcI; castˢ; EnvAt; envAt; evE;
  evC; keepE; keepC; sealE; renSE; renameˢ; ren≡★; ≅ᶜ-⟨⟩ˢ; CastHyp-↑;
  arrW; arrE; VarI; atE; _⟪_⟫)
import proof.LR.CastLemma as CL
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Body using (agree-ext; wkAt)
open import proof.LR.Case7Pair using (PreB-pair; typed•)
open import proof.LR.Case6 using (module Skeleton; module Assemble)
open import proof.LR.Case6Var using (VarI-ext6; VarI-ext6F; genToNew;
  genFromNew; sucEnvAt; instAgree; PreB-σ; PreB-⇑)

-- casts under one term are equal
private
  inj : ∀ {Θ} {μ : Env∼ Θ} {A B A′ B′} {M M′ : Term Θ}
      {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ A′ ⇝ B′}
    → M ⟨ c ⟩ ≡ M′ ⟨ c′ ⟩ → c ≈ᶜ c′
  inj refl = refl

module Obligations {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ C₁ ⊑ C₁′) (Anv : NonVar A₁) (z : zero ∈ᵗ A₁)
    (r₁ : only Φt ⊢ A₁ ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr)
    (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′))
    (preA : PreB w (δr δ) (σR h) B′)
  where

  open Skeleton c₁ c₁′ B≢★ d n Anv z r₁ w h vl vr
  open Assemble c₁ c₁′ B≢★ d n p₁ Anv z r₁ w h vl vr hyp

  module AtOb (ne : substᵗ (σR h) B′ ≢ ★)
      {Δ₁} {pr₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
      (st : Steps (pre w) (bind ★ ∷ []) pr₁ ρ₁)
      {Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂}
      {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
      (st₂ : Steps (pre (arrW w st)) χs₀ p₂ ρ₂)
      {w′₀} (e₀ : w′₀ ⊒ arrW (arrW w st) st₂) (nw : NewOnly w′₀)
      {s} (s≤n : s ≤ n)
    where

    open AtNo ne
    open Alloc st
    open AtClause ne st st₂ e₀ nw s≤n

    private
      arr = arrE w₁ st₂

    -- the hypotheses moved to the replay world
    h′ : CastHyp Φs Φt d R₀ (δ ↑ᴵ E₀) ν ν′
    h′ = CastHyp-↑ h E₀

    -- the target at the bodies: the left binder as `ext-SubstEnv∼`
    -- reads it, renamed into w′₀; the right's as the source's (α″);
    -- α left-only at the clause's entry
    δT : Interp (suc Δ) (suc Δ′) (suc (ΔL w′₀)) (ΔR w′₀)
    δT = interp (λ X → renameᵗ (toRenameᵗ (keep ρ)) (extsᵗ (δl δ) X))
      (δr δS) (entryᴼ nw •ˡ leaf ((δ ↑ᴵ E₀) ↑ᴾ np))

    -- the left's old variables, renamed into w′₀ and weakened
    shiftL : ∀ A → renameᵗ (toRenameᵗ wk↪ᵗ) (renameᵗ (toRenameᵗ (ρL E₀)) A)
      ≡ renameᵗ (toRenameᵗ (keep ρ)) (renameᵗ suc A)
    shiftL A =
      trans (cong (λ π → renameᵗ (toRenameᵗ wk↪ᵗ) (renameᵗ (toRenameᵗ π) A))
              ρE)
        (trans (renameᵗ-comp (toRenameᵗ ρ) (toRenameᵗ wk↪ᵗ) A)
          (trans (renameᵗ-cong A (λ X → toRename-wk-eq (toRenameᵗ ρ X)))
            (sym (renameᵗ-comp suc (toRenameᵗ (keep ρ)) A))))

    tgt : RenI toGonly (δg st₂ e₀ nw) δT
    rl≡ tgt zero = refl
    rl≡ tgt (suc X) =
      trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ))
              (trans (cong (renameᵗ (toRenameᵗ (ρL e₀)))
                       (renameTy-∘ (ρL arr) (ρL e₁) (δl δ X)))
                (renameTy-∘ (ρL e₀) (ρL arr ∘↪ ρL e₁) (δl δ X))))
        (shiftL (δl δ X))
    rr≡ tgt Y =
      cong (renameᵗ (toRenameᵗ id↪ᵗ))
        (trans (cong (renameᵗ (toRenameᵗ (ρR e₀)))
                 (renameTy-∘ (ρR arr) (ρR e₁) (δr δ Y)))
          (renameTy-∘ (ρR e₀) (ρR arr ∘↪ ρR e₁) (δr δ Y)))
    rleaf tgt zero = refl
    rleaf tgt (suc X) =
      cong (renameEntry wk↪ᵗ id↪ᵗ)
        (trans (cong (renameEntry (ρL e₀) (ρR e₀))
                 (renameEntry-∘ (ρL arr) (ρL e₁) (ρR arr) (ρR e₁)
                   (leaf δ X)))
          (renameEntry-∘ (ρL e₀) (ρL arr ∘↪ ρL e₁) (ρR e₀)
            (ρR arr ∘↪ ρR e₁) (leaf δ X)))

    sL₂ : SubstEnv∼ (extᵐ ν) (renameEnv∼ (keep ρ) (extᵐ (νL h))) (δl δT)
    sL₂ = renSE (keep ρ) (ext-SubstEnv∼ (sL h))

    eL₂ : SealEnv (renameEnv∼ (keep ρ) (extᵐ (νL h)))
      (renameEnv∼ (keep ρ) (extᵐ (νCL h)))
    eL₂ = renameˢ (keep ρ) (keepˢ (eL h))

    eR₂ : SealEnv (instᵐ (νR h)) (ν̅ᵐ (νCR h))
    eR₂ = sealed⁺ ∷ˢ eR h

    -- the old variables in a future of W₂, from the hypotheses there
    module V {w″} (e″ : w″ ⊒ W₂)
        (kL : EnvAt (ρL e″) (renameEnv∼ (keep ρ) (extᵐ (νL h)))
                (renameEnv∼ (keep ρ) (extᵐ (νCL h))))
        (kR : EnvAt (ρS e″) (instᵐ (νR h)) (ν̅ᵐ (νCR h)))
      where

      E₂ : w″ ⊒ w
      E₂ = ⊒-trans e″ (⊒-trans (pairW⊒ R₀ np t) E₀)

      hL : ∀ X → toRenameᵗ (ρL e″) (suc (toRenameᵗ ρ X))
        ≡ toRenameᵗ (ρL E₂) X
      hL X =
        trans (cong (toRenameᵗ (ρL e″))
                (trans (sym (toRename-wk-eq (toRenameᵗ ρ X)))
                  (trans (cong (λ π → toRenameᵗ wk↪ᵗ (toRenameᵗ π X))
                           (sym ρE))
                    (toRenameᵗ-∘′ wk↪ᵗ (ρL E₀) X))))
          (toRenameᵗ-∘′ (ρL e″) (wk↪ᵗ ∘↪ ρL E₀) X)

      hR : ∀ X → toRenameᵗ (ρS e″) (suc X) ≡ toRenameᵗ (ρS E₂) X
      hR X = trans (wkAt (ρS e″) X)
        (cong (λ π → toRenameᵗ (ρS e″ ∘↪ π) X) (sym (∘↪-idʳ wk↪ᵗ)))

      kL₁ : EnvAt (ρL E₂) (νL h) (νCL h)
      kL₁ = envAt
        (λ X → trans (cong (evE kL ‼_) (sym (hL X)))
          (trans (keepE kL (suc (toRenameᵗ ρ X)))
            (renameEnv∼-preserves ρ (νL h) X)))
        (λ X → trans (cong (evC kL ‼_) (sym (hL X)))
          (trans (keepC kL (suc (toRenameᵗ ρ X)))
            (renameEnv∼-preserves ρ (νCL h) X)))
        (sealE kL)

      kR₁ : EnvAt (ρS E₂) (νR h) (νCR h)
      kR₁ = sucEnvAt (ρS E₂) hR kR

      aL = agree-ren {ν₂ = evE kL} {ν₃ = evE kL}
        (λ X → suc (toRenameᵗ ρ X)) (toRenameᵗ (ρL e″))
        (toRenameᵗ (ρL E₂)) (renameEnv∼-preserves ρ (νL h)) (keepE kL)
        (keepE kL₁) refl hL
        (agree-ren {ν₂ = renameEnv∼ (keep ρ) (extᵐ (νL h))}
          {ν₃ = renameEnv∼ (keep ρ) (extᵐ (νL h))} suc
          (toRenameᵗ (keep ρ)) (λ X → suc (toRenameᵗ ρ X)) (λ Y → refl)
          (renameEnv∼-preserves (keep ρ) (extᵐ (νL h)))
          (renameEnv∼-preserves ρ (νL h)) refl (λ X → refl)
          (agree-ext (sL h)))

      aR = instAgree (ρS E₂) hR kR (sR h)

      lv : ∀ l → renameEntry (ρL E₂) (ρR E₂) l
        ≡ renameEntry (ρL e″) (ρR e″)
            (renameEntry wk↪ᵗ (ρᴺ np) (renameEntry (ρL E₀) (ρR E₀) l))
      lv l =
        trans (sym (renameEntry-∘ (ρL e″) (wk↪ᵗ ∘↪ ρL E₀) (ρR e″)
                     (ρᴺ np ∘↪ ρR E₀) l))
          (cong (renameEntry (ρL e″) (ρR e″))
            (sym (renameEntry-∘ wk↪ᵗ (ρL E₀) (ρᴺ np) (ρR E₀) l)))

      -- the right's `inst` variable α″, in the store of w″
      Y₀ : TyVar (storeR w″)
      Y₀ = toRenameᵗ (ρS e″) zero

      var₂ : VarI (pair Φs) (gonly Φt) d w″ ((δT ⟪ leaf δS ⟫) ↑ᴵ e″)
        (δT ↑ᴵ e″) (atE kL sL₂) (sealE kL)
        (atE kR (inst-SubstEnv∼ (sR h))) (sealE kR)
      var₂ = VarI-ext6 d w″ (λ Z → lv (ls h Z)) (λ Z → lv (leaf δ Z)) aL aR
        (var h E₂ kL₁ kR₁)
        (λ { k refl to★-dynamic →
               genToNew d k w″ ↔-here only-gonly-here (ρL e″) (ρR e″) α″
                 (only-ok nw) refl refl (sym (coh e″ zero)) (sealE kR)
                 (sealE kR ‼ˢ Y₀) (trans (keepE kR zero) refl) refl
                 (keepC kR zero) })

      varF₂ : VarI (gonly Φt) (pair Φs) d w″ (δT ↑ᴵ e″)
        ((δT ⟪ leaf δS ⟫) ↑ᴵ e″) (flip-SubstEnv∼ (atE kL sL₂))
        (flipˢ (sealE kL))
        (flip-SubstEnv∼ (atE kR (inst-SubstEnv∼ (sR h))))
        (flipˢ (sealE kR))
      varF₂ = VarI-ext6F d w″ (λ Z → lv (leaf δ Z)) (λ Z → lv (ls h Z))
        (agree-flip aL) (agree-flip aR) (varF h E₂ kL₁ kR₁)
        (λ { k refl from★-dynamic →
               genFromNew d k w″ only-gonly-here ↔-here (ρL e″) (ρR e″) α″
                 (only-ok nw) refl refl (sym (coh e″ zero))
                 (flipˢ (sealE kR)) (flipˢ (sealE kR) ‼ˢ Y₀)
                 (trans (flipᵐ-‼ (evE kR) Y₀)
                   (cong flipVar∼ (trans (keepE kR zero) refl)))
                 refl
                 (trans (flipᵐ-‼ (evC kR) Y₀)
                   (cong flipVar∼ (keepC kR zero))) })

    -- an `rvar`'s store name β₀, read in W₂ as `suc β₀`
    rv6 : ∀ {T U} → CL.RvAt w T U (νCR h)
      → CL.RvAt W₂ (renameᵗ suc T)
          (renameᵗ (toRenameᵗ (ρᴺ np)) (renameᵗ (toRenameᵗ (ρR E₀)) U))
          (ν̅ᵐ (νCR h))
    rv6 = CL.rvN-at (⊒-trans (pairW⊒ R₀ np t) E₀) {νC = νCR h}
      {νC′ = ν̅ᵐ (νCR h)} suc hf
      (λ β eq → cong (renameᵗ suc) eq) hU (λ β → refl)
      where
      hf : ∀ β → toRenameᵗ (wk↪ᵗ ∘↪ id↪ᵗ) β ≡ suc β
      hf β = trans (sym (toRenameᵗ-∘′ wk↪ᵗ id↪ᵗ β))
        (trans (toRename-wk-eq _) (cong suc (toRename-id-eq β)))

      hU : ∀ {U} X → U ≡ ＇ X
        → renameᵗ (toRenameᵗ (ρᴺ np)) (renameᵗ (toRenameᵗ (ρR E₀)) U)
          ≡ ＇ toRenameᵗ (ρᴺ np ∘↪ ρR E₀) X
      hU X refl = cong ＇_ (toRenameᵗ-∘′ (ρᴺ np) (ρR E₀) X)

    h₂ : CastHyp (pair Φs) (gonly Φt) d W₂ δT (extᵐ ν) (instᵐ ν′)
    h₂ = record
      { sL = sL₂
      ; eL = eL₂
      ; σR = extsᵗ (σR h)
      ; sR = inst-SubstEnv∼ (sR h)
      ; eR = eR₂
      ; ls = leaf δS
      ; starFree = λ
          { zero ne₀ eq → ne₀ refl
          ; (suc Z) ne₀ eq →
              CL.starFree h Z ne₀
                (ren≡★ suc (ren≡★ (toRenameᵗ (keep ρ)) eq)) }
      ; starFreeR = λ
          { zero ne₀ ()
          ; (suc Y) ne₀ eq → CL.starFreeR h Y ne₀ (ren≡★ suc eq) }
      ; okR = sealok-inst (CL.okR h)
      ; igR = ig-inst (CL.igR h)
      ; rvN = λ { (inj₁ (rv-pair y)) → rv6 (CL.rvN h (inj₁ y))
                ; (inj₂ (rv-gonly y)) → rv6 (CL.rvN h (inj₂ y)) }
      ; var = λ e″ kL kR → V.var₂ e″ kL kR
      ; varF = λ e″ kL kR → V.varF₂ e″ kL kR
      }

    srcEq : δS ≈ᴵ srcI h₂
    δl≡ srcEq zero = refl
    δl≡ srcEq (suc X) = shiftL (δl δ X)
    δr≡ srcEq Y = refl
    leaf≡ srcEq X = refl

    extsEq : ∀ Y → extsᵗ (σR h′) Y ≡ extsᵗ (σR h) Y
    extsEq zero = refl
    extsEq (suc Y) = cong (renameᵗ suc) (renameTy-id (σR h Y))

    -- the casts at the bodies, renamed into a future of W₂
    castL : ∀ {w″} (e″ : w″ ⊒ W₂) (Q : Term (ΔL w″))
      → Q ⟨ renameᵐ⇝ (ρL e″) (clρ ρ) ⟩
        ≡ castˢ (eL (CastHyp-↑ h₂ e″)) (subst∼ (sL (CastHyp-↑ h₂ e″)) c₁) Q
    castL e″ Q =
      trans (cong (castPacked Q)
              (rename⇝-≈ (toRenameᵗ (ρL e″))
                (renameEnv∼-preserves (ρL e″)
                  (renameEnv∼ (keep ρ) (extᵐ (νCL h))))
                P))
        (castRen (ρL e″) sL₂ eL₂ c₁ Q)
      where
      P : clρ ρ ≈ᶜ ⌈ subst∼ sL₂ c₁ ⌉ˢ eL₂
      P = trans
        (rename⇝-cong (extᵗ (toRenameᵗ ρ)) (toRenameᵗ (keep ρ))
          (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νCL h)))
          (renameEnv∼-preserves (keep ρ) (extᵐ (νCL h)))
          (λ { zero → refl ; (suc X) → refl }) cl)
        (inj (castRen (keep ρ) (ext-SubstEnv∼ (sL h)) (keepˢ (eL h)) c₁
          blame))

    castR : ∀ {w″} (e″ : w″ ⊒ W₂) (Q : Term (storeR w″))
      → Q ⟨ renameᵐ⇝ (ρS e″) cR ⟩
        ≡ castˢ (eR (CastHyp-↑ h₂ e″))
            (subst∼ (sR (CastHyp-↑ h₂ e″)) c₁′) Q
    castR e″ Q =
      trans (cong (castPacked Q)
              (rename⇝-≈ (toRenameᵗ (ρS e″))
                (renameEnv∼-preserves (ρS e″) (ν̅ᵐ (νCR h))) P′))
        (castRen (ρS e″) (inst-SubstEnv∼ (sR h)) eR₂ c₁′ Q)
      where
      P′ : cR ≈ᶜ ⌈ subst∼ (inst-SubstEnv∼ (sR h)) c₁′ ⌉ˢ eR₂
      P′ = inj (≅ᶜ-⟨⟩ˢ blame eR₂ eR₂ refl
        (sr-≅ (substᵗ-shift (σR h) B′)
          (subst∼ (inst-SubstEnv∼ (sR h)) c₁′)))

    ob : Ob
    ob = record
      { δT = δT
      ; tgt = tgt
      ; h₂ = h₂
      ; srcEq = srcEq
      ; preC₂ = PreB-σ extsEq (PreB-pair h′ np t (PreB-↑ preC E₀))
      ; preA₂ = PreB-σ extsEq (PreB-⇑ np t (PreB-↑ preA E₀))
      ; typed = subst (λ M → Typedᴿ W₂ (substᵗ (δr δS) C₁′) (M •))
          (renameᵗᵐ-id Vr)
          (typed• h′ np t (PreB-↑ preC E₀)
            (renameᵗᵐ-preserves-Value id↪ᵗ vr)
            (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR E₀)) (δr δ) (`∀ C₁′))
              (Typedᴿ-mono E₀ (proj₁ hyp))))
      ; castL = castL
      ; castR = castR
      }

  obs : Obs
  obs ne st st₂ e₀ nw s≤n = AtOb.ob ne st st₂ e₀ nw s≤n

-- Case 6 of the cast lemma, from the induction hypothesis at the bodies
case6R : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    (c₁ : extᵐ ν ⊢ C₁ ∼ A₁) ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → CastCase c₁ c₁′
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p₁ : pair Φs ⊢ C₁ ⊑ C₁′) (Anv : NonVar A₁)
    (z : zero ∈ᵗ A₁) (r₁ : only Φt ⊢ A₁ ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C₁′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ΣR w ⊢♯ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ˢ (eR h)
  → ℰ d n (∀⊑ Anv z r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c₁)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((inst c₁′) B≢★)) Vr)
case6R c₁ c₁′ B≢★ ih d n p₁ Anv z r₁ w h preC preA vl vr hyp val =
  Assemble.case6R′ c₁ c₁′ B≢★ d n p₁ Anv z r₁ w h vl vr hyp
    (Obligations.obs c₁ c₁′ B≢★ d n p₁ Anv z r₁ w h vl vr hyp preC preA)
    ih preC val
