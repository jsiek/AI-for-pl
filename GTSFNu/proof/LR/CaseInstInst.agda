module proof.LR.CaseInstInst where

-- File Charter:
--   * The row `inst` against `inst` of the cast lemma, from a source
--     `∀⊑∀` (X paired with the right's binder; notes/logrel-dgg.md,
--     "`inst` against `inst`"), from the hypothesis at the two bodies
--     opened at `★` (`caseInstInst`).  Example: both sides
--     `inst (？X ↦ X!) : ∀X.X→X ∼ ★→★` on `Λ ƛ x`.
--   * Both sides take `β-inst` (`allocLR`, in `worldLR w ★`: one counted
--     step in each direction); the source's pair clause at
--     `sdesc [α] [α′] (desc ★⊑★ [] [])` relates the two instantiations;
--     the main conversion lemma in pair mode reveals α and α′ as `★`
--     (`SealNewP`); the substitution X := `★` on both sides (`SubI★★`)
--     gives the bodies at `A [★] ⊑ A′ [★]`; then the hypothesis at the
--     casts, read in the futures of the allocation (`IH.hyp₂`: case 6's
--     `CastR` on both sides).
--   * Case 4 against a right cast that moves (`caseInstOnly`): a left
--     `inst` from a source `∀⊑` (X left-only), against any right cast
--     c′: `proof.LR.CaseLInst`'s `InstL` (the left's allocation, the
--     clause, the left reveal, X := `★`) with the right in the frame
--     `□ ⟨ c′ ⟩`, then the hypothesis at the body closed at `★` against
--     c′ (`ihB`, the right's cast read by `HypL.castR₂`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤⇒≤′;
  ≤′⇒≤)
open import Data.Product using (_,_; proj₁)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; ↑⇝_; renameᵐ⇝)
open import proof.Coercion using (⌈⌉-renameᵐ; ⌈⌉-↑; ⌈⌉-close-inst)
open import CastTerms using (Term; Value; _⟨_⟩; _⦂∀_[_]; ⇑ᵗᵐ; ⊢•)
open import Reduction using (bind; []; _∷_; β-inst; _—→[_]_; ↠-refl;
  applyBody;
  ↠-step)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (embedᶜˢ; more; none)
open import proof.LR.Frame using (cast)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq;
  typing-shiftᵗ-bind)
open import proof.TypeSafety.Preservation using (reveal-zero-typing;
  applyBody-open-zero)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰᵍ-map; _≈ᴵ_; ≈ᴵ-sym;
  ≈ᴵ-trans; ↑ᴵ-trans)
open import proof.LR.Monotone using (GoodI-↑; leafBelowS-good; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-anti-≺;
  ℰ-anti-≻; mplug; renameMFrame)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.SubstLemma using (SubI; sl≡; sr≡; sonly; spair;
  SubI-↑; 𝒱-subst; 𝒱-XY; 𝒱-X★; leafBelow-⇔; ℰᵍ-map⁺; to; from; iff;
  _⇔_; substᵗ-∘)
open import proof.LR.PrecisionSubst using (singleˢ; substᵖ)
open import proof.LR.ConvSyntax using (sealₛ; renₛ)
open import proof.LR.ConvLemma using (ConvI; ConvI-newP; ConvI-↑; FreshI;
  fgood; fP; fO; forc; m-pair; PreM-just; PreS; PreS-↑; _,ᵖ_; PreB-ext;
  revRen; ⟨rev⟩-ren; revM-↑; rconv-↑; RS-↑;
  shift-ty; shift-term; open0; annot; new-bind;
  bind-Σ; PreB; PreB-↑; _↑ˢ_; PreB-body; FreshP-↑; FreshO-↑; both;
  embed-bind; embed-var; pre-typed; pre≡; worldLR; extLR; stᴬ; tagsLR; ιT;
  okBindLR; module SealNewP; worldL; extL)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.ConvClose using (PreB-map; oracle-all)
open import proof.LR.ConvMain using (revC)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; νL;
  νR; srcI; good; goodS; freshP; freshO; freshR; freshPS; freshOS;
  freshRS; starFree; starFreeR; var; varF; VarI; VarI-≅; ren≡★; _⟪_⟫; ls;
  ren-refl)
open import proof.LR.ConvLambda using (revL₀; revL₁)
open import proof.LR.ConvMain using (allOnlyG→Cl; nv⊑var; ⊑ι-closed)
open import proof.LR.Case7 using (𝒱→only)
open import proof.LR.CastSubst using (module CastR; Agree; agree-ren;
  agree-flip; renAfter)
open import proof.LR.Case6 using (to-∘∘; retype; PreB-open)
open import proof.LR.CaseLInst using (cwL; instB★; core★; cl★; module HypL;
  module InstL; p★; subG₀; subG₁)

------------------------------------------------------------------------
-- Both sides allocate
------------------------------------------------------------------------

-- one store step on each side: each direction counts one of them
allocLR : ∀ d {n} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {T : Ty (ΔL w)}
    {R : Ty (storeR w)} {Ml : Term (ΔL w)} {Ml′ : Term (suc (ΔL w))}
    {Mr : Term (storeR w)} {Mr′ : Term (suc (storeR w))}
  → Ml —→[ bind T ] Ml′ → Mr —→[ bind R ] Mr′
  → (∀ {s} → suc s ≤ n
       → ℰ d s p (worldLR w R) (δ ↑ᴵ extLR w T R) Ml′ Mr′)
  → ℰ d n p w δ Ml Mr
allocLR ≺ {zero} p sl sr k = ℰ-zero ≺ p _
allocLR ≺ {suc s} p {w} {T = T} {R} sl sr k =
  ℰ-anti-≺ p (more sl none) (↠-step sr ↠-refl) (stᴬ w R) (tagsLR w R)
    (okBindLR w T R) (k ≤-refl)
allocLR ≻ {zero} p sl sr k = ℰ-zero ≻ p _
allocLR ≻ {suc s} p {w} {T = T} {R} sl sr k =
  ℰ-anti-≻ p (↠-step sl ↠-refl) (more sr none) (stᴬ w R) (tagsLR w R)
    (okBindLR w T R) (k ≤-refl)

------------------------------------------------------------------------
-- The substitution X := ★ on both sides at the revealed leaf
------------------------------------------------------------------------

-- `★⊑★` does not read the correspondence or the interpretation
★⇔ : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} w
    {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    {V V′}
  → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ ⇔ 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
★⇔ ≺ k w = iff (λ r → r) (λ r → r)
★⇔ ≻ zero w = iff (λ r → r) (λ r → r)
★⇔ ≻ (suc k) w = iff (λ r → r) (λ r → r)

-- X paired at `★`, `★` with the leaf of `★⊑★` (bound b) is X := `★`
SubI★★ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} d {b n} (le : b ≤′ n) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → SubI (singleˢ (★⊑★ {Φ = Φ})) d b w
      (extPairI ★ ★ (sem (leafBelowS d le (sdesc [] [] core★))) δ) δ
sl≡ (SubI★★ d le w δ) zero = refl
sl≡ (SubI★★ d le w δ) (suc X) = refl
sr≡ (SubI★★ d le w δ) zero = refl
sr≡ (SubI★★ d le w δ) (suc Y) = refl
sonly (SubI★★ d le w δ) (only-pair x) e {k} pos lt = 𝒱-X★ d k x _
spair (SubI★★ d le w δ) ↔-here {w′} e {k} lt {Vl} {Vr} =
  iff (λ r → to (★⇔ d k w′) (to (leafBelow-⇔ d le ★⊑★ []ᵛ []ᵛ lt w′ _ _) r))
      (λ r → from (leafBelow-⇔ d le ★⊑★ []ᵛ []ᵛ lt w′ _ _)
               (from (★⇔ d k w′) r))
spair (SubI★★ d le w δ) (↔-pair x) e {k} lt = 𝒱-XY d k x _

-- the bodies at X := ★ on both sides
p★★ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → pair Φ ⊢ A ⊑ A′
  → Φ ⊢ A [ ★ ]ᵗ ⊑ A′ [ ★ ]ᵗ
p★★ {Φ = Φ} p = substᵖ (singleˢ (★⊑★ {Φ = Φ})) p

------------------------------------------------------------------------
-- `inst` against `inst`
------------------------------------------------------------------------

module InstInst {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {A′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    ⦃ Anv′ : NonVar A′ ⦄ ⦃ zA′ : zero ∈ᵗ A′ ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (c′ : instᵐ ν′ ⊢ A′ ∼ ⇑ᵗ B′)
    (ih : CastCase (c [ ★/0 ]ᶜ) (c′ [ ★/0 ]ᶜ))
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ A′)) (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (t : Typedᴿ w (substᵗ (δr (srcI h)) (`∀ A′)) Vr)
    (hyp : allPair d n p₁ w (srcI h) Vl Vr)
    (ne : substᵗ (δl δ) B ≢ ★) (ne′ : substᵗ (σR h) B′ ≢ ★)
  where

  A₀ : Ty (suc (ΔL w))
  A₀ = substᵗ (extsᵗ (δl δ)) A

  A₀′ : Ty (suc (storeR w))
  A₀′ = substᵗ (extsᵗ (σR h)) A′

  -- the two body casts, closed at `★`
  clL = cl★ (sL h) c
  clR = cl★ (sR h) c′

  -- the instantiations at α and α′, before the reveals
  Il : Term (suc (ΔL w))
  Il = ⇑ᵗᵐ Vl ⦂∀ (bind ★ ▷ᵇ A₀) [ ＇ zero ]

  Ir : Term (suc (storeR w))
  Ir = ⇑ᵗᵐ Vr ⦂∀ (bind ★ ▷ᵇ A₀′) [ ＇ zero ]

  Ml₁ : Term (suc (ΔL w))
  Ml₁ = Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩ ⟨ ⌈ clL ⌉ ⟩

  Mr₁ : Term (suc (storeR w))
  Mr₁ = Ir ⟨ 〖 zero , ★ ↑ A₀′ 〗♯ ⟩ ⟨ ⌈ clR ⌉ ⟩

  stepL : Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩ —→[ bind ★ ] Ml₁
  stepL = β-inst ⦃ Anv = substNonVar (extsᵗ (δl δ)) Anv ⦄
    ⦃ z∈A = subst-∈ᵗ zA var-∈ ⦄ vl ne
    (sym (trans (cong ↑⇝_ (⌈⌉-close-inst cI)) (⌈⌉-↑ (cI [ ★/0 ]ᶜ))))
    where
    cI = subst-right-∼ (substᵗ-shift (δl δ) B)
      (subst∼ (inst-SubstEnv∼ (sL h)) c)

  stepR : Vr ⟨ ⌈ cwL (sR h) c′ ne′ ⌉ ⟩ —→[ bind ★ ] Mr₁
  stepR = β-inst ⦃ Anv = substNonVar (extsᵗ (σR h)) Anv′ ⦄
    ⦃ z∈A = subst-∈ᵗ zA′ var-∈ ⦄ vr ne′
    (sym (trans (cong ↑⇝_ (⌈⌉-close-inst cI)) (⌈⌉-↑ (cI [ ★/0 ]ᶜ))))
    where
    cI = subst-right-∼ (substᵗ-shift (σR h) B′)
      (subst∼ (inst-SubstEnv∼ (sR h)) c′)

  w₁ : World
  w₁ = worldLR w ★

  e₁ : w₁ ⊒ w
  e₁ = extLR w ★ ★

  -- the right's instantiation is typed (as in preservation's `β-inst`)
  typedI : Typedᴿ w₁ (substᵗ (δr (srcI h ↑ᴵ e₁)) (A′ [ ★ ]ᵗ))
    (Ir ⟨ 〖 zero , ★ ↑ A₀′ 〗♯ ⟩)
  typedI = typedᴿ (⇑ᵗ (A₀′ [ ★ ]ᵗ))
    (trans (pre≡ PB) (cong (renameᵗ (toRenameᵗ (ιʷ w₁))) eqT))
    (reveal-zero-typing A₀′ ★
      (retype (applyBody-open-zero A₀′)
        (⊢• (typing-shiftᵗ-bind (pre-typed preC t)))))
    where
    PB : PreB w₁ (δr (srcI h ↑ᴵ e₁)) (σR h ↑ˢ e₁) (A′ [ ★ ]ᵗ)
    PB = PreB-↑ (PreB-open preC) e₁

    pwS : ∀ X → toRenameᵗ (ρS e₁) X ≡ suc X
    pwS X = embed-var ★ X

    pw : ∀ X → substᵗ (σR h ↑ˢ e₁) (singleSubᵗ ★ X)
      ≡ ⇑ᵗ (substᵗ (singleSubᵗ ★) (extsᵗ (σR h) X))
    pw zero = refl
    pw (suc Y) = trans (renameᵗ-cong (σR h Y) pwS)
      (cong ⇑ᵗ (sym (shift-openᵗ (σR h Y) ★)))

    eqT : substᵗ (σR h ↑ˢ e₁) (A′ [ ★ ]ᵗ) ≡ ⇑ᵗ (A₀′ [ ★ ]ᵗ)
    eqT = trans (substᵗ-∘ (σR h ↑ˢ e₁) (singleSubᵗ ★) A′)
      (trans (substᵗ-cong A′ pw)
        (trans (sym (renameᵗ-subst suc
                       (λ X → substᵗ (singleSubᵗ ★) (extsᵗ (σR h) X)) A′))
          (cong ⇑ᵗ (sym (substᵗ-∘ (singleSubᵗ ★) (extsᵗ (σR h)) A′)))))

  -- the casts, read in a future of the allocation (case 6's `CastR`, on
  -- both sides)
  module IH {w″} (e″ : w″ ⊒ w₁) where

    hτL : ∀ X → CastR.σC (sL h) (ρL e″) X ≡ δl ((δ ↑ᴵ e₁) ↑ᴵ e″) X
    hτL X =
      trans (CastR.σC-eq (sL h) (ρL e″) X)
        (sym (trans (renameᵗ-comp (toRenameᵗ (ρL e₁)) (toRenameᵗ (ρL e″))
                       (δl δ X))
          (renameᵗ-cong (δl δ X)
            (λ Y → cong (toRenameᵗ (ρL e″))
              (cong (λ ρ → toRenameᵗ ρ Y) (embed-bind ★))))))

    σ₂ : Δ′ ⇒ˢ storeR w″
    σ₂ = (σR h ↑ˢ e₁) ↑ˢ e″

    hτR : ∀ Y → CastR.σC (sR h) (ρS e″) Y ≡ σ₂ Y
    hτR Y =
      trans (CastR.σC-eq (sR h) (ρS e″) Y)
        (sym (trans (renameᵗ-comp (toRenameᵗ (ρS e₁)) (toRenameᵗ (ρS e″))
                       (σR h Y))
          (renameᵗ-cong (σR h Y)
            (λ Y′ → cong (toRenameᵗ (ρS e″))
              (cong (λ ρ → toRenameᵗ ρ Y′) (embed-bind ★))))))

    sL₂ = CastR.envR (sL h) (ρL e″) hτL
    sR₂ = CastR.envR (sR h) (ρS e″) hτR

    module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
        (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
          ≡ CastR.νC (sL h) (ρL e″) ‼ X)
        {νR′ : Env∼ (storeR w‴)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
          ≡ CastR.νC (sR h) (ρS e″) ‼ Y) where

      e₃ : w‴ ⊒ w₁
      e₃ = ⊒-trans e‴ e″

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e₃ e₁

      pwL : ∀ X → toRenameᵗ (ρL e‴) (CastR.ρC (sL h) (ρL e″) X)
        ≡ toRenameᵗ (ρL E′) X
      pwL X = trans (to-∘∘ (ρL e‴) (ρL e″) wk↪ᵗ X)
        (cong (λ ρ → toRenameᵗ ((ρL e‴ ∘↪ ρL e″) ∘↪ ρ) X)
          (sym (embed-bind ★)))

      pwR : ∀ Y → toRenameᵗ (ρS e‴) (CastR.ρC (sR h) (ρS e″) Y)
        ≡ toRenameᵗ (ρS E′) Y
      pwR Y = trans (to-∘∘ (ρS e‴) (ρS e″) wk↪ᵗ Y)
        (cong (λ ρ → toRenameᵗ ((ρS e‴ ∘↪ ρS e″) ∘↪ ρ) Y)
          (sym (embed-bind ★)))

      -- the old variables keep their modes
      eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
      eνL′ X = trans (cong (νL′ ‼_) (sym (pwL X)))
        (trans (eνL (CastR.ρC (sL h) (ρL e″) X)) (CastR.eC (sL h) (ρL e″) X))

      eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν′ Y = trans (cong (νR′ ‼_) (sym (pwR Y)))
        (trans (eν (CastR.ρC (sR h) (ρS e″) Y)) (CastR.eC (sR h) (ρS e″) Y))

      sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂
      sR‴ = renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂

      aL : Agree (λ X → X)
        (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
      aL = agree-ren {ν₂ = νL′} {νL′} (CastR.ρC (sL h) (ρL e″))
        (toRenameᵗ (ρL e‴)) (toRenameᵗ (ρL E′)) (CastR.eC (sL h) (ρL e″))
        eνL eνL′ refl pwL (CastR.envR-old (sL h) (ρL e″) hτL)

      aR : Agree (λ Y → Y)
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h)) sR‴
      aR = agree-ren {ν₂ = νR′} {νR′} (CastR.ρC (sR h) (ρS e″))
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E′)) (CastR.eC (sR h) (ρS e″))
        eν eν′ refl pwR (CastR.envR-old (sR h) (ρS e″) hτR)

      δ₂t δ₂s : Interp Δ Δ′ (ΔL w‴) (ΔR w‴)
      δ₂t = ((δ ↑ᴵ e₁) ↑ᴵ e″) ↑ᴵ e‴
      δ₂s = (((δ ↑ᴵ e₁) ↑ᴵ e″) ⟪ leaf ((srcI h ↑ᴵ e₁) ↑ᴵ e″) ⟫) ↑ᴵ e‴

      ht : δ ↑ᴵ E′ ≈ᴵ δ₂t
      ht = ≈ᴵ-sym (≈ᴵ-trans (↑ᴵ-trans (δ ↑ᴵ e₁) e‴ e″)
        (↑ᴵ-trans δ e₃ e₁))

      hs : srcI h ↑ᴵ E′ ≈ᴵ δ₂s
      hs = ≈ᴵ-sym (≈ᴵ-trans (↑ᴵ-trans (srcI h ↑ᴵ e₁) e‴ e″)
        (↑ᴵ-trans (srcI h) e₃ e₁))

      var₂ : VarI Φs Φt d w‴ δ₂s δ₂t sL‴ sR‴
      var₂ = VarI-≅ d w‴ hs ht (λ Z → refl) (λ Y → refl) aL aR
        (CastHyp.var h E′ eνL′ eν′)

      varF₂ : VarI Φt Φs d w‴ δ₂t δ₂s (flip-SubstEnv∼ sL‴)
        (flip-SubstEnv∼ sR‴)
      varF₂ = VarI-≅ d w‴ ht hs (λ Z → refl) (λ Y → refl) (agree-flip aL)
        (agree-flip aR) (CastHyp.varF h E′ eνL′ eν′)

    hyp₂ : CastHyp Φs Φt d w″ ((δ ↑ᴵ e₁) ↑ᴵ e″) ν ν′
    hyp₂ = record
      { sL = sL₂
      ; σR = σ₂
      ; sR = sR₂
      ; ls = leaf ((srcI h ↑ᴵ e₁) ↑ᴵ e″)
      ; good = GoodI-↑ {δ = δ ↑ᴵ e₁} (GoodI-↑ {δ = δ} (good h) e₁) e″
      ; goodS = GoodI-↑ {δ = srcI h ↑ᴵ e₁}
          (GoodI-↑ {δ = srcI h} (goodS h) e₁) e″
      ; freshP = λ {Z} x → FreshP-↑ {d = d} e″ {L = leaf (δ ↑ᴵ e₁) Z}
          {rk = both} (FreshP-↑ {d = d} e₁ {L = leaf δ Z} {rk = both}
            (freshP h x))
      ; freshO = λ {Z} o → FreshO-↑ {d = d} e″ {L = leaf (δ ↑ᴵ e₁) Z}
          (FreshO-↑ {d = d} e₁ {L = leaf δ Z} (freshO h o))
      ; freshR = λ {Z} x → FreshR-↑ {d = d} e″ {L = leaf (δ ↑ᴵ e₁) Z}
          (FreshR-↑ {d = d} e₁ {L = leaf δ Z} (freshR h x))
      ; freshPS = λ {Z} x → FreshP-↑ {d = d} e″
          {L = leaf (srcI h ↑ᴵ e₁) Z} {rk = both}
          (FreshP-↑ {d = d} e₁ {L = ls h Z} {rk = both} (freshPS h x))
      ; freshOS = λ {Z} o → FreshO-↑ {d = d} e″
          {L = leaf (srcI h ↑ᴵ e₁) Z}
          (FreshO-↑ {d = d} e₁ {L = ls h Z} (freshOS h o))
      ; freshRS = λ {Z} x → FreshR-↑ {d = d} e″
          {L = leaf (srcI h ↑ᴵ e₁) Z}
          (FreshR-↑ {d = d} e₁ {L = ls h Z} (freshRS h x))
      ; starFree = λ Z ne₁ eq → starFree h Z ne₁
          (ren≡★ (toRenameᵗ (ρL e₁)) (ren≡★ (toRenameᵗ (ρL e″)) eq))
      ; starFreeR = λ Y ne₁ eq → starFreeR h Y ne₁
          (ren≡★ (toRenameᵗ (ρS e₁)) (ren≡★ (toRenameᵗ (ρS e″)) eq))
      ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
      ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
      }

    preC₂ : PreB w″ (δr ((δ ↑ᴵ e₁) ↑ᴵ e″)) (σR hyp₂) (A′ [ ★ ]ᵗ)
    preC₂ = PreB-↑ (PreB-↑ (PreB-open preC) e₁) e″

    preA₂ : PreB w″ (δr ((δ ↑ᴵ e₁) ↑ᴵ e″)) (σR hyp₂) B′
    preA₂ = PreB-↑ (PreB-↑ preA e₁) e″

    castL₂ : ∀ (Q : Term (ΔL w″))
      → Q ⟨ ⌈ subst∼ (sL hyp₂) (c [ ★/0 ]ᶜ) ⌉ ⟩
        ≡ Q ⟨ renameᵐ⇝ (ρL e″) ⌈ clL ⌉ ⟩
    castL₂ Q = trans (CastR.castR (sL h) (ρL e″) hτL c Q)
      (cong (λ c₀ → Q ⟨ c₀ ⟩) (sym (⌈⌉-renameᵐ (ρL e″) clL)))

    castR₂ : ∀ (Q : Term (storeR w″))
      → Q ⟨ ⌈ subst∼ (sR hyp₂) (c′ [ ★/0 ]ᶜ) ⌉ ⟩
        ≡ Q ⟨ renameᵐ⇝ (ρS e″) ⌈ clR ⌉ ⟩
    castR₂ Q = trans (CastR.castR (sR h) (ρS e″) hτR c′ Q)
      (cong (λ c₀ → Q ⟨ c₀ ⟩) (sym (⌈⌉-renameᵐ (ρS e″) clR)))

  -- the stages after the two allocations
  module AtS {s} (s< : suc s ≤ n) where

    le_s : s ≤′ n
    le_s = ≤⇒≤′ (≤-trans (n≤1+n s) s<)

    le_n : suc s ≤′ n
    le_n = ≤⇒≤′ s<

    α″ : TyVar (ΔR w₁)
    α″ = toRenameᵗ (ιʷ w₁) zero

    -- the clause's descriptor: α's and α′'s values, `★` inside
    cP : SDesc (ΔL w₁) (ΔR w₁)
    cP = sdesc (zero ∷ []) (rseal α″ ∷ []) core★

    Ls : Leaf (ΔL w₁) (ΔR w₁)
    Ls = sem (leafBelowS d le_s cP)

    Lt : Leaf (ΔL w) (ΔR w)
    Lt = sem (leafBelowS d le_n (sdesc [] [] core★))

    δsβ : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δsβ = extPairI (＇ zero) (ιT w₁ (＇ zero)) Ls (srcI h ↑ᴵ e₁)

    δtg : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δtg = extPairI ★ ★ Lt (srcI h) ↑ᴵ e₁

    σβ σg : suc Δ′ ⇒ˢ storeR w₁
    σβ = ＇ zero •ˢ (σR h ↑ˢ e₁)
    σg = (★ •ˢ σR h) ↑ˢ e₁

    fδ : FreshI Φs d s both w (srcI h) (σR h)
    fgood fδ = goodS h
    fP fδ = freshPS h
    fO fδ = freshOS h
    forc fδ = oracle-all d s

    hβ : ConvI d s both w₁ (m-pair {Φ = pair Φs} ↔-here zero) zero δsβ δtg
      σβ σg
    hβ = ConvI-newP e₁ (new-bind ★) {Ls = Ls} {Lt = Lt} {Tl = ★} {Tr = ★}
      (new-bind ★) ≤-refl fδ (leafBelowS-good d le_s cP)
      (leafBelowS-good d le_n (sdesc [] [] core★))
      (proj₁ (oracle-all d (suc s)) le_n ≤-refl (sdesc [] [] core★)
        ((λ ()) , (λ ())) ★ refl)
      (SealNewP.sealNewP d le_s le_n (n≤1+n s) e₁ [] [] core★ zero
        {Φ = Φs} {δt = srcI h} {σt = σR h} zero refl)
      (bind-Σ (ΣR w) ★)

    -- the source's pair clause at α, α′
    B₀ : Ty (suc (storeR w₁))
    B₀ = substᵗ (extsᵗ (σR h ↑ˢ e₁)) A′

    clause : ℰ d s p₁ w₁ δsβ Il Ir
    clause =
      ℰᵍ-≡
        (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term ★ Vl)
          (annot ★ (δl δ) A))
        (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term ★ Vr)
          (annot ★ (σR h) A′))
        (ℰᵍ-map d s w₁
          (λ le′ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le′ le_s) le′ p₁ w″)
          (hyp e₁ le_s cP ((λ ()) , (λ ())) (＇ zero) refl B₀
            (PreB-body A′ (PreB-↑ preC e₁))))

    psβ : PreS w₁ δsβ δtg σβ σg A′
    psβ = PreB-ext A′ (PreB-↑ preC e₁) (＇ zero) ,ᵖ
      PreB-↑ (PreB-ext A′ preC ★) e₁

    -- the reveals of α and α′ as `★`
    K : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w₃ (δsβ ↑ᴵ e₃) Ql Qr
      → ℰ d k p₁ w₃ (δtg ↑ᴵ e₃)
          (mplug (renameMFrame (ρL e₃)
            (just (cast 〖 zero , ★ ↑ A₀ 〗♯))) Ql)
          (mplug (renameMFrame (ρS e₃)
            (just (cast 〖 zero , ★ ↑ A₀′ 〗♯))) Qr)
    K e₃ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡
        (trans (revRen e₃ mβ (sealₛ zero) δsβ δtg Ql A)
          (⟨rev⟩-ren (ρL e₃) refl (sealₛ zero) (shift-ty ★ ★)
            (open0 ★ (δl δ) A)))
        (trans (revM-↑ e₃ (rconv-↑ (ρL e₃) (ρS e₃) mβ σg) (sealₛ zero) σβ
                 Qr A′)
          (⟨rev⟩-ren (ρS e₃) refl (sealₛ zero) (shift-ty ★ ★)
            (open0 ★ (σR h) A′)))
        (revC d p₁ (ConvI-↑ e₃ hβ) (renₛ (ρL e₃) (sealₛ zero))
          (RS-↑ (ρS e₃) (rconv-↑ (ρL e₃) (ρS e₃) mβ σg) (sealₛ zero))
          (PreM-just refl (PreS-↑ psβ e₃)) k≤s ql qr q)
      where
      mβ = m-pair {Φ = pair Φs} ↔-here zero

    inner : ℰ d s p₁ w₁ δtg (Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩)
      (Ir ⟨ 〖 zero , ★ ↑ A₀′ 〗♯ ⟩)
    inner = ℰ-bind₂ d s p₁ p₁ w₁ {δ₁ = δsβ} {δ₂ = δtg}
      (just (cast 〖 zero , ★ ↑ A₀ 〗♯))
      (just (cast 〖 zero , ★ ↑ A₀′ 〗♯)) clause K

    subI : SubI (singleˢ (★⊑★ {Φ = Φs})) d (suc s) w
      (extPairI ★ ★ Lt (srcI h)) (srcI h)
    subI = SubI★★ d le_n w (srcI h)

    -- X := ★ on both sides
    inner★ : ℰ d s (p★★ p₁) w₁ (srcI h ↑ᴵ e₁)
      (Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩) (Ir ⟨ 〖 zero , ★ ↑ A₀′ 〗♯ ⟩)
    inner★ =
      ℰᵍ-map⁺ d s w₁
        (λ le pos w₂ e₂ V V′ a →
          𝒱≤-cast d ≤′-refl le (p★★ p₁) w₂
            (to (𝒱-subst d _ (singleˢ ★⊑★) p₁ w₂
                  (SubI-↑ (SubI-↑ subI e₁) e₂) pos
                  (s≤s (≤′⇒≤ le)))
              (𝒱≤-cast d le ≤′-refl p₁ w₂ a)))
        inner

    -- the casts, by the induction hypothesis
    coreI : ℰ d s r w₁ (δ ↑ᴵ e₁) Ml₁ Mr₁
    coreI =
      ℰ-bind₂ᵀ d s (p★★ p₁) r w₁ {δ₁ = srcI h ↑ᴵ e₁} {δ₂ = δ ↑ᴵ e₁}
        (just (cast ⌈ clL ⌉)) (just (cast ⌈ clR ⌉)) typedI inner★
        (λ e″ {k} k≤ {Ql} {Qr} ql qr q tq →
          ℰᵍ-≡ (IH.castL₂ e″ Ql) (IH.castR₂ e″ Qr)
            (ih d k (p★★ p₁) r _ (IH.hyp₂ e″) (IH.preC₂ e″) (IH.preA₂ e″)
              ql qr (tq , q)))

  out : ℰ d n r w δ (Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩)
    (Vr ⟨ ⌈ cwL (sR h) c′ ne′ ⌉ ⟩)
  out = allocLR d r stepL stepR (λ s< → AtS.coreI s<)

-- `inst` against `inst` at a source `∀⊑∀`
caseInstInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {A′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    ⦃ Anv′ : NonVar A′ ⦄ ⦃ zA′ : zero ∈ᵗ A′ ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★)
    (c′ : instᵐ ν′ ⊢ A′ ∼ ⇑ᵗ B′) (B′≢★ : B′ ≢ ★)
  → CastCase (c [ ★/0 ]ᶜ) (c′ [ ★/0 ]ᶜ)
  → ∀ {Φs Φt : Corr Δ Δ′} (p₁ : pair Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′)
  → ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ A′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (Vl ⟨ ⌈ subst∼ (sL h) ((inst c) B≢★) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) ((inst c′) B′≢★) ⌉ ⟩)
caseInstInst {B = B} {B′ = B′} c B≢★ c′ B′≢★ ih p₁ r d n w {δ} h pC pA vl
    vr hyp
    with substᵗ (δl δ) B ≟Ty ★ | substᵗ (σR h) B′ ≟Ty ★
caseInstInst {B = B} {B′ = B′} ⦃ Anv ⦄ ⦃ zA ⦄ c B≢★ c′ B′≢★ ih p₁ r d n w
    {δ} h pC pA vl vr hyp | yes eq | _ =
  ⊥-elim (instB★ Anv zA c B≢★ (δl δ) eq)
caseInstInst {B = B} {B′ = B′} ⦃ Anv′ = Anv′ ⦄ ⦃ zA′ = zA′ ⦄ c B≢★ c′ B′≢★
    ih p₁ r d n w {δ} h pC pA vl vr hyp | no ne | yes eq′ =
  ⊥-elim (instB★ Anv′ zA′ c′ B′≢★ (σR h) eq′)
caseInstInst {B = B} {B′ = B′} c B≢★ c′ B′≢★ ih p₁ r ≺ n w {δ} h pC pA vl
    vr (t , a) | no ne | no ne′ =
  InstInst.out c c′ ih ≺ n p₁ r w h pC pA vl vr t a ne ne′
caseInstInst {B = B} {B′ = B′} c B≢★ c′ B′≢★ ih p₁ r ≻ n w {δ} h pC pA vl
    vr (t , a) | no ne | no ne′ =
  InstInst.out c c′ ih ≻ n p₁ r w h pC pA vl vr t a ne ne′

------------------------------------------------------------------------
-- `inst` against a right cast that moves, X left-only (case 4)
------------------------------------------------------------------------

-- the casts, from the hypothesis at the left's body closed at `★`
-- against the right cast
ihB : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {B : Ty Δ}
    {C′ D′ : Ty Δ′} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (c′ : ν′ ⊢ C′ ∼ D′)
  → CastCase (c [ ★/0 ]ᶜ) c′
  → ∀ d {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) D′
  → ∀ {w″} (e″ : w″ ⊒ worldL w) {k} {Ql Qr} → Value Ql → Value Qr
  → 𝒱ᵀ d k (p★ p₁) w″ ((srcI h ↑ᴵ extL w ★) ↑ᴵ e″) Ql Qr
  → ℰ d k r w″ ((δ ↑ᴵ extL w ★) ↑ᴵ e″)
      (Ql ⟨ ⌈ renameᵐᶜ (ρL e″) (cl★ (sL h) c) ⌉ ⟩)
      (mplug (renameMFrame (ρS e″)
        (just (cast ⌈ renameᵐᶜ (ρS (extL w ★)) (subst∼ (sR h) c′) ⌉))) Qr)
ihB c c′ ih d p₁ r w h pC pD e″ {k} {Ql} {Qr} ql qr hq =
  ℰᵍ-≡ (HypL.castL₂ d w h e″ c Ql)
    (trans (HypL.castR₂ d w h e″ c′ Qr)
      (cong (λ c₀ → Qr ⟨ c₀ ⟩) (sym (⌈⌉-renameᵐ (ρS e″) _))))
    (ih d k (p★ p₁) r _ (HypL.hyp₂ d w h e″)
      (PreB-↑ (PreB-↑ pC (extL w ★)) e″) (PreB-↑ (PreB-↑ pD (extL w ★)) e″)
      ql qr hq)

-- by the right type, as `caseLInstNo`
caseInstNo : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (c′ : ν′ ⊢ C′ ∼ D′)
  → CastCase (c [ ★/0 ]ᶜ) c′
  → ∀ d n {Φs Φt : Corr Δ Δ′} (a : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → (ne : substᵗ (δl δ) B ≢ ★)
  → ℰ d n r w δ (Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩) (Vr ⟨ ⌈ subst∼ (sR h) c′ ⌉ ⟩)
caseInstNo {C′ = ★} c c′ ih ≺ n a z p₁ r w h pC pD {Vr = Vr} vl vr
    (t , i , cl) ne =
  InstL.out c ≺ 0 n p₁ w h vl t cl ne (revL₀ ≺ both p₁) (subG₀ ≺ n p₁) r
    _ (ren-refl (subst∼ (sR h) c′) Vr) (ihB c c′ ih ≺ p₁ r w h pC pD)
caseInstNo {C′ = ★} c c′ ih ≻ zero a z p₁ r w h pC pD vl vr hyp ne =
  ℰ-zero ≻ r w
caseInstNo {C′ = ★} c c′ ih ≻ (suc k) a z p₁ r w h pC pD {Vr = Vr} vl vr
    (t , i , cl) ne =
  InstL.out c ≻ 1 (suc k) p₁ w h vl t (allOnlyG→Cl a z p₁ k w cl) ne
    (revL₁ both a p₁) (subG₁ k a z p₁) r _ (ren-refl (subst∼ (sR h) c′) Vr)
    (ihB c c′ ih ≻ p₁ r w h pC pD)
caseInstNo {C′ = ＇ Y} c c′ ih d n a z p₁ r w h pC pD vl vr hyp ne =
  ⊥-elim (nv⊑var p₁ a)
caseInstNo {C′ = ‵ ι} c c′ ih d n a z p₁ r w h pC pD vl vr hyp ne =
  ⊥-elim (⊑ι-closed p₁ z)
caseInstNo {C′ = C₁ ⇒ C₂} c c′ ih d n a z p₁ r w h pC pD {Vr = Vr} vl vr
    (t , cl) ne =
  InstL.out c d 0 n p₁ w h vl t (𝒱→only d n a z p₁ (λ ()) w cl) ne
    (revL₀ d both p₁) (subG₀ d n p₁) r _ (ren-refl (subst∼ (sR h) c′) Vr)
    (ihB c c′ ih d p₁ r w h pC pD)
caseInstNo {C′ = `∀ C₁} c c′ ih d n a z p₁ r w h pC pD {Vr = Vr} vl vr
    (t , cl) ne =
  InstL.out c d 0 n p₁ w h vl t (𝒱→only d n a z p₁ (λ ()) w cl) ne
    (revL₀ d both p₁) (subG₀ d n p₁) r _ (ren-refl (subst∼ (sR h) c′) Vr)
    (ihB c c′ ih d p₁ r w h pC pD)

-- case 4 against a right cast that moves: a left `inst` from a source
-- `∀⊑` (X left-only), the hypothesis at its body closed at `★` against
-- the whole right cast
caseInstOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {B : Ty Δ} {C′ D′ : Ty Δ′} ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) (c′ : ν′ ⊢ C′ ∼ D′)
  → CastCase (c [ ★/0 ]ᶜ) c′
  → ∀ d n {Φs Φt : Corr Δ Δ′} (a : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ D′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) D′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (Vl ⟨ ⌈ subst∼ (sL h) ((inst c) B≢★) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) c′ ⌉ ⟩)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    with substᵗ (δl δ) B ≟Ty ★
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (δl δ) eq)
caseInstOnly {B = B} c B≢★ c′ ih d n a z p₁ r w {δ} h pC pD vl vr hyp
    | no ne = caseInstNo c c′ ih d n a z p₁ r w h pC pD vl vr hyp ne
