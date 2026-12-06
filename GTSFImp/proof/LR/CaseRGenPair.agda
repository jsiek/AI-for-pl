module proof.LR.CaseRGenPair where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `gen`
--     from `∀⊑` (X left-only) to `∀⊑∀` (X paired): the row
--     `rowGenPairR : GenPairR` of `proof.LR.CastInductionR`, case 7
--     (`proof.LR.Case7`, `Main`) without the left `∀ᶜ`.
--   * Example: left `Λ ƛ x`, right `(ƛ y) ⟨gen ((Y!) ↦ (？Y))⟩`, from
--     `∀X.X→X ⊑ ★→★` to `∀X.X→X ⊑ ∀Y.Y→Y`.  At a clause (T, T₀, R) of
--     the target's pair value the left instantiates with no step, the
--     right takes `β-gen` and allocates α′ := T₀; the hypothesis's
--     left-only clause at T with the leaf "tagged and sealed by α′, then
--     R", then the lemma at the `gen` body (smaller), inside the right's
--     reveal of α′ (`revR`).
--   * The lemma at the body is at the source `gonly Φs` (X left-only, α′
--     paired with nothing) and the target `pair Φt`.  Its base cases at
--     X are the right-only `genFromR` (the right's `？α′`, by the right's
--     `tag-untag`: `genFromBaseR`) and `genToR` (the right's `α′!`, a
--     value: `genToBaseR`); at the old variables the hypothesis's
--     (`VarIR-extG`, `VarIR-extGF`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s; z≤n; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; n<1+n;
  ≤⇒≤′)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj; _⦂∀_[_];
  _↑_; ⇑ᵗᵐ; renameᵗᵐ; GenSafe)
import CastTerms as CT
open import Reduction using (_—→[_]_; bind)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (e-gen)
open import proof.Consistency using (castSize; gen-safe; renameGenSafe;
  subst-left-gen-safe)
open import proof.LR.InterpProps using (_≈ˡ_; ≈ˡ-sym; ≈ˡ-trans; leaf≈;
  leafRel-resp; exts-cong; ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡; 𝒱-resp; _≈ᴵ_;
  ≈ᴵ-refl; ≈ᴵ-trans; ↑ᴵ-trans; ↑ᴵ-resp; δl≡)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  GoodI-extPairI; onlyLeafS-good; leafBelowS-good; leafBelowS-down;
  𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-stepR; ℰ-bind₂;
  ℰ-bind₂ᵀ; MFrame; mplug; renameMFrame; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★; SubI; sl≡;
  sr≡; sonly; spair; SubI-↑; 𝒱-subst)
open import proof.LR.CastSubst using (Agree; aself; ato; afrom; acto;
  acfrom; _≅ᶜ_; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; ren-after; rq-gen; ren-≅; sl-≅;
  ren-sl; ren-ren; irr; renAfter; agree-ren; agree-flip; subst-varᵗ)
open import proof.LR.CastLemma using (CastRel; CastRel-map; toW; fromW;
  toW-≅; fromW-≅; ℰ-down; ren≡★; renSE; only≢★; 𝒱-at; _⟪_⟫)
open import proof.LR.ConvLemma using (PreB; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-ext; PreS; PreS-↑; _,ᵖ_; ιT; new-bind; bind-Σ; shift-term;
  shift-ty; open0; stᴬ; pk-ren↑; pk-〖〗; embed-var; FreshP; FreshO;
  both; FreshP-↑; FreshO-↑)
open import proof.LR.ConvRight using (antiR₁; worldR; extR; tagsR;
  okBindR; FreshIR; FreshR; FreshR-↑; storeFreshR; RConvI; RConvI-↑;
  RConvI-newR; r-pair; revR; rcRenR; module SealNewR)
open import proof.LR.ConvClose using (oracle-all; oracleR-all)
open import proof.LR.ConvSyntax using (↑-pk)
open import proof.LR.ConvMain using (allPair-from; OnlyCl-mono; pre∀;
  ℰ-pairI)
open import proof.LR.Case6 using (upRefl; PreB-σ; FreshP-resp;
  FreshO-resp; FreshR-resp)
open import proof.LR.Case7 using (clauseIsTag; module GenLeaves;
  module OldVars; 𝒱→only; gonlyˢ; gonlyᵖ; PreB-⇑; pair→𝒱; β-gen′; cong₃)
open import proof.DGG.CenterRename using (toRenameᵗ-∘; _∘↪_)
open import proof.LR.WorldProps using (renameTy-id; repL-rename; ⊒-trans;
  WFDesc-rename)
open import proof.LR.PrecisionSubst using (substᵖ)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.Frame using (cast; reveal)
open import Conversion using (〖_,_↑_〗)
open import proof.LR.CaseRStatement
open import proof.LR.CaseRGen using (GenPairR)

------------------------------------------------------------------------
-- The base cases at the `gen` variable, the left value unmoved
------------------------------------------------------------------------

module GenLeavesR {n′ N} (le : n′ ≤′ N) {ΘL ΘR}
    (Xs : List (TyVar ΘL)) (α : TyVar ΘR) (Ys : List (Wrap ΘR))
    (c₀ : Desc ΘL ΘR) {w : World} (τL : ΘL ↪ᵗ ΔL w) (τR : ΘR ↪ᵗ ΔR w)
    where

  open GenLeaves le Xs α Ys c₀ {w = w} τL τR using (cT; RT; RH; untagR)

  module _ {Δ Δ′} {Φs : Corr Δ Δ′} {Φt : Corr Δ Δ′}
      {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} where

    -- `？α′` alone: the right's `tag-untag`
    genFromBaseR : ∀ d → GoodI δt
      → (∀ {m V V′} → leafRel d m w (leaf δs zero) V V′ → RH d m V V′)
      → (∀ {m V V′} → RT d m V V′ → leafRel d m w (leaf δt zero) V V′)
      → ∀ {μ′ : Env∼ (storeR w)} {αs} (s : μ′ ⊢★∼ ＇ αs)
      → toRenameᵗ (ιʷ w) αs ≡ renameVar τR α
      → ∀ k → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
          (X⊑Y (↔-here {Φ = Φt})) w δs δt (λ V → V)
          (λ V → V ⟨ ？_ ⦃ ＇ αs ⦄ ⦃ s ⦄ (id (＇ αs)) ⦃ nonstar-X ⦄ ⟩)
    genFromBaseR ≺ g hs ht s eα zero vl vr a =
      ℰ-zero ≺ (X⊑Y ↔-here) w
    genFromBaseR ≻ g hs ht s eα zero vl vr a =
      ℰ-zero ≻ (X⊑Y ↔-here) w
    genFromBaseR ≺ g hs ht s eα (suc j) vl vr a
        with untagR s eα vr
               (to (clauseIsTag ≺ le Xs α Ys c₀ j w τL τR) (hs a))
    genFromBaseR ≺ g hs ht s eα (suc j) vl vr a | W , vW , r , ut =
      ℰ-steps? ≺ (suc j) (X⊑Y ↔-here) w g stay (step ut) vl vW (ht r)
    genFromBaseR ≻ g hs ht s eα (suc j) vl vr a
        with untagR s eα vr
               (to (clauseIsTag ≻ le Xs α Ys c₀ j w τL τR) (hs a))
    genFromBaseR ≻ g hs ht s eα (suc j) vl vr a | W , vW , r , ut =
      ℰ-stepR ≻ j (X⊑Y ↔-here) w ut
        (ℰ-value ≻ j (X⊑Y ↔-here) w vl vW (ht r))

    -- `α′!` alone: the right is a value
    genToBaseR : ∀ d → GoodI δs
      → (∀ {m V V′} → leafRel d m w (leaf δt zero) V V′ → RT d m V V′)
      → (∀ {m V V′} → RH d m V V′ → leafRel d m w (leaf δs zero) V V′)
      → ∀ {μ′ : Env∼ (storeR w)} {αs} (s : μ′ ⊢ ＇ αs ∼★)
      → toRenameᵗ (ιʷ w) αs ≡ renameVar τR α
      → ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
          (X⊑★ (only-gonly-here {Φ = Φs})) w δt δs (λ V → V)
          (λ V → V ⟨ _! ⦃ ＇ αs ⦄ ⦃ s ⦄ (id (＇ αs)) ⦃ nonstar-X ⦄ ⟩)
    genToBaseR ≺ g ht hs s eα zero vl vr a =
      ℰ-zero ≺ (X⊑★ only-gonly-here) w
    genToBaseR ≻ g ht hs s eα zero vl vr a =
      ℰ-zero ≻ (X⊑★ only-gonly-here) w
    genToBaseR ≺ g ht hs {αs = αs} s eα (suc j) vl vr a =
      ℰ-steps? ≺ (suc j) (X⊑★ only-gonly-here) w g stay stay vl
        (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
        (hs (from (clauseIsTag ≺ le Xs α Ys c₀ j w τL τR) (eα , ht a)))
    genToBaseR ≻ g ht hs {αs = αs} s eα (suc j) vl vr a =
      ℰ-steps? ≻ (suc j) (X⊑★ only-gonly-here) w g stay stay vl
        (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
        (hs (from (clauseIsTag ≻ le Xs α Ys c₀ j w τL τR)
          (eα , leafBelowS-down ≻ le cT (n≤1+n j) w τL τR (ht a))))

------------------------------------------------------------------------
-- The base cases under the `gen` variable
------------------------------------------------------------------------

-- X left-only (`gonly`) on one side and paired on the other: at the old
-- variables the base cases before X, at X `new`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)}
    {μ₁ : Env∼ Δ′} {v : Var∼} {νR₁ νR₂ : Env∼ (storeR w)}
    {σR₁ : Δ′ ⇒ˢ storeR w} {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sR₁ : SubstEnv∼ μ₁ νR₁ σR₁} {sR₂ : SubstEnv∼ (v ∷ μ₁) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = OldVars d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = OldVars d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt

    uOt : ∀ {Z} (o : Φt ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o) w δ₁t V V′
      → 𝒱 d m (X⊑★ (only-pair o)) w δ₂t V V′
    uOt o a =
      to (𝒱-X★ d _ (only-pair o) w)
        (leafRel-resp d _ w (lvt _) (from (𝒱-X★ d _ o w) a))

    uOs : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o) w δ₁s V V′
      → 𝒱 d m (X⊑★ (only-gonly o)) w δ₂s V V′
    uOs o a =
      to (𝒱-X★ d _ (only-gonly o) w)
        (leafRel-resp d _ w (lvs _) (from (𝒱-X★ d _ o w) a))

  VarIR-extG : VarIR Φs Φt d w δ₁s δ₁t sR₁
    → (∀ k {v′} (eq′ : v ≡ v′) (t′ : ★ToVar v′)
         → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
             (X⊑Y (↔-here {Φ = Φt})) w δ₂s δ₂t (λ V → V)
             (λ V → V ⟨ fromW sR₂ zero eq′ t′ ⟩))
    → VarIR (gonly Φs) (pair Φt) d w δ₂s δ₂t sR₂
  VarIR.selfR (VarIR-extG vi new) (↔-gonly {Y = Y′} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′)))
      (VarIR.selfR vi x x′ k)
  VarIR.genToR (VarIR-extG vi new) (↔-gonly {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upO o (only-pair o))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genToR vi x o eq′ t′ k)
  VarIR.genFromR (VarIR-extG vi new) only-gonly-here ↔-here eq′ t′ k =
    new k eq′ t′
  VarIR.genFromR (VarIR-extG vi new) (only-gonly o) (↔-pair {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upP x (↔-pair x))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genFromR vi o x eq′ t′ k)
  VarIR.selfOR (VarIR-extG vi new) (only-gonly o) (only-pair o′) k a =
    uOt o′ (VarIR.selfOR vi o o′ k (S.dnO o (only-gonly o) a))

  VarIR-extGF : VarIR Φt Φs d w δ₁t δ₁s sR₁
    → (∀ k {v′} (eq′ : v ≡ v′) (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
             (X⊑★ (only-gonly-here {Φ = Φs})) w δ₂t δ₂s (λ V → V)
             (λ V → V ⟨ toW sR₂ zero eq′ t′ ⟩))
    → VarIR (pair Φt) (gonly Φs) d w δ₂t δ₂s sR₂
  VarIR.selfR (VarIR-extGF vi new) (↔-pair {Y = Y′} x) (↔-gonly x′) k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (S.upP x′ (↔-gonly x′))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′)))
      (VarIR.selfR vi x x′ k)
  VarIR.genToR (VarIR-extGF vi new) ↔-here only-gonly-here eq′ t′ k =
    new k eq′ t′
  VarIR.genToR (VarIR-extGF vi new) (↔-pair {Y = Y′} x) (only-gonly o)
      eq′ t′ k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (S.upO o (only-gonly o))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genToR vi x o eq′ t′ k)
  VarIR.genFromR (VarIR-extGF vi new) (only-pair o) (↔-gonly {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (T.dnO o (only-pair o)) (S.upP x (↔-gonly x))
      (λ V → refl) (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genFromR vi o x eq′ t′ k)
  VarIR.selfOR (VarIR-extGF vi new) (only-pair o) (only-gonly o′) k a =
    uOs o′ (VarIR.selfOR vi o o′ k (T.dnO o (only-pair o) a))

------------------------------------------------------------------------
-- The right's allocation alone
------------------------------------------------------------------------

oneStepR : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w′ : World} {δ : Interp Δ Δ′ (ΔL w′) (ΔR w′)} {Ml : Term (ΔL w′)}
    {Mr : Term (storeR w′)} {T₀ : Ty (storeR w′)}
    {Mr₁ : Term (suc (storeR w′))}
  → Mr —→[ bind T₀ ] Mr₁
  → (∀ {s} → s ≤ n′ → ℰ d s p (worldR w′ T₀) (δ ↑ᴵ extR w′ T₀) Ml Mr₁)
  → ℰ d n′ p w′ δ Ml Mr
oneStepR d p {w′} {T₀ = T₀} sr k =
  antiR₁ d p ≤-refl sr (stᴬ w′ T₀) (tagsR w′ T₀) (okBindR w′ T₀)
    (λ les s≤N up t → k s≤N)

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module MainGR {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
    (ih : CastCaseR c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (r₁ : pair Φt ⊢ A ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcIR h) Vl Vr)
    (ne : substᵗ (σR h) C′ ≢ ★)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  -- the right's body cast at w, and its `gen`
  cb₀ : genᵐ (νR h) ⊢ ⇑ᵗ (substᵗ σ₀ C′) ∼ substᵗ (extsᵗ σ₀) D
  cb₀ = subst-left-∼ (substᵗ-shift σ₀ C′)
    (subst∼ (gen-SubstEnv∼ (sR h)) c′)

  Dnv₀ : NonVar (substᵗ (extsᵗ σ₀) D)
  Dnv₀ = substNonVar (extsᵗ σ₀) Dnv

  zD₀ : zero ∈ᵗ substᵗ (extsᵗ σ₀) D
  zD₀ = subst-∈ᵗ zD var-∈

  crW : νR h ⊢ substᵗ σ₀ C′ ∼ `∀ (substᵗ (extsᵗ σ₀) D)
  crW = (gen_ ⦃ Dnv₀ ⦄ ⦃ zD₀ ⦄ cb₀) ne

  goal : ℰ d n (∀⊑∀ r₁) w δ Vl (Vr ⟨ crW ⟩)

  safe₀ : GenSafe cb₀
  safe₀ = gen-safe cb₀ ne Dnv₀ zD₀

  -- the right's body, at a clause of the target's `∀⊑∀` value
  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (wf : WFS cd) (T₀ : Ty (storeR w′))
      (eqT : rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀)
      (B₀ : Ty (suc (storeR w′)))
      (eqB : substᵗ (extsᵗ (δr (δ ↑ᴵ e))) D
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀)
    where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    Xs = SDesc.sealsL cd
    Ys = SDesc.sealsR cd
    cc = SDesc.core cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    σe : Δ′ ⇒ˢ storeR w′
    σe = σ₀ ↑ˢ e

    le′ : n′ ≤′ n
    le′ = ≤⇒≤′ le

    -- the right's annotation is the renamed `gen`'s target
    Bt : Ty (suc (storeR w′))
    Bt = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) D)

    eBg : substᵗ (extsᵗ σe) D ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ D)))

    eBt : Bt ≡ B₀
    eBt = trans (sym eBg) (pre∀ D (PreB-↑ preA e) eqB)

    -- the left's type application: no step
    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Ml : Term (ΔL w′)
    Ml = Vl′ ⦂∀ substᵗ (extsᵗ (δl δe)) A [ T ]

    -- the right's type application: `β-gen` allocates α′ := T₀
    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    cbe : genᵐ (renameEnv∼ ρs (νR h))
      ⊢ ⇑ᵗ (renameᵗ (toRenameᵗ ρs) (substᵗ σ₀ C′)) ∼ Bt
    cbe = subst-left-∼ (renameᵗ-shift (toRenameᵗ ρs) (substᵗ σ₀ C′))
      (rename∼ (extᵗ (toRenameᵗ ρs))
        (genᵐ-rename (toRenameᵗ ρs) (renameEnv∼-preserves ρs (νR h))) cb₀)

    safeE : GenSafe cbe
    safeE =
      subst-left-gen-safe (renameᵗ-shift (toRenameᵗ ρs) (substᵗ σ₀ C′))
        (renameGenSafe (extᵗ (toRenameᵗ ρs))
          (genᵐ-rename (toRenameᵗ ρs) (renameEnv∼-preserves ρs (νR h)))
          safe₀)

    stepR : renameᵗᵐ ρs (Vr ⟨ crW ⟩) ⦂∀ Bt [ T₀ ]
      —→[ bind T₀ ] ⇑ᵗᵐ Vr′ ⟨ cbe ⟩ ↑ 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗
    stepR = β-gen′ (renameᵗᵐ-preserves-Value ρs vr) safeE

    -- the world after the right's allocation
    w₁ : World
    w₁ = worldR w′ T₀

    e₁ : w₁ ⊒ w′
    e₁ = extR w′ T₀

    β″ : TyVar (ΔR w₁)
    β″ = toRenameᵗ (ιʷ w₁) zero

    Xs₁ = map (renameVar (ρL e₁)) Xs
    Ys₁ = map (renameWrap (ρR e₁)) Ys
    c₁ = renameDesc (ρL e₁) (ρR e₁) cc

    -- X's leaves: the target's behind a seal at α′, the source's behind
    -- a tag and that seal, the goal's
    cT₁ : SDesc (ΔL w₁) (ΔR w₁)
    cT₁ = sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁

    cH₁ : SDesc (ΔL w₁) (ΔR w₁)
    cH₁ = sdesc Xs₁ (rtag β″ ∷ rseal β″ ∷ Ys₁) c₁

    ocH : OnlyS cH₁
    ocH = WFDesc-rename (ρL e₁) (ρR e₁) cc wf , tt

    Ls Lh : Leaf (ΔL w₁) (ΔR w₁)
    Ls = sem (leafBelowS d le′ cT₁)
    Lh = sem (onlyLeafS d le′ cH₁)

    Lt : Leaf (ΔL w′) (ΔR w′)
    Lt = sem (leafBelowS d (≤′-refl {n′}) cd)

    δ₁ δ₁s : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)
    δ₁ = δe ↑ᴵ e₁
    δ₁s = (srcIR h ↑ᴵ e) ↑ᴵ e₁

    -- the body's target (X paired at α′), source (X left-only behind
    -- α′'s tag), the goal's after α′'s reveal, and the hypothesis's
    -- clause
    δtβ δS : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δtβ = extPairI T (ιT w₁ (＇ zero)) Ls δ₁
    δS = extPairI T (ιT w₁ (＇ zero)) Lh δ₁s

    δtg : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δtg = extPairI T (ιT w′ T₀) Lt δe ↑ᴵ e₁

    δH : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
    δH = extOnlyI (repL Xs₁ c₁) Lh δ₁s

    ------------------------------------------------------------------
    -- The hypothesis's clause at the source descriptor
    ------------------------------------------------------------------

    eqRep : repL Xs₁ c₁ ≡ T
    eqRep = trans (repL-rename (ρL e₁) (ρR e₁) Xs cc) (renameTy-id T)

    gH : GoodI δH
    gH = GoodI-extOnlyI {T = repL Xs₁ c₁} {δ = δ₁s}
      (onlyLeafS-good d le′ cH₁)
      (GoodI-↑ {δ = srcIR h ↑ᴵ e} (GoodI-↑ {δ = srcIR h} (goodS h) e) e₁)

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w₁ δH Ml (⇑ᵗᵐ Vr′)
    clauseH s≤ =
      ℰ-down d s≤ p₁ w₁ gH
        (ℰᵍ-≡ eqL (shift-term T₀ Vr′)
          (ℰᵍ-map d n′ w₁
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le′) l p₁ w″ a)
            (OnlyCl-mono d 0 n p₁ e
              (𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp)) e₁ le′ cH₁ ocH)))
      where
      eqδ : ∀ X → δl δ₁s X ≡ δl δe X
      eqδ X = renameTy-id _

      eqL : renameᵗᵐ (ρL e₁) Vl′ ⦂∀ substᵗ (extsᵗ (δl δ₁s)) A
              [ repL Xs₁ c₁ ]
        ≡ Ml
      eqL = cong₃ (λ M C U → M ⦂∀ C [ U ]) (renameᵗᵐ-id Vl′)
        (substᵗ-cong A (exts-cong eqδ)) eqRep

    -- the right's value is typed
    typedH : Typedᴿ w₁ (substᵗ (δr δH) C′) (⇑ᵗᵐ Vr′)
    typedH =
      subst (Typedᴿ w₁ _) (shift-term T₀ Vr′)
        (Typedᴿ-≡ eqTy (Typedᴿ-mono e₁ (Typedᴿ-mono e (proj₁ hyp))))
      where
      eqTy : renameᵗ (toRenameᵗ (ρR e₁))
               (renameᵗ (toRenameᵗ (ρR e)) (substᵗ (δr (srcIR h)) C′))
        ≡ substᵗ (δr δH) C′
      eqTy = trans (cong (renameᵗ (toRenameᵗ (ρR e₁)))
                     (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′))
        (renameᵗ-subst (toRenameᵗ (ρR e₁)) _ C′)

    ------------------------------------------------------------------
    -- The lemma's hypotheses at the body, in every future of w₁
    ------------------------------------------------------------------

    module IH {w″} (e″ : w″ ⊒ w₁) where

      E₁ : w₁ ⊒ w
      E₁ = ⊒-trans e₁ e

      E : ∀ {w₃} → w₃ ⊒ w₁ → w₃ ⊒ w
      E e₃ = ⊒-trans e₃ E₁

      -- the old variables at w₁, the target's and the source's
      Dt : ∀ {w₃} (e₃ : w₃ ⊒ w₁) → δ₁ ↑ᴵ e₃ ≈ᴵ δ ↑ᴵ E e₃
      Dt e₃ = ≈ᴵ-trans (↑ᴵ-resp (↑ᴵ-trans δ e₁ e) e₃) (↑ᴵ-trans δ e₃ E₁)

      Ds : ∀ {w₃} (e₃ : w₃ ⊒ w₁) → δ₁s ↑ᴵ e₃ ≈ᴵ srcIR h ↑ᴵ E e₃
      Ds e₃ =
        ≈ᴵ-trans (↑ᴵ-resp (↑ᴵ-trans (srcIR h) e₁ e) e₃)
          (↑ᴵ-trans (srcIR h) e₃ E₁)

      -- the right's old store variables, renamed into w₃
      ρSE : ∀ {w₃} (e₃ : w₃ ⊒ w₁) X
        → toRenameᵗ (ρS (E e₃)) X
          ≡ toRenameᵗ (ρS e₃) (suc (toRenameᵗ ρs X))
      ρSE e₃ X =
        trans (toRenameᵗ-∘ (ρS e₃) (ρS e₁ ∘↪ ρs) X)
          (cong (toRenameᵗ (ρS e₃))
            (trans (toRenameᵗ-∘ (ρS e₁) ρs X)
              (embed-var T₀ (toRenameᵗ ρs X))))

      -- the right's environment: the `gen` body's, renamed into w″
      νe : Env∼ (storeR w′)
      νe = renameEnv∼ ρs (νR h)

      Gs : SubstEnv∼ (genᵐ ν′) (genᵐ νe) (extsᵗ σe)
      Gs = gen-SubstEnv∼ (renSE ρs (sR h))

      νR₂ : Env∼ (storeR w″)
      νR₂ = renameEnv∼ (ρS e″) (genᵐ νe)

      σ₂ : suc Δ′ ⇒ˢ storeR w″
      σ₂ Y = renameᵗ (toRenameᵗ (ρS e″)) (extsᵗ σe Y)

      sR₂ : SubstEnv∼ (genᵐ ν′) νR₂ σ₂
      sR₂ = renSE (ρS e″) Gs

      σeq : ∀ Y → renameᵗ (toRenameᵗ (ρS (E e″))) (σR h Y) ≡ σ₂ (suc Y)
      σeq Y =
        trans (renameᵗ-cong (σR h Y) (ρSE e″))
          (sym (trans (cong (renameᵗ (toRenameᵗ (ρS e″)))
                         (renameᵗ-comp (toRenameᵗ ρs) suc (σR h Y)))
            (renameᵗ-comp (λ X → suc (toRenameᵗ ρs X))
              (toRenameᵗ (ρS e″)) (σR h Y))))

      -- the closure of the old leaves, moved to w″
      module FreshAt (δX : Interp Δ Δ′ (ΔL w) (ΔR w))
          (DX : ∀ {w₃} (e₃ : w₃ ⊒ w₁)
            → ((δX ↑ᴵ e) ↑ᴵ e₁) ↑ᴵ e₃ ≈ᴵ δX ↑ᴵ E e₃)
          {Ψ : Corr Δ Δ′}
          (hP : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
            → FreshP d both w (leaf δX Z) (δl δ Z) (σR h Y′))
          (hO : ∀ {Z} → Ψ ∋ Z only → FreshO d w (leaf δX Z) (δl δ Z))
          (hR : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
            → FreshR d w (leaf δX Z) (σR h Y′))
        where

        δ₁X = (δX ↑ᴵ e) ↑ᴵ e₁

        fP : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
          → FreshP d both w″ (leaf (δ₁X ↑ᴵ e″) Z) (δl (δ₁ ↑ᴵ e″) Z)
              (σ₂ (suc Y′))
        fP {Z} {Y′} x =
          subst₂ (FreshP d both _ (leaf (δ₁X ↑ᴵ e″) Z))
            (sym (δl≡ (Dt e″) Z)) (σeq Y′)
            (FreshP-resp {rk = both} (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshP-↑ {d = d} (E e″) {L = leaf δX Z} {rk = both}
                (hP x)))

        fO : ∀ {Z} → Ψ ∋ Z only
          → FreshO d w″ (leaf (δ₁X ↑ᴵ e″) Z) (δl (δ₁ ↑ᴵ e″) Z)
        fO {Z} o =
          subst (FreshO d _ (leaf (δ₁X ↑ᴵ e″) Z)) (sym (δl≡ (Dt e″) Z))
            (FreshO-resp (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshO-↑ {d = d} (E e″) {L = leaf δX Z} (hO o)))

        fR : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
          → FreshR d w″ (leaf (δ₁X ↑ᴵ e″) Z) (σ₂ (suc Y′))
        fR {Z} {Y′} x =
          subst (FreshR d _ (leaf (δ₁X ↑ᴵ e″) Z)) (σeq Y′)
            (FreshR-resp (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshR-↑ {d = d} (E e″) {L = leaf δX Z} (hR x)))

      module Tg = FreshAt δ Dt (freshP h) (freshO h) (freshR h)
      module Sc = FreshAt (srcIR h) Ds (freshPS h) (freshOS h)
        (freshRS h)

      gLs = leafBelowS-good d le′ cT₁

      -- X's own leaves: the clause leaves' closure (the oracle), and a
      -- store variable on the right
      fPX : FreshP d both w₁ Ls T (＇ zero)
      fPX = subst (λ U → FreshP d both w₁ Ls U (＇ zero)) eqRep
        (proj₁ (oracle-all d n′) le′ ≤-refl cT₁
          (WFDesc-rename (ρL e₁) (ρR e₁) cc wf) (＇ zero) refl)

      fOX : FreshO d w₁ Lh T
      fOX = subst (FreshO d w₁ Lh) eqRep
        (proj₂ (oracle-all d n′) le′ ≤-refl cH₁)

      gtβ : GoodI δtβ
      gtβ = GoodI-extPairI {T = T} {T′ = ιT w₁ (＇ zero)} {δ = δ₁} gLs
        (GoodI-↑ {δ = δe} (GoodI-↑ {δ = δ} (good h) e) e₁)

      gS : GoodI δS
      gS = GoodI-extPairI {T = T} {T′ = ιT w₁ (＇ zero)} {δ = δ₁s}
        (onlyLeafS-good d le′ cH₁)
        (GoodI-↑ {δ = srcIR h ↑ᴵ e} (GoodI-↑ {δ = srcIR h} (goodS h) e)
          e₁)

      hyp₂ : CastHypR (gonly Φs) (pair Φt) d w″ (δtβ ↑ᴵ e″) (genᵐ ν′)
      hyp₂ = record
        { σR = σ₂
        ; sR = sR₂
        ; ls = leaf (δS ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δtβ} gtβ e″
        ; goodS = GoodI-↑ {δ = δS} gS e″
        ; freshP = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = Ls} {rk = both} fPX
            ; (↔-pair x) → Tg.fP x }
        ; freshO = λ { (only-pair o) → Tg.fO o }
        ; freshR = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = Ls}
                (storeFreshR {d = d} {N = n′} {w = w₁} {L = Ls} gLs
                  {γ′ = zero})
            ; (↔-pair x) → Tg.fR x }
        ; freshPS = λ { (↔-gonly x) → Sc.fP x }
        ; freshOS = λ
            { only-gonly-here → FreshO-↑ {d = d} e″ {L = Lh} fOX
            ; (only-gonly o) → Sc.fO o }
        ; freshRS = λ { (↔-gonly x) → Sc.fR x }
        ; starFreeR = λ
            { zero ne′ ()
            ; (suc Y) ne′ eq → starFreeR h Y ne′
                (ren≡★ (toRenameᵗ (ρS (E e″))) (trans (σeq Y) eq)) }
        ; varR = λ e‴ eν → Var.var₂ e‴ eν
        ; varRF = λ e‴ eν → Var.varF₂ e‴ eν
        }
        where
        module Var {w‴} (e‴ : w‴ ⊒ w″) {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ νR₂ ‼ Y) where

          e₃ : w‴ ⊒ w₁
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = E e₃

          δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
          δ₂t = (δtβ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δtβ ↑ᴵ e″) ⟪ leaf (δS ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δ₁ e‴ e″) Z)
            (leaf≈ (Dt e₃) Z))

          lvs : ∀ Z → leaf (srcIR h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δ₁s e‴ e″) Z)
            (leaf≈ (Ds e₃) Z))

          -- the right's old variables: the `gen` body's environment
          -- has the store's casts, shifted past α′
          π₁ : storeR w ⇒ʳ suc (storeR w′)
          π₁ X = suc (toRenameᵗ ρs X)

          e₁′ : ∀ X → genᵐ νe ‼ π₁ X ≡ νR h ‼ X
          e₁′ = renameEnv∼-preserves ρs (νR h)

          prs = renameEnv∼-preserves ρs (νR h)

          sh : ∀ {A′ B′} (c₀ : νR h ⊢ A′ ∼ B′)
            → rename∼ {μ = νe} {genᵐ νe} suc (λ Y → refl)
                (rename∼ {μ = νR h} {νe} (toRenameᵗ ρs) prs c₀)
              ≅ᶜ rename∼ {μ = νR h} {genᵐ νe} π₁ e₁′ c₀
          sh c₀ = ren-ren prs (λ Y → refl) e₁′ (λ X → refl) c₀

          a₀ : Agree suc (renAfter {ν′ = genᵐ νe} π₁ e₁′ (sR h)) Gs
          aself a₀ X = sh (SubstEnv∼.self (sR h) X)
          ato a₀ X q q′ = sh (SubstEnv∼.to-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.to-★ (sR h) X) q q′)
          afrom a₀ X q q′ = sh (SubstEnv∼.from-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.from-★ (sR h) X) q q′)
          acto a₀ X q q′ = sh (SubstEnv∼.cross-to-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-to-★ (sR h) X) q q′)
          acfrom a₀ X q q′ = sh (SubstEnv∼.cross-from-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-from-★ (sR h) X) q q′)

          π₃ : storeR w ⇒ʳ storeR w″
          π₃ X = toRenameᵗ (ρS e″) (π₁ X)

          e₃′ : ∀ X → νR₂ ‼ π₃ X ≡ νR h ‼ X
          e₃′ X = trans (renameEnv∼-preserves (ρS e″) (genᵐ νe) (π₁ X))
            (e₁′ X)

          a₁ : Agree suc (renAfter {ν′ = νR₂} π₃ e₃′ (sR h)) sR₂
          a₁ = agree-ren {ν₂ = νR₂} {νR₂} π₁ (toRenameᵗ (ρS e″)) π₃ e₁′
            (renameEnv∼-preserves (ρS e″) (genᵐ νe)) e₃′ refl (λ X → refl)
            a₀

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
          pw₂ X = sym (trans (ρSE e₃ X) (toRenameᵗ-∘ (ρS e‴) (ρS e″) _))

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (π₃ Y)) (e₃′ Y))

          aR : Agree suc
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

          -- the new variable: its right world casts are `？α′` and `α′!`
          τL : ΔL w₁ ↪ᵗ ΔL w‴
          τL = (id↪ᵗ ∘↪ ρL e‴) ∘↪ ρL e″

          τR : ΔR w₁ ↪ᵗ ΔR w‴
          τR = (id↪ᵗ ∘↪ ρR e‴) ∘↪ ρR e″

          eα : toRenameᵗ (ιʷ w‴)
                 (toRenameᵗ (ρS e‴) (toRenameᵗ (ρS e″) zero))
            ≡ renameVar τR β″
          eα = sym (trans (toRenameᵗ-∘ (id↪ᵗ ∘↪ ρR e‴) (ρR e″) β″)
            (trans (cong (λ r → toRenameᵗ r (toRenameᵗ (ρR e″) β″))
                     (∘↪-idˡ (ρR e‴)))
              (trans (cong (toRenameᵗ (ρR e‴)) (coh e″ zero))
                (coh e‴ (toRenameᵗ (ρS e″) zero)))))

          g₂t : GoodI δ₂t
          g₂t = GoodI-↑ {δ = δtβ ↑ᴵ e″} (GoodI-↑ {δ = δtβ} gtβ e″) e‴

          g₂s : GoodI δ₂s
          g₂s = GoodI-↑ {δ = δS ↑ᴵ e″} (GoodI-↑ {δ = δS} gS e″) e‴

          new : ∀ k {v′} (eq′ : ★∼X ≡ v′) (t′ : ★ToVar v′)
            → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
                (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t (λ V → V)
                (λ V → V ⟨ fromW (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴))
                                    eν sR₂) zero eq′ t′ ⟩)
          new k refl from★-dynamic =
            GenLeavesR.genFromBaseR le′ Xs₁ β″ Ys₁ c₁ τL τR d g₂t
              (λ r → r) (λ r → r) _ eα k

          newF : ∀ k {v′} (eq′ : flipVar∼ ★∼X ≡ v′) (t′ : VarTo★ v′)
            → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
                (X⊑★ (only-gonly-here {Φ = Φs})) w‴ δ₂t δ₂s (λ V → V)
                (λ V → V ⟨ toW (flip-SubstEnv∼
                                  (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴))
                                    eν sR₂)) zero eq′ t′ ⟩)
          newF k refl to★-dynamic =
            GenLeavesR.genToBaseR le′ Xs₁ β″ Ys₁ c₁ τL τR d g₂s
              (λ r → r) (λ r → r) _ eα k

          var₂ : VarIR (gonly Φs) (pair Φt) d w‴ δ₂s δ₂t
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarIR-extG d w‴ lvs lv aR (varR h E′ eν′) new

          varF₂ : VarIR (pair Φt) (gonly Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarIR-extGF d w‴ lvs lv (agree-flip aR) (varRF h E′ eν′)
            newF

      srcEq : (δS ↑ᴵ e″) ≈ᴵ srcIR hyp₂
      srcEq = ≈ᴵ-refl

      eqσ : ∀ Y → ((＇ zero •ˢ (σe ↑ˢ e₁)) ↑ˢ e″) Y ≡ σ₂ Y
      eqσ zero = refl
      eqσ (suc Y) =
        cong (renameᵗ (toRenameᵗ (ρS e″))) (shift-ty T₀ (σe Y))

      preC₂ : PreB w″ (δr (δtβ ↑ᴵ e″)) (σR hyp₂) (⇑ᵗ C′)
      preC₂ =
        PreB-σ eqσ
          (PreB-↑ (PreB-⇑ {T = ιT w₁ (＇ zero)} {T′ = ＇ zero}
            (PreB-↑ (PreB-↑ preC e) e₁)) e″)

      preA₂ : PreB w″ (δr (δtβ ↑ᴵ e″)) (σR hyp₂) D
      preA₂ = PreB-σ eqσ
        (PreB-↑ (PreB-ext D (PreB-↑ (PreB-↑ preA e) e₁) (＇ zero)) e″)

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ subst∼ (sR hyp₂) c′ ⟩ ≡ Q ⟨ renameᵐᶜ (ρS e″) cbe ⟩
      castR₂ Q =
        ≅ᶜ-⟨⟩ Q
          (≅-sym (rns ρ″ e₂ (ren-after ρ″ e₂ Gs) c′)
          ⟫ ren-≅ e₂ e₂
              (≅-sym (rns (extᵗ ρsv) eg
                (rq-gen (ren-after ρsv (renameEnv∼-preserves ρs (νR h))
                  (sR h)))
                c′))
          ⟫ ≅-sym (ren-≅ e₂ e₂
              (sl-≅ (renameᵗ-shift ρsv (substᵗ σ₀ C′)) _
              ⟫ ren-sl (extᵗ ρsv) eg (substᵗ-shift σ₀ C′)
                  (subst∼ (gen-SubstEnv∼ (sR h)) c′))))
        where
        ρ″ = toRenameᵗ (ρS e″)
        ρsv = toRenameᵗ ρs
        e₂ = renameEnv∼-preserves (ρS e″) (genᵐ νe)
        eg = genᵐ-rename ρsv (renameEnv∼-preserves ρs (νR h))

    -- the hypothesis's clause read at the orphan source
    subI : ∀ {N} → SubI (gonlyˢ {Ψ = Φs}) d N w₁ δH δS
    sl≡ (subI) zero = eqRep
    sl≡ (subI) (suc X) = refl
    sr≡ (subI) Y = refl
    sonly (subI) only-here e″ {k} pos lt = 𝒱-X★ d k only-gonly-here _
    sonly (subI) (only-only x) e″ {k} pos lt = 𝒱-X★ d k (only-gonly x) _
    spair (subI) (↔-only x) e″ {k} lt = 𝒱-XY d k (↔-gonly x) _

    -- the right's body cast, by the lemma at the body
    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δH ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δH ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δtβ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) nothing) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast cbe))) Qr)
    K s≤ e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K {s} s≤ e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ refl (IH.castR₂ e″ Qr)
        (ih d (suc j) (gonlyᵖ p₁) r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″)
          (IH.preA₂ e″) ql qr
          (Typedᴿ-≡ (sym (substᵗ-rename (δr (δtβ ↑ᴵ e″)) suc C′)) t ,
           𝒱-resp d (suc j) (gonlyᵖ p₁) _ (IH.srcEq e″)
             (𝒱-at d (suc j) (substᵗ-id A) (subst-varᵗ suc C′)
               (substᵖ gonlyˢ p₁) (gonlyᵖ p₁) _
               (to (𝒱-subst d (suc j) gonlyˢ p₁ _
                     (SubI-↑ (subI {N = suc s}) e″) (s≤s z≤n) (s≤s k≤))
                 q))))

    -- inside the right's reveal: the hypothesis's clause, then the cast
    coreE : ∀ {s} → s ≤ n′ → ℰ d s r₁ w₁ δtβ Ml (⇑ᵗᵐ Vr′ ⟨ cbe ⟩)
    coreE {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w₁ {δ₁ = δH} {δ₂ = δtβ}
        nothing (just (cast cbe)) typedH (clauseH s≤)
        (λ e″ k≤ ql qr q t → K s≤ e″ k≤ ql qr q t)

    ------------------------------------------------------------------
    -- The right's reveal of α′ as T₀ (the right-only lemma)
    ------------------------------------------------------------------

    σtβ σtg : suc Δ′ ⇒ˢ storeR w₁
    σtβ = ＇ zero •ˢ (σe ↑ˢ e₁)
    σtg = (T₀ •ˢ σe) ↑ˢ e₁

    fIR : FreshIR Φt d n′ w′ δe σe
    fIR = record
      { fgoodR = GoodI-↑ {δ = δ} (good h) e
      ; fR = λ {Z} z → FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h z)
      ; forcR = oracleR-all d n′
      }

    hβ : RConvI d n′ w₁ (r-pair {Φ = pair Φt} {X = zero} ↔-here zero)
      δtβ δtg σtβ σtg
    hβ = RConvI-newR e₁ (new-bind T₀) {Ls = Ls} {Lt = Lt} {Tr = T₀}
      {Tl = T} {T = T} (sym (renameTy-id T)) ≤-refl fIR
      (leafBelowS-good d le′ cT₁)
      (leafBelowS-good d (≤′-refl {n′}) cd)
      (oracleR-all d n′ (≤′-refl {n′}) ≤-refl cd wf T₀ eqT)
      (SealNewR.sealNewR d le′ (≤′-refl {n′}) ≤-refl e₁ Xs Ys cc {Φ = Φt}
        {δt = δe} {σt = σe} {T = T} zero eqT (upRefl d n′))
      (bind-Σ (ΣR w′) T₀)

    pA′ : PreB w′ (δr δe) σe (`∀ D)
    pA′ = PreB-↑ preA e

    psβ : PreS w₁ δtβ δtg σtβ σtg D
    psβ = PreB-ext D (PreB-↑ pA′ e₁) (＇ zero) ,ᵖ
      PreB-↑ (PreB-ext D pA′ T₀) e₁

    revα : MFrame (storeR w₁)
    revα = just (reveal 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗)

    K₂ : ∀ {s} → s ≤ n′ → ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k r₁ w₃ (δtβ ↑ᴵ e₃) Ql Qr
      → ℰ d k r₁ w₃ (δtg ↑ᴵ e₃) Ql
          (mplug (renameMFrame (ρS e₃) revα) Qr)
    K₂ s≤ e₃ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ refl
        (trans (rcRenR e₃ (r-pair {Φ = pair Φt} {X = zero} ↔-here zero)
                  σtβ σtg Qr D)
          (↑-pk (pk-ren↑ (toRenameᵗ (ρS e₃))
            (pk-〖〗 refl (shift-ty T₀ T₀)
              (trans (open0 T₀ σe D) eBg)))))
        (revR d r₁ (RConvI-↑ e₃ hβ) (PreS-↑ psβ e₃) (≤-trans k≤s s≤) ql qr
          q)

    inner : ∀ {s} → s ≤ n′
      → ℰ d s r₁ w₁ δtg Ml (⇑ᵗᵐ Vr′ ⟨ cbe ⟩ ↑ 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗)
    inner {s} s≤ =
      ℰ-bind₂ d s r₁ r₁ w₁ {δ₁ = δtβ} {δ₂ = δtg} nothing revα (coreE s≤)
        (λ e₃ k≤ ql qr q → K₂ s≤ e₃ k≤ ql qr q)

    ------------------------------------------------------------------
    -- The right's type application
    ------------------------------------------------------------------

    out : ℰ d n′ r₁ w′
      (extPairI T (rightTyS cd) (sem (leafBelowS d (≤′-refl {n′}) cd)) δe)
      Ml (renameᵗᵐ ρs (Vr ⟨ crW ⟩) ⦂∀ B₀ [ T₀ ])
    out =
      ℰ-pairI (sym eqT)
        (subst (λ X → ℰ d n′ r₁ w′ (extPairI T (ιT w′ T₀) Lt δe) Ml
                        (renameᵗᵐ ρs (Vr ⟨ crW ⟩) ⦂∀ X [ T₀ ]))
          eBt (oneStepR d r₁ stepR inner))

  goal = ℰ-value d n (∀⊑∀ r₁) w vl
    (vr 《 CT.genᵥ ⦃ Bnv = Dnv₀ ⦄ ⦃ z∈B = zD₀ ⦄ ne safe₀ 》)
    (pair→𝒱 d n r₁ w (allPair-from d n r₁ w {Vr = Vr ⟨ crW ⟩}
      (λ e le cd wf T₀ eqT B₀ eqB → Clause.out e le cd wf T₀ eqT B₀ eqB)))

-- the row: by the lemma at the `gen` body, below the `gen`'s size
rowGenPairR : GenPairR
rowGenPairR {C′ = C′} c C≢★ (e-gen e nI) ih dr n a z p₁ r₁ w h pC pA vl
    vr hyp with substᵗ (σR h) C′ ≟Ty ★
rowGenPairR {C′ = C′} c C≢★ (e-gen e nI) ih dr n a z p₁ r₁ w h pC pA vl
    vr hyp | yes eq = ⊥-elim (only≢★ (σR h) p₁ a C≢★ eq)
rowGenPairR {C′ = C′} c C≢★ (e-gen e nI) ih dr n a z p₁ r₁ w h pC pA vl
    vr hyp | no ne =
  MainGR.goal c C≢★ (ih c e (n<1+n (castSize c))) dr n a z p₁ r₁ w h pC
    pA vl vr hyp ne
