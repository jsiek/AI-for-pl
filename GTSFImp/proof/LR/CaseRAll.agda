module proof.LR.CaseRAll where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `∀ᶜ`
--     (`allR`), by the shapes of the two derivations:
--       - `∀⊑∀` to `∀⊑∀` (`MainPR`): `proof.LR.CaseAll`'s `MainP` with
--         the left cast absent.  At the target's pair clause both
--         instantiate, only the right also takes `β-∀` (counted in `≻`:
--         adding a right step costs nothing, `ℰ-stepR≤`); the
--         hypothesis's pair clause at the same descriptor, then the
--         lemma at the body cast c (smaller), the new variable paired on
--         both sides.  Its base case `selfR` is the right identity-cast
--         lemma alone (`selfPR`, as `selfPairW` without the left cast).
--       - `∀⊑` to `∀⊑`: `proof.LR.CaseROnly`, `MainOR`, with the lemma at
--         the same cast and the bodies (recursion on the derivation).
--       - the mixed shapes are impossible (`crossPOR`, `crossOPR`: the
--         body cast keeps the bound variable's positions, `keep→`), and a
--         source `∀X.X` relates nothing.
--   * Example: left `Λ ƛ x`, right `(Λ ƛ y) ⟨∀ᶜ (id Y ↦ id Y)⟩`, at
--     `∀X.X→X ⊑ ∀Y.Y→Y` on both sides.  At a clause both instantiate;
--     the right takes `β-∀` to `(ƛ y)⟨id T₀ ↦ id T₀⟩` and the bodies are
--     related by the lemma at `id Y ↦ id Y`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-refl; ≤-trans)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; all; _⦂∀_[_];
  renameᵗᵐ; ⊢•)
import CastTerms as CT
open import Reduction using (_—→_; β-id; β-∀)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (_≈ˡ_; ≈ˡ-sym; ≈ˡ-trans; leaf≈;
  ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡; ≈ᴵ-sym; ↑ᴵ-trans; leafRel-resp;
  transportLeaf-resp)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extPairI;
  leafBelowS-good; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; mplug;
  renameMFrame; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-steps?; stay; step)
open import proof.LR.CastSubst using (Agree; ≅ᶜ-⟨⟩; _⟫_; agree-ren;
  renAfter; agree-flip; module CastL; sym-≅; ⟨⟩-inj; sym-refl; aself;
  ≅-sym)
open import proof.LR.CastLemma using (CastRel; CastRel-map; CastRel-resp;
  ℰ-down; ren≡★; _⟪_⟫; toW-≅; fromW-≅)
open import proof.LR.CastCases using (noBotR)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-ext; PreB-body; pre-typed; FreshP; both; FreshP-↑; FreshO-↑)
open import proof.LR.ConvRight using (FreshR; FreshR-↑)
open import proof.LR.ConvClose using (oracle-all; oracleR-all)
open import proof.LR.ConvMain using (pre∀)
open import proof.LR.Case6 using (to-∘∘; retype)
open import proof.LR.Case7 using (pair→𝒱)
open import proof.LR.CaseAll using (𝒱→pair)
open import proof.DGG.CenterRename using (toRenameᵗ-∘)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.IdentityCast using (refl-rename; open-•; reflShape)
open import proof.LR.IdentityCastR using (ℰ-stepR≤; IdLeafR-transport;
  leafBelowS-closedR; pre↑; goodT; XY→leaf; leaf→XY)
open import proof.LR.Positions using (at★; ∈→at; keep→; keep←; pair→;
  only⊑; unall)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CaseRStatement
open import proof.LR.CaseROnly using (module MainOR)

------------------------------------------------------------------------
-- The impossible shapes
------------------------------------------------------------------------

-- source `∀⊑∀`, target `∀⊑`: the body cast keeps the bound variable
-- where the source pairs it, and the target puts `★` there
crossPOR : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C D : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν′ ⊢ C ∼ D → pair Φs ⊢ A ⊑ C → zero ∈ᵗ A
  → only Φt ⊢ A ⊑ `∀ D → ⊥
crossPOR c p₁ z r₁ with ∈→at z
crossPOR c p₁ z r₁ | π , x =
  at★ (keep→ c refl (pair→ p₁ ↔-here x)) (unall (only⊑ r₁ only-here x))

-- source `∀⊑`, target `∀⊑∀`
crossOPR : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C D : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν′ ⊢ C ∼ D → zero ∈ᵗ A → only Φs ⊢ A ⊑ `∀ C
  → pair Φt ⊢ A ⊑ D → ⊥
crossOPR c z p₁ r₁ with ∈→at z
crossOPR c z p₁ r₁ | π , x =
  at★ (keep← c refl (pair→ r₁ ↔-here x)) (unall (only⊑ p₁ only-here x))

------------------------------------------------------------------------
-- The base case at a new paired variable
------------------------------------------------------------------------

-- the right identity cast alone at the clause's paired variable, its
-- descriptor well formed (`selfPairW` without the left cast)
selfPR : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {n′ n} (le : n′ ≤′ n) {w}
    (cd : SDesc (ΔL w) (ΔR w)) (T₀ : Ty (storeR w))
  → rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → WFS cd
  → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δt
  → ∀ {w″} (e″ : w″ ⊒ w) {μ′ : Env∼ (storeR w″)}
  → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt})) w″
      (extPairI (leftTyS cd) (rightTyS cd) (sem (leafBelowS d le cd)) δs
        ↑ᴵ e″)
      (extPairI (leftTyS cd) (rightTyS cd) (sem (leafBelowS d le cd)) δt
        ↑ᴵ e″)
      (λ V → V)
      (λ V → V ⟨ refl∼ {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀) ⟩)
selfPR d k le {w} cd T₀ eqT wf δs δt gt {w″} e″ {μ′} {Vl} {Vr} vl vr r
    with reflShape {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀)
selfPR d k le {w} cd T₀ eqT wf δs δt gt {w″} e″ {μ′} {Vl} {Vr} vl vr r
    | inj₁ (b , eqb) =
  subst (λ c′ → ℰ d k (X⊑Y ↔-here) w″ _ Vl (Vr ⟨ c′ ⟩)) (sym eqb)
    (ℰ-steps? d k (X⊑Y ↔-here) w″ (goodT d le cd δt gt e″)
      stay (step (β-id vr)) vl vr
      (leaf→XY d k ↔-here w″ (XY→leaf d k ↔-here w″ r)))
selfPR d k le {w} cd T₀ eqT wf δs δt gt {w″} e″ {μ′} {Vl} {Vr} vl vr r
    | inj₂ i′ =
  ℰ-value d k (X⊑Y ↔-here) w″ vl (vr CT.《 i′ 》)
    (leaf→XY d k ↔-here w″
      (IdLeafR-transport d (leafBelowS-closedR d le cd wf) w″ (ρL e″)
        (ρR e″) k {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀)
        (pre↑ e″ T₀ eqT) vl vr i′ (XY→leaf d k ↔-here w″ r)))

------------------------------------------------------------------------
-- Under one more variable, paired on both sides
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)}
    {ν′ : Env∼ Δ′} {v : Var∼} {νR₁ νR₂ : Env∼ (storeR w)}
    {σR₁ : Δ′ ⇒ˢ storeR w} {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sR₁ : SubstEnv∼ ν′ νR₁ σR₁} {sR₂ : SubstEnv∼ (v ∷ ν′) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aR : Agree suc sR₁ sR₂)
  where

  private
    up : ∀ Z {m} w′ (e : w′ ⊒ w) {V V′}
      → leafRel d m w′ (leaf (δ₁t ↑ᴵ e) Z) V V′
      → leafRel d m w′ (leaf (δ₂t ↑ᴵ e) (suc Z)) V V′
    up Z w′ e =
      leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lvt Z))

    down : ∀ Z {m} {V V′} → leafRel d m w (leaf δ₂s (suc Z)) V V′
      → leafRel d m w (leaf δ₁s Z) V V′
    down Z = leafRel-resp d _ w (≈ˡ-sym (lvs Z))

    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-pair x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x a =
      to (𝒱-XY d _ x w) (down _ (from (𝒱-XY d _ (↔-pair x) w) a))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-pair x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e a =
      to (𝒱-XY d _ (↔-pair x) w′) (up _ w′ e (from (𝒱-XY d _ x w′) a))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-pair o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o a =
      to (𝒱-X★ d _ o w) (down _ (from (𝒱-X★ d _ (only-pair o) w) a))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-pair o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e a =
      to (𝒱-X★ d _ (only-pair o) w′)
        (up _ w′ e (from (𝒱-X★ d _ o w′) a))

    uO₀ : ∀ {Z} (o : Φt ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o) w δ₁t V V′
      → 𝒱 d m (X⊑★ (only-pair o)) w δ₂t V V′
    uO₀ o a =
      to (𝒱-X★ d _ (only-pair o) w)
        (leafRel-resp d _ w (lvt _) (from (𝒱-X★ d _ o w) a))

  VarIR-extP : VarIR Φs Φt d w δ₁s δ₁t sR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (λ V → V) (λ V → V ⟨ SubstEnv∼.self sR₂ zero ⟩))
    → VarIR (pair Φs) (pair Φt) d w δ₂s δ₂t sR₂
  VarIR.selfR (VarIR-extP v new) ↔-here ↔-here k = new k
  VarIR.selfR (VarIR-extP v new) (↔-pair {Y = Y′} x) (↔-pair x′) k =
    CastRel-map d k w (vP x) (uP x′) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′)))
      (VarIR.selfR v x x′ k)
  VarIR.genToR (VarIR-extP v new) (↔-pair {Y = Y′} x) (only-pair o) eq′ t′
      k =
    CastRel-map d k w (vP x) (uO o) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genToR v x o eq′ t′ k)
  VarIR.genFromR (VarIR-extP v new) (only-pair o) (↔-pair {Y = Y′} x) eq′
      t′ k =
    CastRel-map d k w (vO o) (uP x) (λ V → refl)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarIR.genFromR v o x eq′ t′ k)
  VarIR.selfOR (VarIR-extP v new) (only-pair o) (only-pair o′) k a =
    uO₀ o′ (VarIR.selfOR v o o′ k (vO o a))

------------------------------------------------------------------------
-- `∀⊑∀` to `∀⊑∀`
------------------------------------------------------------------------

module MainPR {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C D : Ty (suc Δ′)}
    (c′ : extᵐ ν′ ⊢ C ∼ D) (ih : CastCaseR c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ A ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHypR Φs Φt d w δ ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C))
    (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcIR h) Vl Vr)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  cr₁ : extᵐ (νR h) ⊢ substᵗ (extsᵗ σ₀) C ∼ substᵗ (extsᵗ σ₀) D
  cr₁ = subst∼ (ext-SubstEnv∼ (sR h)) c′

  crρ : ∀ {Θ} (ρ : storeR w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νR h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ σ₀) C)
      ∼ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ σ₀) D)
  crρ ρ = rename∼ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νR h))) cr₁

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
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

    TR : Ty (ΔR w′)
    TR = rightTyS cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    σe : Δ′ ⇒ˢ storeR w′
    σe = σ₀ ↑ˢ e

    L : Leaf (ΔL w′) (ΔR w′)
    L = sem (leafBelowS d le cd)

    δt₁ δS₁ : Interp (suc Δ) (suc Δ′) (ΔL w′) (ΔR w′)
    δt₁ = extPairI T TR L δe
    δS₁ = extPairI T TR L (srcIR h ↑ᴵ e)

    gt₀ : GoodI δe
    gt₀ = GoodI-↑ {δ = δ} (good h) e

    gs₀ : GoodI (srcIR h ↑ᴵ e)
    gs₀ = GoodI-↑ {δ = srcIR h} (goodS h) e

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = δe}
      (leafBelowS-good d le cd) gt₀

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = srcIR h ↑ᴵ e}
      (leafBelowS-good d le cd) gs₀

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    Ml : Term (ΔL w′)
    Ml = Vl′ ⦂∀ substᵗ (extsᵗ (δl δe)) A [ T ]

    Ct Bt : Ty (suc (storeR w′))
    Ct = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) C)
    Bt = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) D)

    eCg : substᵗ (extsᵗ σe) C ≡ Ct
    eCg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ C)))

    eBg : substᵗ (extsᵗ σe) D ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ D)))

    eBt : Bt ≡ B₀
    eBt = trans (sym eBg) (pre∀ D (PreB-↑ preA e) eqB)

    -- only the right's type application takes `β-∀`
    Mr₁ : Term (storeR w′)
    Mr₁ = (Vr′ ⦂∀ Ct [ T₀ ]) ⟨ crρ ρs [ T₀ ]ᶜ ⟩

    stepR : renameᵗᵐ ρs (Vr ⟨ ∀ᶜ cr₁ ⟩) ⦂∀ Bt [ T₀ ] —→ Mr₁
    stepR = β-∀ (renameᵗᵐ-preserves-Value ρs vr) refl

    -- the hypothesis's pair clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w′ δS₁ Ml (Vr′ ⦂∀ Ct [ T₀ ])
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ refl (cong (λ X → Vr′ ⦂∀ X [ T₀ ]) eCg)
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (𝒱→pair d n p₁ w (proj₂ hyp) e le cd wf T₀ eqT
              (substᵗ (extsᵗ σe) C) (PreB-body C (PreB-↑ preC e)))))

    -- the right's type application is typed
    typedH : Typedᴿ w′ (substᵗ (δr δS₁) C) (Vr′ ⦂∀ Ct [ T₀ ])
    typedH = typedᴿ (Ct [ T₀ ]ᵗ) eqTy (⊢• {A = T₀} tV)
      where
      tV = retype (cong `∀ eCg)
        (pre-typed (PreB-↑ preC e)
          (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) (`∀ C))
            (Typedᴿ-mono e (proj₁ hyp))))
      eqTy : substᵗ (δr δS₁) C ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (Ct [ T₀ ]ᵗ)
      eqTy =
        trans (cong (λ U → substᵗ (U •ˢ δr δe) C) eqT)
          (trans (pre≡ (PreB-ext C (PreB-↑ preC e) T₀))
            (cong (renameᵗ (toRenameᵗ (ιʷ w′)))
              (trans (open-• σe T₀ C) (cong (_[ T₀ ]ᵗ) eCg))))

    module IH {w″} (e″ : w″ ⊒ w′) where

      σ₂ : suc Δ′ ⇒ˢ storeR w″
      σ₂ = (T₀ •ˢ σe) ↑ˢ e″

      hR : ∀ Y → CastL.σC (sR h) ρs T₀ (ρS e″) Y ≡ σ₂ Y
      hR zero = refl
      hR (suc Y) =
        trans (CastL.σC-suc (sR h) ρs T₀ (ρS e″) Y)
          (sym (renameᵗ-comp (toRenameᵗ ρs) (toRenameᵗ (ρS e″)) (σ₀ Y)))

      νR₂ : Env∼ (storeR w″)
      νR₂ = renameEnv∼ (ρS e″) (renameEnv∼ ρs (νR h))

      sR₂ : SubstEnv∼ (extᵐ ν′) νR₂ σ₂
      sR₂ = CastL.envL (sR h) ρs T₀ (ρS e″) hR

      hyp₂ : CastHypR (pair Φs) (pair Φt) d w″ (δt₁ ↑ᴵ e″) (extᵐ ν′)
      hyp₂ = record
        { σR = σ₂
        ; sR = sR₂
        ; ls = leaf (δS₁ ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δt₁} gt₁ e″
        ; goodS = GoodI-↑ {δ = δS₁} gS₁ e″
        ; freshP = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = L} {rk = both} fPX
            ; (↔-pair {X = Z} x) → FreshP-↑ {d = d} e″ {L = leaf δe Z}
                {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)) }
        ; freshO = λ
            { (only-pair {X = Z} o) → FreshO-↑ {d = d} e″ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)) }
        ; freshR = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = L} fRX
            ; (↔-pair {X = Z} x) → FreshR-↑ {d = d} e″ {L = leaf δe Z}
                (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
        ; freshPS = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = L} {rk = both} fPX
            ; (↔-pair {X = Z} x) → FreshP-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { (only-pair {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = L} fRX
            ; (↔-pair {X = Z} x) → FreshR-↑ {d = d} e″
                {L = leaf (srcIR h ↑ᴵ e) Z}
                (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
        ; starFreeR = λ
            { zero ne′ eq → ne′ refl
            ; (suc Y) ne′ eq → starFreeR h Y ne′
                (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e″)) eq)) }
        ; varR = λ e‴ eν → Var.var₂ e‴ eν
        ; varRF = λ e‴ eν → Var.varF₂ e‴ eν
        }
        where
        fPX : FreshP d both w′ L T T₀
        fPX = proj₁ (oracle-all d n′) le ≤-refl cd wf T₀ eqT

        fRX : FreshR d w′ L T₀
        fRX = oracleR-all d n′ le ≤-refl cd wf T₀ eqT

        module Var {w‴} (e‴ : w‴ ⊒ w″) {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ νR₂ ‼ Y) where

          e₃ : w‴ ⊒ w′
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = ⊒-trans e₃ e

          δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
          δ₂t = (δt₁ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δt₁ ↑ᴵ e″) ⟪ leaf (δS₁ ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

          lvs : ∀ Z → leaf (srcIR h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcIR h ↑ᴵ e) e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans (srcIR h) e₃ e) Z))

          πR : storeR w ⇒ʳ storeR w″
          πR = CastL.πL (sR h) ρs T₀ (ρS e″)

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (πR X) ≡ toRenameᵗ (ρS E′) X
          pw₂ = to-∘∘ (ρS e‴) (ρS e″) ρs

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (πR Y)) (CastL.eπL (sR h) ρs T₀ (ρS e″) Y))

          sR‴ = renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂

          aR : Agree suc (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            sR‴
          aR = agree-ren {ν₂ = νR′} {νR′} πR (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) (CastL.eπL (sR h) ρs T₀ (ρS e″)) eν eν′
            refl pw₂ (CastL.envL-old (sR h) ρs T₀ (ρS e″) hR)

          -- the new variable's right world cast is `refl∼`
          selfZR : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ SubstEnv∼.self sR‴ zero ⟩
              ≡ Wr ⟨ refl∼ {μ = νR′} (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⟩
          selfZR Wr =
            trans (cong (λ cc → Wr ⟨ rename∼ (toRenameᵗ (ρS e‴)) eν cc ⟩)
                    (refl-rename (toRenameᵗ (ρS e″)) h″ T₀))
              (trans (cong (λ cc → Wr ⟨ cc ⟩)
                       (refl-rename (toRenameᵗ (ρS e‴)) eν
                         (renameᵗ (toRenameᵗ (ρS e″)) T₀)))
                (cong (λ A₀ → Wr ⟨ refl∼ {μ = νR′} A₀ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρS e″))
                            (toRenameᵗ (ρS e‴)) T₀)
                    (renameᵗ-cong T₀
                      (λ X → sym (toRenameᵗ-∘ (ρS e‴) (ρS e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρS e″) (renameEnv∼ ρs (νR h))

          selfZRF : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ SubstEnv∼.self (flip-SubstEnv∼ sR‴) zero ⟩
              ≡ Wr ⟨ refl∼ {μ = flipᵐ νR′}
                       (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⟩
          selfZRF Wr = ≅ᶜ-⟨⟩ Wr (sym-≅ (⟨⟩-inj (selfZR Wr)) ⟫ sym-refl _)

          new : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
            (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t (λ V → V)
            (λ V → V ⟨ SubstEnv∼.self sR‴ zero ⟩)
          new k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → refl) (λ V → sym (selfZR V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfPR d k le cd T₀ eqT wf (srcIR h ↑ᴵ e) δe gt₀ e₃))

          newF : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
            (X⊑Y (↔-here {Φ = Φs})) w‴ δ₂t δ₂s (λ V → V)
            (λ V → V ⟨ SubstEnv∼.self (flip-SubstEnv∼ sR‴) zero ⟩)
          newF k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → refl) (λ V → sym (selfZRF V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfPR d k le cd T₀ eqT wf δe (srcIR h ↑ᴵ e) gs₀ e₃))

          var₂ : VarIR (pair Φs) (pair Φt) d w‴ δ₂s δ₂t sR‴
          var₂ = VarIR-extP d w‴ lvs lv aR (varR h E′ eν′) new

          varF₂ : VarIR (pair Φt) (pair Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sR‴)
          varF₂ = VarIR-extP d w‴ lv lvs (agree-flip aR) (varRF h E′ eν′)
            newF

      preC₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) σ₂ C
      preC₂ = PreB-↑ (subst (λ U → PreB w′ (U •ˢ δr δe) (T₀ •ˢ σe) C)
        (sym eqT) (PreB-ext C (PreB-↑ preC e) T₀)) e″

      preA₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) σ₂ D
      preA₂ = PreB-↑ (subst (λ U → PreB w′ (U •ˢ δr δe) (T₀ •ˢ σe) D)
        (sym eqT) (PreB-ext D (PreB-↑ preA e) T₀)) e″

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ subst∼ (sR hyp₂) c′ ⟩
          ≡ Q ⟨ renameᵐᶜ (ρS e″) (crρ ρs [ T₀ ]ᶜ) ⟩
      castR₂ Q = CastL.castL (sR h) ρs T₀ (ρS e″) hR c′ Q

    -- the casts, by the lemma at the body cast
    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) nothing) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast (crρ ρs [ T₀ ]ᶜ)))) Qr)
    K e″ {k} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ refl (IH.castR₂ e″ Qr)
        (ih d k p₁ r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″) (IH.preA₂ e″) ql qr
          (t , q))

    coreP : ∀ {s} → s ≤ n′ → ℰ d s r₁ w′ δt₁ Ml Mr₁
    coreP {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        nothing (just (cast (crρ ρs [ T₀ ]ᶜ))) typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁ Ml (renameᵗᵐ ρs (Vr ⟨ ∀ᶜ cr₁ ⟩) ⦂∀ B₀ [ T₀ ])
    out =
      subst (λ X → ℰ d n′ r₁ w′ δt₁ Ml
                     (renameᵗᵐ ρs (Vr ⟨ ∀ᶜ cr₁ ⟩) ⦂∀ X [ T₀ ]))
        eBt (ℰ-stepR≤ d n′ r₁ w′ stepR coreP)

  goal : ℰ d n (∀⊑∀ r₁) w δ Vl (Vr ⟨ ∀ᶜ cr₁ ⟩)
  goal =
    ℰ-value d n (∀⊑∀ r₁) w vl (vr 《 all 》)
      (pair→𝒱 d n r₁ w
        (λ e le cd wf T₀ eqT B₀ eqB →
          ℰᵍ-map d _ _
            (λ l w″ e′ V V′ a →
              𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
            (Clause.out e le cd wf T₀ eqT B₀ eqB)))

------------------------------------------------------------------------
-- A right `∀ᶜ`, by the shapes
------------------------------------------------------------------------

allR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C D : Ty (suc Δ′)}
    (c′ : extᵐ ν′ ⊢ C ∼ D) → CastCaseR c′
  → ∀ {Δ} dr n {Φs Φt : Corr Δ Δ′} {A : Ty Δ}
      (p : Φs ⊢ A ⊑ `∀ C) (r : Φt ⊢ A ⊑ `∀ D)
  → CaseAtR (∀ᶜ c′) dr n p r
allR c′ ih dr n (∀⊑∀ p₁) (∀⊑∀ r₁) w h pC pA vl vr hyp =
  MainPR.goal c′ ih dr n p₁ r₁ w h pC pA vl vr hyp
allR c′ ih dr n (∀⊑∀ p₁) (∀⊑ a z r₁) w h pC pA vl vr hyp =
  ⊥-elim (crossPOR c′ p₁ z r₁)
allR c′ ih dr n (∀⊑∀ (X⊑Y ↔-here)) bot-elim w h pC pA vl vr (t , a) =
  ⊥-elim (noBotR vr t)
allR c′ ih dr n (∀⊑∀ (X⊑★ ())) bot-elim w h pC pA vl vr hyp
allR c′ ih dr n (∀⊑ a z p₁) (∀⊑∀ r₁) w h pC pA vl vr hyp =
  ⊥-elim (crossOPR c′ z p₁ r₁)
allR c′ ih dr n (∀⊑ a z p₁) (∀⊑ a′ z′ r₁) w h pC pA vl vr hyp =
  MainOR.goal (∀ᶜ c′) (λ ()) (λ ()) dr n a z p₁ a′ z′ r₁
    (λ k → allR c′ ih dr k p₁ r₁) w h pC pA vl vr hyp
    (λ s v → v 《 all 》)
allR c′ ih dr n (∀⊑ () z p₁) bot-elim w h pC pA vl vr hyp
allR c′ ih ≺ n bot-elim r w h pC pA vl vr (t , ())
allR c′ ih ≻ n bot-elim r w h pC pA vl vr (t , ())
