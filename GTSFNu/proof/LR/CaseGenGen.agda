module proof.LR.CaseGenGen where

-- File Charter:
--   * Case 1 of the cast lemma (notes/logrel-dgg.md, "Two-sided `gen`"):
--     a left `gen` against a right `gen`, into a target `∀⊑∀` (X paired
--     with the right's variable).  Example: both
--     `gen ((Y!) ↦ (？Y)) : ★→★ ∼ ∀Y.Y→Y` on `ƛ y`.
--   * At a clause of the target's pair value (descriptor
--     `sdesc Xs Ys c₀`, types T, T₀): both sides take `β-gen` (`anti₁₁`),
--     the left allocating α := T, the right α′ := T₀.  α's tag is its
--     entry, tagged by α′: `(just α′ , seals α Xs (rseal α′ ∷ Ys) c₀)`
--     (`tg`, in `worldLRT`).  `LamPair` reveals both; inside, the
--     induction hypothesis at the bodies, X paired with Y and read as α
--     against α′, its leaf the entry (`IH`, the source p weakened past X
--     on both sides).
--   * X's base cases (`NewVarP`): `id α` against `id α′` by one identity
--     step each; `？α` against `？α′` by `tag-untag` on both sides (`★`
--     reads α's tag: the right is tagged α′, and the entry relates the
--     payloads), or the left's blame at another ground; `α!` against
--     `α′!` (flipped) are values related at `★` through the tag.  The old
--     variables by `VarI-extPV` (pair on both sides, any modes).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc; _≟_)
open import Data.List using (List; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤⇒≤′)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Vec using () renaming (_∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj; _⦂∀_[_];
  ⇑ᵗᵐ; renameᵗᵐ; GenSafe)
import CastTerms as CT
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; subst-left-⇝; rename⇝)
open import proof.Coercion using (⌈⌉-rename; ⌈⌉-subst-left)
open import Reduction using (_—→_; _—→[_]_; β-id; bind; tag-untag; [];
  _∷_)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (embedᶜˢ)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.Consistency using (gen-safe; renameGenSafe;
  subst-left-gen-safe)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (_≈ᴵ_; _≈ˡ_; δl≡; δr≡; leaf≈;
  ≈ˡ-refl; ≈ˡ-sym; ≈ˡ-trans; ↑ᴵ-trans; ℰᵍ-≡; ℰ-resp; Typedᴿ-≡)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extPairI;
  good-syn; 𝒱-mono; 𝒱-down)
open import proof.LR.Expression using (ℰ-value; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-ren; RenI; rl≡;
  rr≡; rleaf)
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.ConvLemma using (PreB; PreB-↑; PreB-ext; _↑ˢ_;
  FreshI; fgood; fP; fO; forc; FreshP; FreshO; FreshP-↑; FreshO-↑; both;
  ∀-inj; storeFreshP; storeFreshO; shift-term; shift-ty; embed-var; ιT;
  ΔRᴬ; preᴬ; ρᴬ; stᴬ; anti₁₁)
open import proof.LR.ConvRight using (FreshR; FreshR-↑; storeFreshR)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.ConvMain using (pre∀; ℰ-pairI; allPair-from)
open import proof.LR.ConvLambda using (tagsLRT; okBindLRT; module LamPair)
open import proof.LR.CastSubst using (Agree; aself; ato; afrom; acto;
  acfrom; _≅ᶜ_; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; rq-gen; ren-after; ren-≅; sl-≅;
  ren-sl; ren-ren; irr; renAfter; agree-ren; agree-flip)
open import proof.LR.CastLemma using (VarI; CastRel; CastRel-map; toW;
  fromW; CastCase; CastHyp; sL; sR; σR; νL; νR; srcI; good; goodS; freshP;
  freshO; freshR; freshPS; freshOS; freshRS; starFree; starFreeR; var;
  varF; renSE; _⟪_⟫; ls; ren≡★)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases3 using (StarView; tagged; starView;
  untagBad)
open import proof.LR.Case6 using (to-∘∘; PreB-σ)
open import proof.LR.Case7 using (module OldVars; module ExtEnvs; β-gen′;
  PreB-⇑; pair→𝒱)
open import proof.LR.CaseLGen using (genSrc★; cwG; genValueL)

------------------------------------------------------------------------
-- The base cases at the new variable
------------------------------------------------------------------------

-- X paired on both sides, read as the store variables β (left) and βs
-- (right); β's tag is X's leaf, an entry E, tagged by βs
module NewVarP (d : Dir) (w : World) {Δ Δ′} {Ψs Ψt : Corr Δ Δ′}
    {X : TyVar Δ} {X′ : TyVar Δ′} (xs : Ψs ∋ X ↔ X′) (xt : Ψt ∋ X ↔ X′)
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} (gt : GoodI δt)
    {β : TyVar (ΔL w)} {Yˢ : TyVar (ΔR w)} {E : Entry (ΔL w) (ΔR w)}
    (eqT : tag w β ≡ (just Yˢ , E)) {βs : TyVar (storeR w)}
    (eα : toRenameᵗ (ιʷ w) βs ≡ Yˢ)
    (eqs : leaf δs X ≡ syn E) (eqt : leaf δt X ≡ syn E) where

  private
    fromS : ∀ {k V V′} → 𝒱 d k (X⊑Y xs) w δs V V′ → entry d k w E V V′
    fromS {k} {V} {V′} a =
      subst (λ l → leafRel d k w l V V′) eqs (from (𝒱-XY d k xs w) a)

    toT : ∀ {k V V′} → entry d k w E V V′ → 𝒱 d k (X⊑Y xt) w δt V V′
    toT {k} {V} {V′} a =
      to (𝒱-XY d k xt w) (subst (λ l → leafRel d k w l V V′) (sym eqt) a)

    -- the right's value tagged at βs, untagged in one step
    untagR : ∀ {k W Vr} {μ′ : Env∼ (storeR w)} (s′ : μ′ ⊢★∼ ＇ βs)
      → Value Vr → tagRel d k w (just Yˢ , E) W Vr
      → Σ[ Wr ∈ Term (storeR w) ] (Value Wr × entry d k w E W Wr
          × (Vr ⟨ ⌈ ？_ ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩
              —→ Wr))
    untagR s′ (_《_》 {V = Wr} vW
        (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
        with toRenameᵗ-injective (ιʷ w) (trans eY (sym eα))
    untagR s′ (_《_》 {V = Wr} vW
        (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
        | refl = Wr , vW , r , tag-untag ⦃ G∼★ = g ⦄ ⦃ ★∼G = s′ ⦄ vW

  -- `id β` against `id βs`: one identity step each
  newSelf : ∀ k {μ : Env∼ (ΔL w)} {μ′ : Env∼ (storeR w)}
    → CastRel d k (X⊑Y xs) (X⊑Y xt) w δs δt
        (λ V → V ⟨ ⌈ id {μ = μ} (＇ β) ⌉ ⟩)
        (λ V → V ⟨ ⌈ id {μ = μ′} (＇ βs) ⌉ ⟩)
  newSelf k vl vr a =
    ℰ-steps? d k (X⊑Y xt) w gt (step (β-id vl)) (step (β-id vr)) vl vr
      (toT (fromS a))

  -- `id β` alone
  newSelfL : ∀ k {μ : Env∼ (ΔL w)}
    → CastRel d k (X⊑Y xs) (X⊑Y xt) w δs δt
        (λ V → V ⟨ ⌈ id {μ = μ} (＇ β) ⌉ ⟩) (λ V → V)
  newSelfL k vl vr a =
    ℰ-steps? d k (X⊑Y xt) w gt (step (β-id vl)) stay vl vr (toT (fromS a))

  -- `β!` against `βs!`: values, related at `★` through β's tag
  newTo : ∀ k {μ : Env∼ (ΔL w)} (s : μ ⊢ ＇ β ∼★)
      {μ′ : Env∼ (storeR w)} (s′ : μ′ ⊢ ＇ βs ∼★)
    → CastRel d k (X⊑Y xs) (★⊑★ {Φ = Ψt}) w δs δt
        (λ V → V ⟨ ⌈ _! ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩)
        (λ V → V ⟨ ⌈ _! ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩)
  newTo k s s′ {Vl} {Vr} vl vr a =
    ℰ-value d k ★⊑★ w (vl 《 inj ⦃ ＇ β ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
      (vr 《 inj ⦃ ＇ βs ⦄ ⦃ s′ ⦄ ⦃ nonstar-X ⦄ 》)
      (star′ d k
        (subst (λ t → tagRel d k w t Vl
                   (Vr ⟨ ⌈ _! ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩))
          (sym eqT) (eα , fromS a)))
    where
    Vr₁ = Vr ⟨ ⌈ _! ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩

    star′ : ∀ d k → tagRel d k w (tag w β) Vl Vr₁
      → 𝒱 d k (★⊑★ {Φ = Ψt}) w δt
          (Vl ⟨ ⌈ _! ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩) Vr₁
    star′ ≺ k r = r
    star′ ≻ zero r = tt
    star′ ≻ (suc j) r = r

  -- `？β` against `？βs`: both untag, or the left blames
  untag : ∀ j {μ : Env∼ (ΔL w)} (s : μ ⊢★∼ ＇ β) {μ′ : Env∼ (storeR w)}
      (s′ : μ′ ⊢★∼ ＇ βs) {Vl Vr}
    → Value Vr → StarView d (suc j) w Vl Vr
    → ℰ d (suc j) (X⊑Y xt) w δt
        (Vl ⟨ ⌈ ？_ ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩)
        (Vr ⟨ ⌈ ？_ ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩)
  untag j s s′ vr (tagged {Hᵍ = ＇ γ} {H∼★ = g} {Hns = nonstar-X} wv a)
      with γ ≟ β
  untag j s s′ vr (tagged {Hᵍ = ＇ γ} {H∼★ = g} {Hns = nonstar-X} wv a)
      | no ne =
    ℰ-blameStep d (suc j) (X⊑Y xt) w (untagBad wv (λ { refl → ne refl }))
  untag j s s′ vr (tagged {Hᵍ = ＇ .β} {H∼★ = g} {Hns = nonstar-X} wv a)
      | yes refl
      with untagR s′ vr (subst (λ t → tagRel d (suc j) w t _ _) eqT a)
  untag j s s′ vr (tagged {Hᵍ = ＇ .β} {H∼★ = g} {Hns = nonstar-X} wv a)
      | yes refl | Wr , vW , r , ut =
    ℰ-steps? d (suc j) (X⊑Y xt) w gt
      (step (tag-untag ⦃ Gᵍ = ＇ β ⦄ ⦃ G∼★ = g ⦄ ⦃ ★∼G = s ⦄
        ⦃ Gns = nonstar-X ⦄ wv))
      (step ut) wv vW (toT r)
  untag j s s′ vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y xt) w (untagBad wv (λ ()))
  untag j s s′ vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y xt) w (untagBad wv (λ ()))
  untag j s s′ vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc j) (X⊑Y xt) w (untagBad wv (λ ()))

  newFrom : ∀ k {μ : Env∼ (ΔL w)} (s : μ ⊢★∼ ＇ β) {μ′ : Env∼ (storeR w)}
      (s′ : μ′ ⊢★∼ ＇ βs)
    → CastRel d k (★⊑★ {Φ = Ψs}) (X⊑Y xt) w δs δt
        (λ V → V ⟨ ⌈ ？_ ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩)
        (λ V → V ⟨ ⌈ ？_ ⦃ ＇ βs ⦄ ⦃ s′ ⦄ (id (＇ βs)) ⦃ nonstar-X ⦄ ⌉ ⟩)
  newFrom zero s s′ vl vr a = ℰ-zero d (X⊑Y xt) w
  newFrom (suc j) s s′ vl vr a =
    untag j s s′ vr (starView d (suc j) w vl (star★ d a))
    where
    star★ : ∀ d′ {V V′} → 𝒱 d′ (suc j) (★⊑★ {Φ = Ψs}) w δs V V′
      → star d′ (suc j) w V V′
    star★ ≺ r = r
    star★ ≻ r = r

------------------------------------------------------------------------
-- VarI under one more variable paired on both sides, of any modes
------------------------------------------------------------------------

private
  -- `★⊑★` does not read the interpretation
  ★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
      {Φ₂ : Corr Δ₂ Δ₂′} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
    → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ → 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
  ★-at ≺ k w r = r
  ★-at ≻ zero w r = r
  ★-at ≻ (suc k) w r = r

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {v v′ : Var∼} {νL₁ νL₂ : Env∼ (ΔL w)}
    {νR₁ νR₂ : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (v ∷ᵛ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ (v′ ∷ᵛ ν′) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = OldVars d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = OldVars d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    open ExtEnvs aL aR

  VarI-extPV : VarI Φs Φt d w δ₁s δ₁t sL₁ sR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t
         (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩)
         (λ V → V ⟨ ⌈ SubstEnv∼.self sR₂ zero ⌉ ⟩))
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩) (λ V → V))
    → (∀ k {u u′} (eq : v ≡ u) (t : VarTo★ u) (eq′ : v′ ≡ u′)
         (t′ : VarTo★ u′)
         → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (★⊑★ {Φ = pair Φt})
             w δ₂s δ₂t (λ V → V ⟨ ⌈ toW sL₂ zero eq t ⌉ ⟩)
             (λ V → V ⟨ ⌈ toW sR₂ zero eq′ t′ ⌉ ⟩))
    → (∀ k {u u′} (eq : v ≡ u) (t : ★ToVar u) (eq′ : v′ ≡ u′)
         (t′ : ★ToVar u′)
         → CastRel d k (★⊑★ {Φ = pair Φs}) (X⊑Y (↔-here {Φ = Φt}))
             w δ₂s δ₂t (λ V → V ⟨ ⌈ fromW sL₂ zero eq t ⌉ ⟩)
             (λ V → V ⟨ ⌈ fromW sR₂ zero eq′ t′ ⌉ ⟩))
    → VarI (pair Φs) (pair Φt) d w δ₂s δ₂t sL₂ sR₂
  VarI.selfP (VarI-extPV vi new newL nT nF) ↔-here ↔-here k = new k
  VarI.selfP (VarI-extPV vi new newL nT nF) (↔-pair {X = Z} {Y = Y′} x)
      (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (selfR Y′) (VarI.selfP vi x x′ k)
  VarI.selfPL (VarI-extPV vi new newL nT nF) ↔-here ↔-here k = newL k
  VarI.selfPL (VarI-extPV vi new newL nT nF) (↔-pair {X = Z} x)
      (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (λ V → refl) (VarI.selfPL vi x x′ k)
  VarI.selfO (VarI-extPV vi new newL nT nF) (only-pair {X = Z} o)
      (only-pair o′) k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upO o′ (only-pair o′))
      (selfL Z) (λ V → refl) (VarI.selfO vi o o′ k)
  VarI.toP (VarI-extPV vi new newL nT nF) ↔-here eq t eq′ t′ k =
    nT k eq t eq′ t′
  VarI.toP (VarI-extPV vi new newL nT nF) (↔-pair {X = Z} {Y = Y′} x) eq t
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (toR Y′ eq′ eq′ t′) (VarI.toP vi x eq t eq′ t′ k)
  VarI.toO (VarI-extPV vi new newL nT nF) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-pair o)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (λ V → refl) (VarI.toO vi o eq t k)
  VarI.fromP (VarI-extPV vi new newL nT nF) ↔-here eq t eq′ t′ k =
    nF k eq t eq′ t′
  VarI.fromP (VarI-extPV vi new newL nT nF) (↔-pair {X = Z} {Y = Y′} x) eq
      t eq′ t′ k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upP x (↔-pair x))
      (fromL Z eq eq t) (fromR Y′ eq′ eq′ t′)
      (VarI.fromP vi x eq t eq′ t′ k)
  VarI.fromO (VarI-extPV vi new newL nT nF) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upO o (only-pair o))
      (fromL Z eq eq t) (λ V → refl) (VarI.fromO vi o eq t k)
  VarI.genTo (VarI-extPV vi new newL nT nF) ↔-here () eq′ t′ k
  VarI.genTo (VarI-extPV vi new newL nT nF) (↔-pair {X = Z} {Y = Y′} x)
      (only-pair o) eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upO o (only-pair o))
      (selfL Z) (toR Y′ eq′ eq′ t′) (VarI.genTo vi x o eq′ t′ k)
  VarI.genFrom (VarI-extPV vi new newL nT nF) (only-pair {X = Z} o)
      (↔-pair {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upP x (↔-pair x))
      (selfL Z) (fromR Y′ eq′ eq′ t′) (VarI.genFrom vi o x eq′ t′ k)

------------------------------------------------------------------------
-- Case 1: `gen` against `gen`, into `∀⊑∀`
------------------------------------------------------------------------

module MainGG {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D)
    (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p : Φs ⊢ A ⊑ C′) (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n p w (srcI h) Vl Vr)
    (neL : substᵗ (δl δ) A ≢ ★) (neR : substᵗ (σR h) C′ ≢ ★)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  -- the left's `gen` at w
  cg : genᵐ (νL h) ⊢ ⇑ᵗ (substᵗ (δl δ) A) ∼ substᵗ (extsᵗ (δl δ)) B
  cg = subst-left-∼ (substᵗ-shift (δl δ) A) (subst∼ (gen-SubstEnv∼ (sL h)) c)

  safeL : GenSafe ⌈ cg ⌉
  safeL = gen-safe cg neL (substNonVar (extsᵗ (δl δ)) Bnv)
    (subst-∈ᵗ zB var-∈)

  cwL : νL h ⊢ substᵗ (δl δ) A ∼ `∀ (substᵗ (extsᵗ (δl δ)) B)
  cwL = cwG (sL h) c neL

  -- the right's `gen` at w
  cb₀ : genᵐ (νR h) ⊢ ⇑ᵗ (substᵗ σ₀ C′) ∼ substᵗ (extsᵗ σ₀) D
  cb₀ = subst-left-∼ (substᵗ-shift σ₀ C′) (subst∼ (gen-SubstEnv∼ (sR h)) c′)

  Dnv₀ : NonVar (substᵗ (extsᵗ σ₀) D)
  Dnv₀ = substNonVar (extsᵗ σ₀) Dnv

  zD₀ : zero ∈ᵗ substᵗ (extsᵗ σ₀) D
  zD₀ = subst-∈ᵗ zD var-∈

  crW : νR h ⊢ substᵗ σ₀ C′ ∼ `∀ (substᵗ (extsᵗ σ₀) D)
  crW = (gen_ ⦃ Dnv₀ ⦄ ⦃ zD₀ ⦄ cb₀) neR

  safeR : GenSafe ⌈ cb₀ ⌉
  safeR = gen-safe cb₀ neR Dnv₀ zD₀

  -- the casts' bodies at a clause of the target's pair value, at stage
  -- suc s (descriptor `sdesc Xs Ys c₀`, types T and T₀)
  module Clause {w′} (e : w′ ⊒ w) (s : ℕ) (le : suc s ≤ n)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′)) (wf : WFDesc c₀) (T₀ : Ty (storeR w′))
      (eqT : repR Ys c₀ ≡ ιT w′ T₀) (B₀ : Ty (suc (storeR w′)))
      (eqB : substᵗ (extsᵗ (δr (δ ↑ᴵ e))) D
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀)
    where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρv = toRenameᵗ ρ

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    ρsv = toRenameᵗ ρs

    T : Ty (ΔL w′)
    T = repL Xs c₀

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    σe : Δ′ ⇒ˢ storeR w′
    σe = σ₀ ↑ˢ e

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    -- the left's `β-gen` at T
    prsL : ∀ X → renameEnv∼ ρ (νL h) ‼ ρv X ≡ νL h ‼ X
    prsL = renameEnv∼-preserves ρ (νL h)

    eg : ∀ X → genᵐ (renameEnv∼ ρ (νL h)) ‼ extᵗ ρv X ≡ genᵐ (νL h) ‼ X
    eg = genᵐ-rename ρv prsL

    Bt : Ty (suc (ΔL w′))
    Bt = renameᵗ (extᵗ ρv) (substᵗ (extsᵗ (δl δ)) B)

    eBg : substᵗ (extsᵗ (δl δe)) B ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst ρv (δl δ) (`∀ B)))

    eSh : renameᵗ (extᵗ ρv) (⇑ᵗ (substᵗ (δl δ) A))
      ≡ ⇑ᵗ (renameᵗ ρv (substᵗ (δl δ) A))
    eSh = renameᵗ-shift ρv (substᵗ (δl δ) A)

    cgρ : genᵐ (renameEnv∼ ρ (νL h))
      ⊢ ⇑ᵗ (renameᵗ ρv (substᵗ (δl δ) A)) ∼ Bt
    cgρ = subst-left-∼ eSh (rename∼ (extᵗ ρv) eg cg)

    -- the renamed `gen`'s body is `⌈ cgρ ⌉`
    cgρ≡ : subst-left-⇝ eSh (rename⇝ (extᵗ ρv) eg ⌈ cg ⌉) ≡ ⌈ cgρ ⌉
    cgρ≡ = trans (cong (subst-left-⇝ eSh) (⌈⌉-rename _ _ eg cg))
      (sym (⌈⌉-subst-left eSh (rename∼ (extᵗ ρv) eg cg)))

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ cwL ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→[ bind T ] ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩
    stepL =
      subst₂ (λ X c₁ → renameᵗᵐ ρ (Vl ⟨ ⌈ cwL ⌉ ⟩) ⦂∀ X [ T ] —→[ bind T ]
                         ⇑ᵗᵐ Vl′ ⟨ c₁ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩)
        (sym eBg) cgρ≡
        (β-gen′ (renameᵗᵐ-preserves-Value ρ vl)
          (subst-left-gen-safe eSh (renameGenSafe (extᵗ ρv) eg safeL)))

    -- the right's `β-gen` at T₀
    prsR : ∀ Y → renameEnv∼ ρs (νR h) ‼ ρsv Y ≡ νR h ‼ Y
    prsR = renameEnv∼-preserves ρs (νR h)

    egR : ∀ Y → genᵐ (renameEnv∼ ρs (νR h)) ‼ extᵗ ρsv Y ≡ genᵐ (νR h) ‼ Y
    egR = genᵐ-rename ρsv prsR

    BtR : Ty (suc (storeR w′))
    BtR = renameᵗ (extᵗ ρsv) (substᵗ (extsᵗ σ₀) D)

    eBgR : substᵗ (extsᵗ σe) D ≡ BtR
    eBgR = sym (∀-inj (renameᵗ-subst ρsv σ₀ (`∀ D)))

    eBt : BtR ≡ B₀
    eBt = trans (sym eBgR) (pre∀ D (PreB-↑ preA e) eqB)

    eShR : renameᵗ (extᵗ ρsv) (⇑ᵗ (substᵗ σ₀ C′))
      ≡ ⇑ᵗ (renameᵗ ρsv (substᵗ σ₀ C′))
    eShR = renameᵗ-shift ρsv (substᵗ σ₀ C′)

    cbe : genᵐ (renameEnv∼ ρs (νR h))
      ⊢ ⇑ᵗ (renameᵗ ρsv (substᵗ σ₀ C′)) ∼ BtR
    cbe = subst-left-∼ eShR (rename∼ (extᵗ ρsv) egR cb₀)

    -- the renamed `gen`'s body is `⌈ cbe ⌉`
    cbe≡ : subst-left-⇝ eShR (rename⇝ (extᵗ ρsv) egR ⌈ cb₀ ⌉) ≡ ⌈ cbe ⌉
    cbe≡ = trans (cong (subst-left-⇝ eShR) (⌈⌉-rename _ _ egR cb₀))
      (sym (⌈⌉-subst-left eShR (rename∼ (extᵗ ρsv) egR cb₀)))

    stepR : renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ BtR [ T₀ ]
      —→[ bind T₀ ] ⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ BtR 〗♯ ⟩
    stepR =
      subst (λ c₁ → renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ BtR [ T₀ ] —→[ bind T₀ ]
                      ⇑ᵗᵐ Vr′ ⟨ c₁ ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ BtR 〗♯ ⟩)
        cbe≡
        (β-gen′ (renameᵗᵐ-preserves-Value ρs vr)
          (subst-left-gen-safe eShR (renameGenSafe (extᵗ ρsv) egR safeR)))

    -- α's tag: its entry, tagged by α′
    ρ₁ : ΔL w′ ↪ᵗ suc (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    α′ˢ : TyVar (ΔRᴬ w′ T₀)
    α′ˢ = toRenameᵗ (ιᴾ (preᴬ w′ T₀)) zero

    E₁ : Entry (suc (ΔL w′)) (ΔRᴬ w′ T₀)
    E₁ = seals zero (map (renameVar ρ₁) Xs)
      (rseal α′ˢ ∷ map (renameWrap (ρᴬ w′ T₀)) Ys)
      (renameDesc ρ₁ (ρᴬ w′ T₀) c₀)

    tg : Tag (suc (ΔL w′)) (ΔRᴬ w′ T₀)
    tg = just α′ˢ , E₁

    -- the target's leaves are closed under conversions
    fδ : FreshI Φt d s both w′ δe σe
    fgood fδ = GoodI-↑ {δ = δ} (good h) e
    fP fδ {Z} x = FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)
    fO fδ {Z} o = FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)
    forc fδ = oracle-all d s

    module L = LamPair d s r₁ w′ fδ (PreB-↑ preA e) Xs Ys c₀ wf eqT tg

    w₁ = L.w₁
    e₁ = L.e₁

    -- the body's interpretation, X read as α against α′, and its source
    δ′ δS′ : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δ′ = interp (extsᵗ (δl δe)) (δr L.δβ) (leaf L.δβ)
    δS′ = extPairI (＇ zero) (ιT w₁ (＇ zero)) L.Ls ((srcI h ↑ᴵ e) ↑ᴵ e₁)

    δ′≈ : δ′ ≈ᴵ L.δβ
    δl≡ δ′≈ zero = refl
    δl≡ δ′≈ (suc X) = sym (shift-ty T (δl δe X))
    δr≡ δ′≈ Y = refl
    leaf≈ δ′≈ X = ≈ˡ-refl

    gt′ : GoodI δ′
    gt′ = GoodI-extPairI {T = ＇ zero} {T′ = ιT w₁ (＇ zero)}
      {δ = δe ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = δe} (GoodI-↑ {δ = δ} (good h) e) e₁)

    gs′ : GoodI δS′
    gs′ = GoodI-extPairI {T = ＇ zero} {T′ = ιT w₁ (＇ zero)}
      {δ = (srcI h ↑ᴵ e) ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = srcI h ↑ᴵ e} (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)

    sL₂ : SubstEnv∼ (genᵐ ν) (genᵐ (renameEnv∼ ρ (νL h))) (δl δ′)
    sL₂ = gen-SubstEnv∼ (renSE ρ (sL h))

    νe : Env∼ (storeR w′)
    νe = renameEnv∼ ρs (νR h)

    σ₂ : suc Δ′ ⇒ˢ storeR w₁
    σ₂ = extsᵗ σe

    sR₂ : SubstEnv∼ (genᵐ ν′) (genᵐ νe) σ₂
    sR₂ = gen-SubstEnv∼ (renSE ρs (sR h))

    -- an old variable's types, after the allocations
    shL : ∀ Z → renameᵗ (toRenameᵗ (ρL e₁)) (δl δe Z) ≡ δl δ′ (suc Z)
    shL Z = shift-ty T (δl δe Z)

    shR : ∀ Y → (σe ↑ˢ e₁) Y ≡ σ₂ (suc Y)
    shR Y = shift-ty T₀ (σe Y)

    module Var {w‴} (e‴ : w‴ ⊒ w₁) {νL′ : Env∼ (ΔL w‴)}
        (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
          ≡ genᵐ (renameEnv∼ ρ (νL h)) ‼ X)
        {νR′ : Env∼ (storeR w‴)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ genᵐ νe ‼ Y) where

      e₃ : w‴ ⊒ w′
      e₃ = ⊒-trans e‴ e₁

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e₃ e

      δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
      δ₂t = δ′ ↑ᴵ e‴
      δ₂s = (δ′ ⟪ leaf δS′ ⟫) ↑ᴵ e‴

      lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
      lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e₁) Z)
        (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
      lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcI h ↑ᴵ e) e‴ e₁) Z)
        (leaf≈ (↑ᴵ-trans (srcI h) e₃ e) Z))

      -- the left's old variables: the `gen` body's environment has the
      -- cast's, shifted past α
      π₁ : ΔL w ⇒ʳ suc (ΔL w′)
      π₁ X = suc (ρv X)

      sh : ∀ {A′ B′} (c₁ : νL h ⊢ A′ ∼ B′)
        → rename∼ {μ = renameEnv∼ ρ (νL h)}
            {genᵐ (renameEnv∼ ρ (νL h))} suc (λ Y → refl)
            (rename∼ {μ = νL h} {renameEnv∼ ρ (νL h)} ρv prsL c₁)
          ≅ᶜ rename∼ {μ = νL h} {genᵐ (renameEnv∼ ρ (νL h))} π₁ prsL c₁
      sh c₁ = ren-ren prsL (λ Y → refl) prsL (λ X → refl) c₁

      a₀ : Agree suc
        (renAfter {ν′ = genᵐ (renameEnv∼ ρ (νL h))} π₁ prsL (sL h)) sL₂
      aself a₀ X = sh (SubstEnv∼.self (sL h) X)
      ato a₀ X q q′ = sh (SubstEnv∼.to-★ (sL h) X q)
        ⟫ ren-≅ prsL prsL (irr (SubstEnv∼.to-★ (sL h) X) q q′)
      afrom a₀ X q q′ = sh (SubstEnv∼.from-★ (sL h) X q)
        ⟫ ren-≅ prsL prsL (irr (SubstEnv∼.from-★ (sL h) X) q q′)
      acto a₀ X q q′ = sh (SubstEnv∼.cross-to-★ (sL h) X q)
        ⟫ ren-≅ prsL prsL (irr (SubstEnv∼.cross-to-★ (sL h) X) q q′)
      acfrom a₀ X q q′ = sh (SubstEnv∼.cross-from-★ (sL h) X q)
        ⟫ ren-≅ prsL prsL (irr (SubstEnv∼.cross-from-★ (sL h) X) q q′)

      pwL : ∀ X → toRenameᵗ (ρL e‴) (π₁ X) ≡ toRenameᵗ (ρL E′) X
      pwL X = trans (cong (toRenameᵗ (ρL e‴)) (sym (embed-var T (ρv X))))
        (to-∘∘ (ρL e‴) (ρL e₁) ρ X)

      eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
      eνL′ X = trans (cong (νL′ ‼_) (sym (pwL X)))
        (trans (eνL (π₁ X)) (prsL X))

      sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

      aL : Agree suc
        (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
      aL = agree-ren {ν₂ = νL′} {νL′} π₁ (toRenameᵗ (ρL e‴))
        (toRenameᵗ (ρL E′)) prsL eνL eνL′ refl pwL a₀

      -- the right's old variables: the same, past α′
      π₂ : storeR w ⇒ʳ suc (storeR w′)
      π₂ Y = suc (ρsv Y)

      shr : ∀ {A′ B′} (c₁ : νR h ⊢ A′ ∼ B′)
        → rename∼ {μ = νe} {genᵐ νe} suc (λ Y → refl)
            (rename∼ {μ = νR h} {νe} ρsv prsR c₁)
          ≅ᶜ rename∼ {μ = νR h} {genᵐ νe} π₂ prsR c₁
      shr c₁ = ren-ren prsR (λ Y → refl) prsR (λ X → refl) c₁

      b₀ : Agree suc (renAfter {ν′ = genᵐ νe} π₂ prsR (sR h)) sR₂
      aself b₀ X = shr (SubstEnv∼.self (sR h) X)
      ato b₀ X q q′ = shr (SubstEnv∼.to-★ (sR h) X q)
        ⟫ ren-≅ prsR prsR (irr (SubstEnv∼.to-★ (sR h) X) q q′)
      afrom b₀ X q q′ = shr (SubstEnv∼.from-★ (sR h) X q)
        ⟫ ren-≅ prsR prsR (irr (SubstEnv∼.from-★ (sR h) X) q q′)
      acto b₀ X q q′ = shr (SubstEnv∼.cross-to-★ (sR h) X q)
        ⟫ ren-≅ prsR prsR (irr (SubstEnv∼.cross-to-★ (sR h) X) q q′)
      acfrom b₀ X q q′ = shr (SubstEnv∼.cross-from-★ (sR h) X q)
        ⟫ ren-≅ prsR prsR (irr (SubstEnv∼.cross-from-★ (sR h) X) q q′)

      pwR : ∀ Y → toRenameᵗ (ρS e‴) (π₂ Y) ≡ toRenameᵗ (ρS E′) Y
      pwR Y = trans (cong (toRenameᵗ (ρS e‴)) (sym (embed-var T₀ (ρsv Y))))
        (to-∘∘ (ρS e‴) (ρS e₁) ρs Y)

      eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν′ Y = trans (cong (νR′ ‼_) (sym (pwR Y)))
        (trans (eν (π₂ Y)) (prsR Y))

      sR‴ = renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂

      aR : Agree suc
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h)) sR‴
      aR = agree-ren {ν₂ = νR′} {νR′} π₂ (toRenameᵗ (ρS e‴))
        (toRenameᵗ (ρS E′)) prsR eν eν′ refl pwR b₀

      -- X: the store variables α, α′; α's tag is X's leaf
      gt₂ : GoodI δ₂t
      gt₂ = GoodI-↑ {δ = δ′} gt′ e‴

      gs₂ : GoodI δ₂s
      gs₂ = GoodI-↑ {δ = δS′} gs′ e‴

      eα : toRenameᵗ (ιʷ w‴) (toRenameᵗ (ρS e‴) zero)
        ≡ renameVar (ρR e‴) α′ˢ
      eα = sym (coh e‴ zero)

      module N = NewVarP d w‴ (↔-here {Φ = Φs}) (↔-here {Φ = Φt})
        {δs = δ₂s} {δt = δ₂t} gt₂ (tags≡ e‴ zero) eα refl refl
      module NF = NewVarP d w‴ (↔-here {Φ = Φt}) (↔-here {Φ = Φs})
        {δs = δ₂t} {δt = δ₂s} gs₂ (tags≡ e‴ zero) eα refl refl

      noTo : ∀ k {u u′} (eq : ★∼X ≡ u) (t : VarTo★ u) (eq′ : ★∼X ≡ u′)
          (t′ : VarTo★ u′)
        → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (★⊑★ {Φ = pair Φt})
            w‴ δ₂s δ₂t (λ V → V ⟨ ⌈ toW sL‴ zero eq t ⌉ ⟩)
            (λ V → V ⟨ ⌈ toW sR‴ zero eq′ t′ ⌉ ⟩)
      noTo k refl () eq′ t′

      noFrom : ∀ k {u u′} (eq : X∼★ ≡ u) (t : ★ToVar u) (eq′ : X∼★ ≡ u′)
          (t′ : ★ToVar u′)
        → CastRel d k (★⊑★ {Φ = pair Φt}) (X⊑Y (↔-here {Φ = Φs}))
            w‴ δ₂t δ₂s (λ V → V ⟨ ⌈ fromW (flip-SubstEnv∼ sL‴) zero eq t ⌉ ⟩)
            (λ V → V ⟨ ⌈ fromW (flip-SubstEnv∼ sR‴) zero eq′ t′ ⌉ ⟩)
      noFrom k refl () eq′ t′

      var₂ : VarI (pair Φs) (pair Φt) d w‴ δ₂s δ₂t sL‴ sR‴
      var₂ = VarI-extPV d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)
        (λ k → N.newSelf k) (λ k → N.newSelfL k) noTo
        (λ { k refl from★-dynamic refl from★-dynamic → N.newFrom k _ _ })

      varF₂ : VarI (pair Φt) (pair Φs) d w‴ δ₂t δ₂s
        (flip-SubstEnv∼ sL‴) (flip-SubstEnv∼ sR‴)
      varF₂ = VarI-extPV d w‴ lv lvs (agree-flip aL) (agree-flip aR)
        (CastHyp.varF h E′ eνL′ eν′) (λ k → NF.newSelf k)
        (λ k → NF.newSelfL k)
        (λ { k refl to★-dynamic refl to★-dynamic → NF.newTo k _ _ })
        noFrom

    hyp₂ : CastHyp (pair Φs) (pair Φt) d w₁ δ′ (genᵐ ν) (genᵐ ν′)
    hyp₂ = record
      { sL = sL₂
      ; σR = σ₂
      ; sR = sR₂
      ; ls = leaf δS′
      ; good = gt′
      ; goodS = gs′
      ; freshP = λ
          { ↔-here → storeFreshP {d = d} {N = s} {w = w₁} {L = L.Ls}
              good-syn {γ = zero} {γ′ = zero} {rk = both}
          ; (↔-pair {X = Z} {Y = Y′} x) →
              subst₂ (λ U U′ → FreshP d both w₁ (leaf δ′ (suc Z)) U U′)
                (shL Z) (shR Y′)
                (FreshP-↑ {d = d} e₁ {L = leaf δe Z} {rk = both}
                  (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both}
                    (freshP h x)))
          }
      ; freshO = λ
          { (only-pair {X = Z} o) →
              subst (FreshO d w₁ (leaf δ′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o))) }
      ; freshR = λ
          { ↔-here → storeFreshR {d = d} {N = s} {w = w₁} {L = L.Ls}
              good-syn {γ′ = zero}
          ; (↔-pair {X = Z} {Y = Y′} x) →
              subst (FreshR d w₁ (leaf δ′ (suc Z))) (shR Y′)
                (FreshR-↑ {d = d} e₁ {L = leaf δe Z}
                  (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x))) }
      ; freshPS = λ
          { ↔-here → storeFreshP {d = d} {N = s} {w = w₁} {L = L.Ls}
              good-syn {γ = zero} {γ′ = zero} {rk = both}
          ; (↔-pair {X = Z} {Y = Y′} x) →
              subst₂ (λ U U′ → FreshP d both w₁ (leaf δS′ (suc Z)) U U′)
                (shL Z) (shR Y′)
                (FreshP-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                  (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                    (freshPS h x)))
          }
      ; freshOS = λ
          { (only-pair {X = Z} o) →
              subst (FreshO d w₁ (leaf δS′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o))) }
      ; freshRS = λ
          { ↔-here → storeFreshR {d = d} {N = s} {w = w₁} {L = L.Ls}
              good-syn {γ′ = zero}
          ; (↔-pair {X = Z} {Y = Y′} x) →
              subst (FreshR d w₁ (leaf δS′ (suc Z))) (shR Y′)
                (FreshR-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z}
                  (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x))) }
      ; starFree = λ
          { zero ne′ ()
          ; (suc Z) ne′ eq → starFree h Z ne′ (ren≡★ ρv (ren≡★ suc eq)) }
      ; starFreeR = λ
          { zero ne′ ()
          ; (suc Y) ne′ eq → starFreeR h Y ne′ (ren≡★ ρsv (ren≡★ suc eq)) }
      ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
      ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
      }

    eqσ : ∀ Y → (＇ zero •ˢ (σe ↑ˢ e₁)) Y ≡ σ₂ Y
    eqσ zero = refl
    eqσ (suc Y) = shR Y

    preC₂ : PreB w₁ (δr δ′) σ₂ (⇑ᵗ C′)
    preC₂ = PreB-σ eqσ (PreB-⇑ {T = ιT w₁ (＇ zero)} {T′ = ＇ zero}
      (PreB-↑ (PreB-↑ preC e) e₁))

    preA₂ : PreB w₁ (δr δ′) σ₂ D
    preA₂ = PreB-σ eqσ (PreB-ext D (PreB-↑ (PreB-↑ preA e) e₁) (＇ zero))

    -- the body casts, read through the hypotheses
    castL₂ : ∀ (Q : Term (ΔL w₁))
      → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩ ≡ Q ⟨ ⌈ cgρ ⌉ ⟩
    castL₂ Q =
      ≅ᶜ-⟨⟩ Q
        (≅-sym (rns (extᵗ ρv) eg (rq-gen (ren-after ρv prsL (sL h))) c)
        ⟫ ≅-sym (sl-≅ eSh _
          ⟫ ren-sl (extᵗ ρv) eg (substᵗ-shift (δl δ) A)
              (subst∼ (gen-SubstEnv∼ (sL h)) c)))

    castR₂ : ∀ (Q : Term (storeR w₁))
      → Q ⟨ ⌈ subst∼ (sR hyp₂) c′ ⌉ ⟩ ≡ Q ⟨ ⌈ cbe ⌉ ⟩
    castR₂ Q =
      ≅ᶜ-⟨⟩ Q
        (≅-sym (rns (extᵗ ρsv) egR (rq-gen (ren-after ρsv prsR (sR h))) c′)
        ⟫ ≅-sym (sl-≅ eShR _
          ⟫ ren-sl (extᵗ ρsv) egR (substᵗ-shift σ₀ C′)
              (subst∼ (gen-SubstEnv∼ (sR h)) c′)))

    -- the source, weakened past X on both sides
    renI : RenI (wk-pairᴿ {Ψ = Φs}) ((srcI h ↑ᴵ e) ↑ᴵ e₁) (srcI hyp₂)
    rl≡ renI X = shL X
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    p₁ : pair Φs ⊢ ⇑ᵗ A ⊑ ⇑ᵗ C′
    p₁ = renᵖ wk-pairᴿ p

    srcH : ∀ {k} → k ≤ n → 𝒱 d k p₁ w₁ (srcI hyp₂) (⇑ᵗᵐ Vl′) (⇑ᵗᵐ Vr′)
    srcH {k} k≤ =
      to (𝒱-ren d k (wk-pairᴿ {Ψ = Φs}) p w₁ renI)
        (subst₂ (𝒱 d k p w₁ ((srcI h ↑ᴵ e) ↑ᴵ e₁)) (shift-term T Vl′)
          (shift-term T₀ Vr′)
          (𝒱-down d k≤ p w₁
            (GoodI-↑ {δ = srcI h ↑ᴵ e}
              (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)
            (𝒱-mono d n p e₁ (GoodI-↑ {δ = srcI h} (goodS h) e)
              (𝒱-mono d n p e (goodS h) (proj₂ hyp)))))

    typed₁ : Typedᴿ w₁ (substᵗ (δr (srcI hyp₂)) (⇑ᵗ C′)) (⇑ᵗᵐ Vr′)
    typed₁ =
      Typedᴿ-≡ (sym (substᵗ-rename (δr δ′) suc C′))
        (subst (Typedᴿ w₁ _) (shift-term T₀ Vr′)
          (Typedᴿ-≡ eqTy (Typedᴿ-mono e₁ (Typedᴿ-mono e (proj₁ hyp)))))
      where
      eqTy : renameᵗ (toRenameᵗ (ρR e₁))
               (renameᵗ (toRenameᵗ (ρR e)) (substᵗ (δr (srcI h)) C′))
        ≡ substᵗ (δr (δe ↑ᴵ e₁)) C′
      eqTy = trans (cong (renameᵗ (toRenameᵗ (ρR e₁)))
                     (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′))
        (renameᵗ-subst (toRenameᵗ (ρR e₁)) _ C′)

    vl₁ : Value (⇑ᵗᵐ Vl′)
    vl₁ = renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl)

    vr₁ : Value (⇑ᵗᵐ Vr′)
    vr₁ = renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρs vr)

    -- the bodies, by the induction hypothesis
    inner : ℰ d s r₁ w₁ L.δβ (⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩)
      (⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩)
    inner =
      ℰ-resp d s r₁ w₁ δ′≈
        (ℰᵍ-≡ (castL₂ (⇑ᵗᵐ Vl′)) (castR₂ (⇑ᵗᵐ Vr′))
          (ih d s p₁ r₁ w₁ hyp₂ preC₂ preA₂ vl₁ vr₁
            (typed₁ , srcH (≤-trans (n≤1+n s) le))))

    -- both reveals, then both type applications
    out : ℰ d (suc s) r₁ w′ (extPairI T (ιT w′ T₀) L.Lt δe)
      (renameᵗᵐ ρ (Vl ⟨ ⌈ cwL ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ BtR [ T₀ ])
    out =
      anti₁₁ d r₁ stepL stepR (stᴬ w′ T₀) (tagsLRT w′ T₀ tg)
        (okBindLRT w′ T T₀ tg)
        (ℰᵍ-≡ (cong (λ X → ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ X 〗♯ ⟩) eBg)
          (cong (λ X → ⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ X 〗♯ ⟩)
            eBgR)
          (L.lamPair inner))

  clause : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n
    → (cd : SDesc (ΔL w′) (ΔR w′)) → WFS cd
    → ∀ T₀ → rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀
    → ∀ B₀ → substᵗ (extsᵗ (δr (δ ↑ᴵ e))) D
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀
    → ℰ d n′ r₁ w′ (extPairI (leftTyS cd) (rightTyS cd)
          (sem (leafBelowS d (≤′-refl {n′}) cd)) (δ ↑ᴵ e))
        (renameᵗᵐ (ρL e) (Vl ⟨ ⌈ cwL ⌉ ⟩)
          ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) B [ leftTyS cd ])
        (renameᵗᵐ (ρS e) (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ B₀ [ T₀ ])
  clause e {zero} le cd wf T₀ eqT B₀ eqB = ℰ-zero d r₁ _
  clause {w′} e {suc s} le (sdesc Xs Ys c₀) wf T₀ eqT B₀ eqB =
    ℰ-pairI (sym eqT)
      (subst (λ X → ℰ d (suc s) r₁ w′ (extPairI (repL Xs c₀) (ιT w′ T₀)
                      (sem (leafBelowS d (≤′-refl {suc s})
                        (sdesc Xs Ys c₀))) (δ ↑ᴵ e))
                      (renameᵗᵐ (ρL e) (Vl ⟨ ⌈ cwL ⌉ ⟩)
                        ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) B [ repL Xs c₀ ])
                      (renameᵗᵐ (ρS e) (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ X [ T₀ ]))
        (C.eBt) C.out)
    where
    module C = Clause e s le Xs Ys c₀ wf T₀ eqT B₀ eqB

  goal : ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ cwL ⌉ ⟩) (Vr ⟨ ⌈ crW ⌉ ⟩)
  goal = ℰ-value d n (∀⊑∀ r₁) w
    (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c neL vl)
    (vr 《 CT.genᵥ ⦃ Bnv = Dnv₀ ⦄ ⦃ z∈B = zD₀ ⦄ neR safeR 》)
    (pair→𝒱 d n r₁ w
      (allPair-from d n r₁ w {Vl = Vl ⟨ ⌈ cwL ⌉ ⟩} {Vr = Vr ⟨ ⌈ crW ⌉ ⟩}
        clause))

-- case 1: a left `gen` against a right `gen`, into `∀⊑∀`
caseGenGen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (r₁ : pair Φt ⊢ B ⊑ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) ((gen c) A≢★) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) ((gen c′) C≢★) ⌉ ⟩)
caseGenGen {A = A} {C′ = C′} c A≢★ c′ C≢★ ih p r₁ d n w {δ} h pC pA vl vr
    hyp with substᵗ (δl δ) A ≟Ty ★ | substᵗ (σR h) C′ ≟Ty ★
caseGenGen {A = A} {C′ = C′} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ c′ C≢★ ih p r₁ d n w {δ}
    h pC pA vl vr hyp | yes eq | q =
  ⊥-elim (genSrc★ Bnv zB c A≢★ (δl δ) eq)
caseGenGen {A = A} {C′ = C′} ⦃ Dnv = Dnv ⦄ ⦃ zD ⦄ c A≢★ c′ C≢★ ih p r₁ d n
    w {δ} h pC pA vl vr hyp | no ne | yes eq =
  ⊥-elim (genSrc★ Dnv zD c′ C≢★ (σR h) eq)
caseGenGen {A = A} {C′ = C′} c A≢★ c′ C≢★ ih p r₁ d n w {δ} h pC pA vl vr
    hyp | no ne | no ne′ =
  MainGG.goal c c′ ih d n p r₁ w h pC pA vl vr hyp ne ne′
