module proof.LR.CaseAll where

-- File Charter:
--   * The cast lemma's rows with a left `∀ᶜ` against a right `∀ᶜ`
--     (notes/logrel-dgg.md, "Left `∀ᶜ` against right `∀ᶜ`").  Across
--     `∀⊑∀`/`∀⊑` the rows are impossible (`proof.LR.Positions`); the
--     other two shapes are here.
--   * `∀⊑` to `∀⊑` (`caseAllOnly`): only the left instantiates; case 7's
--     `MainO` with the whole right `∀ᶜ` as its right cast.  The same
--     against a right `↦` (`caseAllFun`), also a value cast.
--   * `∀⊑∀` to `∀⊑∀` (`caseAllPair`): at a clause of the target's pair
--     value, both sides take `β-∀` (`twoPure`), the hypothesis's pair
--     clause at the same descriptor, then the induction hypothesis at
--     the bodies under the extended interpretations (`MainP`).  The new
--     variable is paired on both sides, with the clause's leaf on both;
--     the old variables are moved by `VarI-extP`.
--   * The new variable's base cases: both sides cast by `refl∼` of the
--     clause's types (`proof.LR.IdentityCastR`, `selfPairW`, at a
--     well-formed descriptor), and the left alone (`selfP-pair`, the
--     identity-cast lemma).  Example: both casts `∀ᶜ (id X ↦ id X)`,
--     the clause at `ℕ → ℕ`: the right's body cast is
--     `(id ℕ ↦ id ℕ) ↦ (id ℕ ↦ id ℕ)`, so a right argument is wrapped in
--     the proxy `⟨ id ℕ ↦ id ℕ ⟩`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; all; fun; _⦂∀_[_];
  renameᵗᵐ; ⊢•)
open import Coercion using (⌈_⌉; _[_]⇝)
open import proof.Coercion using (⌈⌉-rename; ⌈⌉-renameᵐ; ⌈⌉-[])
open import Reduction using (_—→_; β-∀)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (_≈ˡ_; ≈ˡ-sym; ≈ˡ-trans; leaf≈;
  ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡; ≈ᴵ-sym; ↑ᴵ-trans)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extPairI;
  leafBelowS-good; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-stepR;
  ℰ-bind₂ᵀ; mplug; renameMFrame; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.CastSubst using (Agree; _≅ᶜ_; ≅ᶜ-⟨⟩; _⟫_; agree-ren;
  renAfter;
  agree-flip; module CastL; sym-≅; ⟨⟩-inj; sym-refl)
open import proof.LR.CastLemma using (VarI; CastRel; CastRel-map;
  CastRel-resp; toW; fromW; CastCase; CastHyp; sL; sR; σR; νL; νR; srcI;
  good; goodS; freshP; freshO; freshR; freshPS; freshOS; freshRS;
  starFree; starFreeR; var; varF; ℰ-down; ren≡★; renSE; _⟪_⟫; ls)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-ext; PreB-body; pre-typed; FreshP; FreshO; both; FreshP-↑;
  FreshO-↑)
open import proof.LR.ConvRight using (FreshR; FreshR-↑)
open import proof.LR.ConvClose using (oracle-all; oracleR-all)
open import proof.LR.ConvMain using (pre∀)
open import proof.LR.Case6 using (to-∘∘; retype)
open import proof.LR.Case7 using (module OldVars; module ExtEnvs;
  module MainO; pair→𝒱)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.IdentityCast using (refl-rename; open-•; selfP-pair)
open import proof.LR.IdentityCastR using (selfPairW)
open import proof.LR.Frame using (cast)

------------------------------------------------------------------------
-- `∀⊑` to `∀⊑`
------------------------------------------------------------------------

-- the induction hypothesis at the left's body against the whole right
-- cast, whose right is a value
caseAllOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B) (c′ : extᵐ ν′ ⊢ C ∼ D)
  → CastCase c (∀ᶜ c′)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ `∀ C) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ `∀ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C) → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) (∀ᶜ c) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) (∀ᶜ c′) ⌉ ⟩)
caseAllOnly c c′ ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c (∀ᶜ c′) (λ ()) (λ ()) ih d n
    Anv z p₁ Bnv zB r₁ w h pC pA vl vr hyp (λ s v → v 《 all 》)

-- the same against a right `↦` (a function proxy is a value).  Example:
-- left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`, right `id ★ ↦ id ★`, at
-- `∀X.X→★ ⊑ ★→★` on both sides.  By precision both derivations are `∀⊑`.
caseAllFun : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C₁ C₂ D₁ D₂ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B)
    (c₁′ : flipᵐ ν′ ⊢ D₁ ∼ C₁) (c₂′ : ν′ ⊢ C₂ ∼ D₂)
  → CastCase c (c₁′ ↦ c₂′)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C₁ ⇒ C₂) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ D₁ ⇒ D₂) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (C₁ ⇒ C₂) → PreB w (δr δ) (σR h) (D₁ ⇒ D₂)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) (∀ᶜ c) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) (c₁′ ↦ c₂′) ⌉ ⟩)
caseAllFun c c₁′ c₂′ ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c (c₁′ ↦ c₂′) (λ ()) (λ ()) ih d n
    Anv z p₁ Bnv zB r₁ w h pC pA vl vr hyp (λ s v → v 《 fun 》)

------------------------------------------------------------------------
-- The new paired variable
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

-- VarI under one more variable, paired on both sides: at the old
-- variables from VarI before it, at the new one `new`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ : Env∼ (ΔL w)} {νR₁ νR₂ : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ (extᵐ ν′) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = OldVars d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = OldVars d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    open ExtEnvs aL aR

  VarI-extP : VarI Φs Φt d w δ₁s δ₁t sL₁ sR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t
         (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩)
         (λ V → V ⟨ ⌈ SubstEnv∼.self sR₂ zero ⌉ ⟩))
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt}))
         w δ₂s δ₂t (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩) (λ V → V))
    → VarI (pair Φs) (pair Φt) d w δ₂s δ₂t sL₂ sR₂
  VarI.selfP (VarI-extP v new newL) ↔-here ↔-here k = new k
  VarI.selfP (VarI-extP v new newL) (↔-pair {X = Z} {Y = Y′} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extP v new newL) ↔-here ↔-here k = newL k
  VarI.selfPL (VarI-extP v new newL) (↔-pair {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extP v new newL) (only-pair {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upO o′ (only-pair o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extP v new newL) ↔-here refl ()
  VarI.toP (VarI-extP v new newL) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (toR Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extP v new newL) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-pair o)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extP v new newL) ↔-here refl ()
  VarI.fromP (VarI-extP v new newL) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upP x (↔-pair x))
      (fromL Z eq eq t) (fromR Y′ eq′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extP v new newL) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upO o (only-pair o))
      (fromL Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extP v new newL) ↔-here () eq′ t′ k
  VarI.genTo (VarI-extP v new newL) (↔-pair {X = Z} {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upO o (only-pair o))
      (selfL Z) (toR Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extP v new newL) (only-pair {X = Z} o) (↔-pair {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upP x (↔-pair x))
      (selfL Z) (fromR Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- `∀⊑∀` to `∀⊑∀`
------------------------------------------------------------------------

-- the `∀⊑∀` value relation is its clause
𝒱→pair : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (∀⊑∀ p) w δ V V′ → allPair d n p w δ V V′
𝒱→pair ≺ n p w r = r
𝒱→pair ≻ n p w r = r

-- a pure step on each side, each counted in its direction
twoPure : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml₁ : Term (ΔL w)}
    {Mr Mr₁ : Term (storeR w)}
  → Ml —→ Ml₁ → Mr —→ Mr₁ → (∀ {s} → s ≤ n′ → ℰ d s p w δ Ml₁ Mr₁)
  → ℰ d n′ p w δ Ml Mr
twoPure ≺ {zero} p sl sr k = ℰ-zero ≺ p _
twoPure ≺ {suc m} p sl sr k =
  ℰ-stepL ≺ m p _ sl (ℰ-stepR ≺ m p _ sr (k (n≤1+n m)))
twoPure ≻ {zero} p sl sr k = ℰ-zero ≻ p _
twoPure ≻ {suc m} p sl sr k =
  ℰ-stepL ≻ (suc m) p _ sl (ℰ-stepR ≻ m p _ sr (k (n≤1+n m)))

module MainP {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {A B : Ty (suc Δ)} {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    (c′ : extᵐ ν′ ⊢ C ∼ D) (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C))
    (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  -- the two body casts at w, and renamed into a future
  cl₁ : extᵐ (νL h)
    ⊢ substᵗ (extsᵗ (δl δ)) A ∼ substᵗ (extsᵗ (δl δ)) B
  cl₁ = subst∼ (ext-SubstEnv∼ (sL h)) c

  clρ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νL h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)
      ∼ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) B)
  clρ ρ = rename∼ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h))) cl₁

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

    -- the target's and the source's interpretation of the bodies: the
    -- same new leaf, paired
    δt₁ δS₁ : Interp (suc Δ) (suc Δ′) (ΔL w′) (ΔR w′)
    δt₁ = extPairI T TR L δe
    δS₁ = extPairI T TR L (srcI h ↑ᴵ e)

    gt₀ : GoodI δe
    gt₀ = GoodI-↑ {δ = δ} (good h) e

    gs₀ : GoodI (srcI h ↑ᴵ e)
    gs₀ = GoodI-↑ {δ = srcI h} (goodS h) e

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = δe}
      (leafBelowS-good d le cd) gt₀

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = srcI h ↑ᴵ e}
      (leafBelowS-good d le cd) gs₀

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    AL : Ty (suc (ΔL w′))
    AL = renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)

    Ct Bt : Ty (suc (storeR w′))
    Ct = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) C)
    Bt = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) D)

    eCg : substᵗ (extsᵗ σe) C ≡ Ct
    eCg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ C)))

    eBg : substᵗ (extsᵗ σe) D ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ D)))

    eBt : Bt ≡ B₀
    eBt = trans (sym eBg) (pre∀ D (PreB-↑ preA e) eqB)

    -- both type applications take `β-∀`
    Ml₁ : Term (ΔL w′)
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ ⌈ clρ ρ [ T ]ᶜ ⌉ ⟩

    Mr₁ : Term (storeR w′)
    Mr₁ = (Vr′ ⦂∀ Ct [ T₀ ]) ⟨ ⌈ crρ ρs [ T₀ ]ᶜ ⌉ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl)
          (trans (sym (⌈⌉-[] (clρ ρ) T))
            (cong (_[ T ]⇝)
              (sym (⌈⌉-rename _ (extᵗ (toRenameᵗ ρ))
                (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h)))
                cl₁)))))

    stepR : renameᵗᵐ ρs (Vr ⟨ ⌈ ∀ᶜ cr₁ ⌉ ⟩) ⦂∀ Bt [ T₀ ] —→ Mr₁
    stepR =
      β-∀ (renameᵗᵐ-preserves-Value ρs vr)
        (trans (sym (⌈⌉-[] (crρ ρs) T₀))
          (cong (_[ T₀ ]⇝)
            (sym (⌈⌉-rename _ (extᵗ (toRenameᵗ ρs))
              (extᵐ-rename (toRenameᵗ ρs) (renameEnv∼-preserves ρs (νR h)))
              cr₁))))

    -- the hypothesis's pair clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′
      → ℰ d s p₁ w′ δS₁ (Vl′ ⦂∀ AL [ T ]) (Vr′ ⦂∀ Ct [ T₀ ])
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ eqL (cong (λ X → Vr′ ⦂∀ X [ T₀ ]) eCg)
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (𝒱→pair d n p₁ w (proj₂ hyp) e le cd wf T₀ eqT
              (substᵗ (extsᵗ σe) C) (PreB-body C (PreB-↑ preC e)))))
      where
      eqL : Vl′ ⦂∀ substᵗ (extsᵗ (δl (srcI h ↑ᴵ e))) A [ T ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong (λ X → Vl′ ⦂∀ X [ T ])
        (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A))))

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

      E : ∀ {w₃} → w₃ ⊒ w′ → w₃ ⊒ w
      E e₃ = ⊒-trans e₃ e

      hL : ∀ X → CastL.σC (sL h) ρ T (ρL e″) X ≡ δl (δt₁ ↑ᴵ e″) X
      hL zero = refl
      hL (suc X) =
        trans (CastL.σC-suc (sL h) ρ T (ρL e″) X)
          (sym (renameᵗ-comp (toRenameᵗ ρ) (toRenameᵗ (ρL e″)) (δl δ X)))

      sL₂ : SubstEnv∼ (extᵐ ν) (renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)))
        (δl (δt₁ ↑ᴵ e″))
      sL₂ = CastL.envL (sL h) ρ T (ρL e″) hL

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

      hyp₂ : CastHyp (pair Φs) (pair Φt) d w″ (δt₁ ↑ᴵ e″) (extᵐ ν)
        (extᵐ ν′)
      hyp₂ = record
        { sL = sL₂
        ; σR = σ₂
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
                {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { (only-pair {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = L} fRX
            ; (↔-pair {X = Z} x) → FreshR-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
        ; starFree = λ
            { zero ne′ eq → ne′ refl
            ; (suc Z) ne′ eq → starFree h Z ne′
                (ren≡★ (toRenameᵗ ρ) (ren≡★ (toRenameᵗ (ρL e″)) eq)) }
        ; starFreeR = λ
            { zero ne′ eq → ne′ refl
            ; (suc Y) ne′ eq → starFreeR h Y ne′
                (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e″)) eq)) }
        ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
        ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
        }
        where
        fPX : FreshP d both w′ L T T₀
        fPX = proj₁ (oracle-all d n′) le ≤-refl cd wf T₀ eqT

        fRX : FreshR d w′ L T₀
        fRX = oracleR-all d n′ le ≤-refl cd wf T₀ eqT

        module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
            (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
              ≡ renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)) ‼ X)
            {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ νR₂ ‼ Y) where

          e₃ : w‴ ⊒ w′
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = E e₃

          δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
          δ₂t = (δt₁ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δt₁ ↑ᴵ e″) ⟪ leaf (δS₁ ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

          lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcI h ↑ᴵ e) e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans (srcI h) e₃ e) Z))

          ρLeq : ∀ X → toRenameᵗ (ρL e‴) (CastL.πL (sL h) ρ T (ρL e″) X)
            ≡ toRenameᵗ (ρL E′) X
          ρLeq = to-∘∘ (ρL e‴) (ρL e″) ρ

          -- the old variables keep their modes in νL′
          eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
          eνL′ X = trans (cong (νL′ ‼_) (sym (ρLeq X)))
            (trans (eνL (CastL.πL (sL h) ρ T (ρL e″) X))
              (CastL.eπL (sL h) ρ T (ρL e″) X))

          sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

          aL : Agree suc
            (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
          aL = agree-ren {ν₂ = νL′} {νL′} (CastL.πL (sL h) ρ T (ρL e″))
            (toRenameᵗ (ρL e‴)) (toRenameᵗ (ρL E′))
            (CastL.eπL (sL h) ρ T (ρL e″)) eνL eνL′ refl ρLeq
            (CastL.envL-old (sL h) ρ T (ρL e″) hL)

          πR : storeR w ⇒ʳ storeR w″
          πR = CastL.πL (sR h) ρs T₀ (ρS e″)

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (πR X) ≡ toRenameᵗ (ρS E′) X
          pw₂ = to-∘∘ (ρS e‴) (ρS e″) ρs

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (πR Y)) (CastL.eπL (sR h) ρs T₀ (ρS e″) Y))

          aR : Agree suc (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} πR (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) (CastL.eπL (sR h) ρs T₀ (ρS e″)) eν eν′
            refl pw₂ (CastL.envL-old (sR h) ρs T₀ (ρS e″) hR)


          -- the new variable's world casts are `refl∼` on both sides
          selfZ : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZ Wl =
            trans (cong (λ cc → Wl ⟨ ⌈ rename∼ (toRenameᵗ (ρL e‴)) h‴ cc ⌉ ⟩)
                    (refl-rename (toRenameᵗ (ρL e″)) h″ T))
              (trans (cong (λ cc → Wl ⟨ ⌈ cc ⌉ ⟩)
                       (refl-rename (toRenameᵗ (ρL e‴)) h‴
                         (renameᵗ (toRenameᵗ (ρL e″)) T)))
                (cong (λ A₀ → Wl ⟨ ⌈ refl∼ {μ = νL′} A₀ ⌉ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρL e″))
                            (toRenameᵗ (ρL e‴)) T)
                    (renameᵗ-cong T
                      (λ X → sym (toRenameᵗ-∘ (ρL e‴) (ρL e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρL e″) (renameEnv∼ ρ (νL h))
            h‴ = eνL

          selfZR : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ ⌈ SubstEnv∼.self
                     (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂) zero ⌉ ⟩
              ≡ Wr ⟨ ⌈ refl∼ {μ = νR′}
                       (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⌉ ⟩
          selfZR Wr =
            trans (cong (λ cc → Wr ⟨ ⌈ rename∼ (toRenameᵗ (ρS e‴)) eν cc ⌉ ⟩)
                    (refl-rename (toRenameᵗ (ρS e″)) h″ T₀))
              (trans (cong (λ cc → Wr ⟨ ⌈ cc ⌉ ⟩)
                       (refl-rename (toRenameᵗ (ρS e‴)) eν
                         (renameᵗ (toRenameᵗ (ρS e″)) T₀)))
                (cong (λ A₀ → Wr ⟨ ⌈ refl∼ {μ = νR′} A₀ ⌉ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρS e″))
                            (toRenameᵗ (ρS e‴)) T₀)
                    (renameᵗ-cong T₀
                      (λ X → sym (toRenameᵗ-∘ (ρS e‴) (ρS e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρS e″) (renameEnv∼ ρs (νR h))

          selfZF : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = flipᵐ νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZF Wl = ≅ᶜ-⟨⟩ Wl (sym-≅ (⟨⟩-inj (selfZ Wl)) ⟫ sym-refl _)

          selfZRF : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼
                     (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
                     zero ⌉ ⟩
              ≡ Wr ⟨ ⌈ refl∼ {μ = flipᵐ νR′}
                       (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⌉ ⟩
          selfZRF Wr = ≅ᶜ-⟨⟩ Wr (sym-≅ (⟨⟩-inj (selfZR Wr)) ⟫ sym-refl _)

          new : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
            (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩)
            (λ V → V ⟨ ⌈ SubstEnv∼.self
                         (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
                         zero ⌉ ⟩)
          new k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZ V)) (λ V → sym (selfZR V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfPairW d k le cd T₀ eqT wf (srcI h ↑ᴵ e) δe gs₀ gt₀ e₃))

          newF : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
            (X⊑Y (↔-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩)
            (λ V → V ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼
                         (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
                         zero ⌉ ⟩)
          newF k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZF V)) (λ V → sym (selfZRF V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfPairW d k le cd T₀ eqT wf δe (srcI h ↑ᴵ e) gt₀ gs₀ e₃))

          -- the left alone at the new variable: the identity-cast lemma
          newL : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
            (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩)
            (λ V → V)
          newL k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZ V)) (λ V → refl)
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfP-pair d k le cd (srcI h ↑ᴵ e) δe gt₀ e₃))

          newLF : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
            (X⊑Y (↔-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩)
            (λ V → V)
          newLF k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZF V)) (λ V → refl)
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfP-pair d k le cd δe (srcI h ↑ᴵ e) gs₀ e₃))

          var₂ : VarI (pair Φs) (pair Φt) d w‴ δ₂s δ₂t
            sL‴
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarI-extP d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)
            new newL

          varF₂ : VarI (pair Φt) (pair Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sL‴)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarI-extP d w‴ lv lvs (agree-flip aL) (agree-flip aR)
            (CastHyp.varF h E′ eνL′ eν′) newF newLF

      preC₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) σ₂ C
      preC₂ = PreB-↑ (subst (λ U → PreB w′ (U •ˢ δr δe) (T₀ •ˢ σe) C)
        (sym eqT) (PreB-ext C (PreB-↑ preC e) T₀)) e″

      preA₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) σ₂ D
      preA₂ = PreB-↑ (subst (λ U → PreB w′ (U •ˢ δr δe) (T₀ •ˢ σe) D)
        (sym eqT) (PreB-ext D (PreB-↑ preA e) T₀)) e″

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩
          ≡ Q ⟨ ⌈ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⌉ ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ ⌈ subst∼ (sR hyp₂) c′ ⌉ ⟩
          ≡ Q ⟨ ⌈ renameᵐᶜ (ρS e″) (crρ ρs [ T₀ ]ᶜ) ⌉ ⟩
      castR₂ Q = CastL.castL (sR h) ρs T₀ (ρS e″) hR c′ Q

    -- the casts, by the induction hypothesis
    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉))) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast ⌈ crρ ρs [ T₀ ]ᶜ ⌉))) Qr)
    K e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡
        (trans (IH.castL₂ e″ Ql)
          (cong (λ c′ → Ql ⟨ c′ ⟩)
            (sym (⌈⌉-renameᵐ (ρL e″) (clρ ρ [ T ]ᶜ)))))
        (trans (IH.castR₂ e″ Qr)
          (cong (λ c′ → Qr ⟨ c′ ⟩)
            (sym (⌈⌉-renameᵐ (ρS e″) (crρ ρs [ T₀ ]ᶜ)))))
        (ih d (suc j) p₁ r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″) (IH.preA₂ e″) ql qr
          (t , q))

    coreP : ∀ {s} → s ≤ n′ → ℰ d s r₁ w′ δt₁ Ml₁ Mr₁
    coreP {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉)) (just (cast ⌈ crρ ρs [ T₀ ]ᶜ ⌉))
        typedH (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁
      (renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (renameᵗᵐ ρs (Vr ⟨ ⌈ ∀ᶜ cr₁ ⌉ ⟩) ⦂∀ B₀ [ T₀ ])
    out =
      subst (λ X → ℰ d n′ r₁ w′ δt₁
                     (renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
                       ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
                     (renameᵗᵐ ρs (Vr ⟨ ⌈ ∀ᶜ cr₁ ⌉ ⟩) ⦂∀ X [ T₀ ]))
        eBt (twoPure d r₁ stepL stepR coreP)

  goal : ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) (Vr ⟨ ⌈ ∀ᶜ cr₁ ⌉ ⟩)
  goal =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) (vr 《 all 》)
      (pair→𝒱 d n r₁ w
        (λ e le cd wf T₀ eqT B₀ eqB →
          ℰᵍ-map d _ _
            (λ l w″ e′ V V′ a →
              𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
            (Clause.out e le cd wf T₀ eqT B₀ eqB)))

-- left `∀ᶜ` against right `∀ᶜ` from `∀⊑∀` to `∀⊑∀`, from the induction
-- hypothesis at the bodies and the new variable's base case
caseAllPair : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
      {C D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B) (c′ : extᵐ ν′ ⊢ C ∼ D)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ D)
      d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C) → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) (∀ᶜ c) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) (∀ᶜ c′) ⌉ ⟩)
caseAllPair c c′ ih p₁ r₁ d n w h pC pA vl vr hyp =
  MainP.goal c c′ ih d n p₁ r₁ w h pC pA vl vr hyp
