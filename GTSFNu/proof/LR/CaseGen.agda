module proof.LR.CaseGen where

-- File Charter:
--   * The rows of a left `gen` against a right cast (notes/logrel-dgg.md,
--     "Two-sided `gen`"), other than `gen` against `gen` into `∀⊑∀`
--     (`proof.LR.CaseGenGen`):
--       - case 5 with the right in a frame (`MainGB`): `CaseLGen`'s
--         `MainGL` with the induction hypothesis at the body c against
--         the whole right cast g.  The right term is `Vr ⟨ g ⟩`, renamed;
--         the left's allocation and reveal leave it alone.
--       - a right value cast (`↦`, `∀ᶜ`, `gen`) into a target `∀⊑`
--         (`caseGenVal`): the right is a value, so `MainGB` at once.
--         Example: left `gen ((X!) ↦ (？X)) : ★→★ ∼ ∀X.X→X`, right
--         `id ★ ↦ id ★`, from `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.
--       - a right `inst` into a target `∀⊑` (`caseGenInstO`): case 6's
--         skeleton, as `proof.LR.CaseBAllInst`.  The right runs to a
--         value; at a clause, its run is replayed at the replay world,
--         where the right is its cast-time term and `MainGB` applies.
--         The left takes no step before the replay (its `β-gen` is
--         inside `MainGB`), so the replay is `replay0`.
--       - impossible: a right `∀ᶜ` into `∀⊑∀` (`genAllPairR`, by
--         positions), a right ground variable or `ι` (`genShape`).
--   * `genShape`, `projShape`: a `gen` keeps the shape, so a right
--     injection's or projection's ground has the left's target shape.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; map)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _∸_; _≤′_;
  ≤′-refl; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; m≤n+m∸n;
  ≤′⇒≤; ≤⇒≤′; +-monoʳ-≤)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; _⦂∀_[_]; ⇑ᵗᵐ;
  renameᵗᵐ; GenSafe)
import CastTerms as CT
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; subst-left-⇝; rename⇝;
  renameᵐ⇝)
open import proof.Coercion using (⌈⌉-rename; ⌈⌉-subst-left; ⌈⌉-renameᵐ)
open import Reduction using (_—→[_]_; bind; []; _∷_; StoreChanges)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (_—→^_[_]_; embedᶜˢ)
open import proof.TermRename using (renameᵗᵐ-id; renameᵗᵐ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.TypeSafety.InstValue using (inst-cast-value)
open import proof.Consistency using (gen-safe; renameGenSafe;
  subst-left-gen-safe)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (_≈ᴵ_; _≈ˡ_; δl≡; δr≡; leaf≈;
  ≈ˡ-refl; ≈ˡ-sym; ≈ˡ-trans; ≈ᴵ-sym; ↑ᴵ-trans; ℰᵍ-≡; ℰᵍ-map; ℰ-resp;
  Typedᴿ-≡; extOnlyI-resp; exts-cong)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  good-syn; 𝒱≤-cast; 𝒱-mono; 𝒱-down; onlyLeafS-good; onlyLeafS-≈)
open import proof.LR.Expression using (ℰ-value; Typedᴿ-mono)
open import proof.LR.SubstLemma using (to; 𝒱-substR; 𝒱-ren; RenI; rl≡;
  rr≡; rleaf; ℰᵍ-map⁺)
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.ConvLemma using (PreB; PreB-↑; _↑ˢ_; FreshI; fgood;
  fP; fO; forc; FreshP; FreshO; FreshP-↑; FreshO-↑; both; OnlyCl; leafLe;
  ∀-inj; storeFreshO; shift-term; shift-ty; embed-var; pre-typed)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.ConvMain using (allOnly-from)
open import proof.LR.ConvLambda using (RevL; revL₀; tagsLE; okBindLE;
  module LamOnly)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒;
  release-coh; ℰ-replay≻ᵛ; ℰ-replay≺ᵛ)
open import proof.LR.CastSubst using (Agree; aself; ato; afrom; acto;
  acfrom; _≅ᶜ_; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; rq-gen; ren-after; ren-≅; sl-≅;
  ren-sl; ren-ren; irr; renAfter; agree-ren; agree-flip)
open import proof.LR.CastLemma using (VarI; CastCase; CastHyp; sL; sR;
  σR; νL; νR; srcI; good; goodS; freshP; freshO; freshR; freshPS;
  freshOS; freshRS; starFree; starFreeR; var; varF; VarI-ext; renSE;
  _⟪_⟫; ls; ren≡★; only→𝒱; ℰ-runR; RunB; RStage; r≻; arrW; arrE;
  agree-refl)
open import proof.LR.CastCases using (subst∼-inst)
open import proof.LR.CaseLInst using (allocL; LStage-≤)
open import proof.LR.Case6 using (to-∘∘)
open import proof.LR.Case7 using (β-gen′)
open import proof.LR.CaseLGen using (module NewVar; genSrc★; cwG;
  genValueL)
open import proof.LR.CaseBAllInst using (lowB)
open import proof.LR.GroundAgree using (ShapeRel; shapeOf; shape-cast;
  shape-prec; groundAgree)
open import proof.LR.Positions using (∈→at; at★; unall; ★⊑; ★-unren;
  zero∉⇑; pair→; keep←; fresh→)

------------------------------------------------------------------------
-- Shapes and positions
------------------------------------------------------------------------

-- a right cast into a ground: the ground has the shape of the left
-- `gen`'s target
genShape : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′}
    {A : Ty Δ} {B : Ty (suc Δ)} {C′ G′ : Ty Δ′}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (g′ : Ground G′)
    (c′ : ν′ ⊢ C′ ∼ G′) (Cns : NonStar C′)
  → Φ ⊢ A ⊑ C′ → ShapeRel Φ (shapeOf (`∀ B)) (shapeOf G′)
genShape ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ g′ c′ Cns p =
  groundAgree p (nonStar≢★ Cns) ((gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★) (λ ())
    c′ (ground≢★ g′)

-- a right projection from a ground: the ground has the shape of the
-- target's left type (for a left `gen`, that of its source, `shapeG`)
projShape : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {Φ : Corr Δ Δ′} {E : Ty Δ}
    {G D′ : Ty Δ′} (g : Ground G) (c′ : ν′ ⊢ G ∼ D′) (Dns : NonStar D′)
  → Φ ⊢ E ⊑ D′ → ShapeRel Φ (shapeOf E) (shapeOf G)
projShape g c′ Dns r =
  subst (ShapeRel _ _) (sym (shape-cast c′ (ground≢★ g) (nonStar≢★ Dns)))
    (shape-prec r (nonStar≢★ Dns))

-- left `gen`, right `∀ᶜ`, into `∀⊑∀`: impossible.  The target puts X
-- where the right keeps its binder; X is not in the left's source, so
-- that source has `★` above it, and so has the right's source, where the
-- right keeps its binder.  Example: left `gen (∀ᶜ (id W ↦ ？X))` from
-- `∀W.W→★`, right `∀ᶜ (id Z ↦ id ★)`: the target would need
-- `∀W.W→X ⊑ Z→★`-like positions for X and Z at once.
genAllPairR : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C₀ D₀ : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → genᵐ ν ⊢ ⇑ᵗ A ∼ B → extᵐ ν′ ⊢ C₀ ∼ D₀ → zero ∈ᵗ B
  → Φs ⊢ A ⊑ `∀ C₀ → pair Φt ⊢ B ⊑ D₀ → ⊥
genAllPairR {A = A} c c′ zB p r₁ with ∈→at zB
genAllPairR {A = A} c c′ zB p r₁ | π , x =
  at★ (keep← c′ refl (pair→ r₁ ↔-here x))
    (unall (★⊑ (★-unren suc A (fresh→ c (zero∉⇑ A) x)) p))

------------------------------------------------------------------------
-- Case 5 with the right in a frame
------------------------------------------------------------------------

module MainGB {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) {Δ′} {ν′ : Env∼ Δ′} {C′ T′ : Ty Δ′}
    (g : ν′ ⊢ C′ ∼ T′) (ih : CastCase c g)
    (d : Dir) (sl n : ℕ) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′)
    (r₁ : only Φt ⊢ B ⊑ T′) (RV : RevL d sl both r₁)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    (preA : PreB w (δr δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (t : Typedᴿ w (substᵗ (δr (srcI h)) C′) Vr)
    (a : 𝒱 d n p w (srcI h) Vl Vr)
    (ne : substᵗ (δl δ) A ≢ ★)
  where

  cg : genᵐ (νL h) ⊢ ⇑ᵗ (substᵗ (δl δ) A) ∼ substᵗ (extsᵗ (δl δ)) B
  cg = subst-left-∼ (substᵗ-shift (δl δ) A) (subst∼ (gen-SubstEnv∼ (sL h)) c)

  safe₀ : GenSafe ⌈ cg ⌉
  safe₀ = gen-safe cg ne (substNonVar (extsᵗ (δl δ)) Bnv) (subst-∈ᵗ zB var-∈)

  cw : νL h ⊢ substᵗ (δl δ) A ∼ `∀ (substᵗ (extsᵗ (δl δ)) B)
  cw = cwG (sL h) c ne

  -- the right's cast at w
  cr : νR h ⊢ substᵗ (σR h) C′ ∼ substᵗ (σR h) T′
  cr = subst∼ (sR h) g

  -- at a clause of the target, at the descriptor `sdesc Xs Ys c₀`
  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′)) where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρv = toRenameᵗ ρ

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = repL Xs c₀

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    -- the left's `β-gen` at T: the body cast renamed into w′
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

    Ml₁ : Term (suc (ΔL w′))
    Ml₁ = ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→[ bind T ] Ml₁
    stepL =
      subst₂ (λ X c₀ → renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ X [ T ] —→[ bind T ]
                         ⇑ᵗᵐ Vl′ ⟨ c₀ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩)
        (sym eBg) cgρ≡
        (β-gen′ (renameᵗᵐ-preserves-Value ρ vl)
          (subst-left-gen-safe eSh (renameGenSafe (extᵗ ρv) eg safe₀)))

    -- α's tag is its entry: the clause's descriptor sealed by α
    ρ₁ : ΔL w′ ↪ᵗ suc (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    E₁ : Entry (suc (ΔL w′)) (ΔR w′)
    E₁ = seals zero (map (renameVar ρ₁) Xs) (map (renameWrap id↪ᵗ) Ys)
      (renameDesc ρ₁ id↪ᵗ c₀)

    tg : Tag (suc (ΔL w′)) (ΔR w′)
    tg = nothing , E₁

    -- the target's leaves are closed under conversions
    fδ : FreshI Φt d (n′ ∸ sl) both w′ δe (σR h ↑ˢ e)
    fgood fδ = GoodI-↑ {δ = δ} (good h) e
    fP fδ {Z} x = FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)
    fO fδ {Z} o = FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)
    forc fδ = oracle-all d (n′ ∸ sl)

    module L = LamOnly d sl {N = n′ ∸ sl} ≤-refl (leafLe sl le) r₁ RV w′
      {δ = δe} {σ = σR h ↑ˢ e} fδ Xs Ys c₀ tg

    w₁ = L.w₁
    e₁ = L.e₁

    -- the body's interpretation, X read as α, and its source
    δ′ δS′ : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
    δ′ = interp (extsᵗ (δl δe)) (δr L.δβ) (leaf L.δβ)
    δS′ = extOnlyI (＇ zero) L.Ls ((srcI h ↑ᴵ e) ↑ᴵ e₁)

    δ′≈ : δ′ ≈ᴵ L.δβ
    δl≡ δ′≈ zero = refl
    δl≡ δ′≈ (suc X) = sym (shift-ty T (δl δe X))
    δr≡ δ′≈ Y = refl
    leaf≈ δ′≈ X = ≈ˡ-refl

    gt′ : GoodI δ′
    gt′ = GoodI-extOnlyI {T = ＇ zero} {δ = δe ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = δe} (GoodI-↑ {δ = δ} (good h) e) e₁)

    gs′ : GoodI δS′
    gs′ = GoodI-extOnlyI {T = ＇ zero} {δ = (srcI h ↑ᴵ e) ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = srcI h ↑ᴵ e} (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)

    sL₂ : SubstEnv∼ (genᵐ ν) (genᵐ (renameEnv∼ ρ (νL h))) (δl δ′)
    sL₂ = gen-SubstEnv∼ (renSE ρ (sL h))

    sR₂ = renSE (ρS e₁) (renSE ρs (sR h))

    νe : Env∼ (storeR w′)
    νe = renameEnv∼ ρs (νR h)

    -- an old variable's left type, after α
    shL : ∀ Z → renameᵗ (toRenameᵗ (ρL e₁)) (δl δe Z) ≡ δl δ′ (suc Z)
    shL Z = shift-ty T (δl δe Z)

    module Var {w‴} (e‴ : w‴ ⊒ w₁) {νL′ : Env∼ (ΔL w‴)}
        (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
          ≡ genᵐ (renameEnv∼ ρ (νL h)) ‼ X)
        {νR′ : Env∼ (storeR w‴)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
          ≡ renameEnv∼ (ρS e₁) νe ‼ Y) where

      e₃ : w‴ ⊒ w′
      e₃ = ⊒-trans e‴ e₁

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e₃ e

      δ₂t δ₂s : Interp (suc Δ) Δ′ (ΔL w‴) (ΔR w‴)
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

      -- the old variables keep their modes in νL′
      eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
      eνL′ X = trans (cong (νL′ ‼_) (sym (pwL X)))
        (trans (eνL (π₁ X)) (prsL X))

      sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

      aL : Agree suc
        (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
      aL = agree-ren {ν₂ = νL′} {νL′} π₁ (toRenameᵗ (ρL e‴))
        (toRenameᵗ (ρL E′)) prsL eνL eνL′ refl pwL a₀

      -- the right's old variables
      prs = renameEnv∼-preserves ρs (νR h)

      π₃ : storeR w ⇒ʳ storeR w₁
      π₃ X = toRenameᵗ (ρS e₁) (toRenameᵗ ρs X)

      e₃′ : ∀ X → renameEnv∼ (ρS e₁) νe ‼ π₃ X ≡ νR h ‼ X
      e₃′ X = trans (renameEnv∼-preserves (ρS e₁) νe (toRenameᵗ ρs X))
        (prs X)

      a₁ : Agree (λ Y → Y) (renAfter {ν′ = renameEnv∼ (ρS e₁) νe} π₃ e₃′
             (sR h)) sR₂
      a₁ = agree-ren {ν₂ = renameEnv∼ (ρS e₁) νe}
        {renameEnv∼ (ρS e₁) νe} (toRenameᵗ ρs) (toRenameᵗ (ρS e₁)) π₃
        prs (renameEnv∼-preserves (ρS e₁) νe) e₃′ refl (λ X → refl)
        (agree-refl (renSE ρs (sR h)))

      pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
      pw₂ = to-∘∘ (ρS e‴) (ρS e₁) ρs

      eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
        (trans (eν (π₃ Y)) (e₃′ Y))

      aR : Agree (λ Y → Y)
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
      aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
        (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

      -- X: the store variable α, its tag its leaf
      gt₂ : GoodI δ₂t
      gt₂ = GoodI-↑ {δ = δ′} gt′ e‴

      gs₂ : GoodI δ₂s
      gs₂ = GoodI-↑ {δ = δS′} gs′ e‴

      module N = NewVar d w‴ (only-here {Φ = Φs}) (only-here {Φ = Φt})
        {δs = δ₂s} {δt = δ₂t} gs₂ gt₂ {β = toRenameᵗ (ρL e‴) zero}
        (tags≡ e‴ zero) refl refl
      module NF = NewVar d w‴ (only-here {Φ = Φt}) (only-here {Φ = Φs})
        {δs = δ₂t} {δt = δ₂s} gt₂ gs₂ {β = toRenameᵗ (ρL e‴) zero}
        (tags≡ e‴ zero) refl refl

      var₂ : VarI (only Φs) (only Φt) d w‴ δ₂s δ₂t sL‴
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
      var₂ = VarI-ext d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)
        (λ k → N.newSelf k) (λ k → λ { refl () })
        (λ { k refl from★-dynamic → N.newFrom k _ })

      varF₂ : VarI (only Φt) (only Φs) d w‴ δ₂t δ₂s
        (flip-SubstEnv∼ sL‴)
        (flip-SubstEnv∼
          (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
      varF₂ = VarI-ext d w‴ lv lvs (agree-flip aL) (agree-flip aR)
        (CastHyp.varF h E′ eνL′ eν′) (λ k → NF.newSelf k)
        (λ { k refl to★-dynamic → NF.newTo k _ })
        (λ k → λ { refl () })

    hyp₂ : CastHyp (only Φs) (only Φt) d w₁ δ′ (genᵐ ν) ν′
    hyp₂ = record
      { sL = sL₂
      ; σR = (σR h ↑ˢ e) ↑ˢ e₁
      ; sR = sR₂
      ; ls = leaf δS′
      ; good = gt′
      ; goodS = gs′
      ; freshP = λ
          { (↔-only {X = Z} {Y = Y′} x) →
              subst (λ U → FreshP d both w₁ (leaf δ′ (suc Z)) U
                       (((σR h ↑ˢ e) ↑ˢ e₁) Y′)) (shL Z)
              (FreshP-↑ {d = d} e₁ {L = leaf δe Z} {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)))
          }
      ; freshO = λ
          { only-here → storeFreshO {d = d} {w = w₁} {L = L.Ls} good-syn
              {γ = zero}
          ; (only-only {X = Z} o) →
              subst (FreshO d w₁ (leaf δ′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o))) }
      ; freshR = λ
          { (↔-only {X = Z} x) → FreshR-↑ {d = d} e₁ {L = leaf δe Z}
              (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
      ; freshPS = λ
          { (↔-only {X = Z} {Y = Y′} x) →
              subst (λ U → FreshP d both w₁ (leaf δS′ (suc Z)) U
                       (((σR h ↑ˢ e) ↑ˢ e₁) Y′)) (shL Z)
              (FreshP-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x))) }
      ; freshOS = λ
          { only-here → storeFreshO {d = d} {w = w₁} {L = L.Ls} good-syn
              {γ = zero}
          ; (only-only {X = Z} o) →
              subst (FreshO d w₁ (leaf δS′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o))) }
      ; freshRS = λ
          { (↔-only {X = Z} x) → FreshR-↑ {d = d} e₁
              {L = leaf (srcI h ↑ᴵ e) Z}
              (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
      ; starFree = λ
          { zero ne′ ()
          ; (suc Z) ne′ eq → starFree h Z ne′ (ren≡★ ρv (ren≡★ suc eq)) }
      ; starFreeR = λ Y ne′ eq → starFreeR h Y ne′
          (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e₁)) eq))
      ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
      ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
      }

    preC₂ : PreB w₁ (δr δ′) (σR hyp₂) C′
    preC₂ = PreB-↑ (PreB-↑ preC e) e₁

    preA₂ : PreB w₁ (δr δ′) (σR hyp₂) T′
    preA₂ = PreB-↑ (PreB-↑ preA e) e₁

    -- the casts, read through the hypotheses
    castL₂ : ∀ (Q : Term (ΔL w₁))
      → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩ ≡ Q ⟨ ⌈ cgρ ⌉ ⟩
    castL₂ Q =
      ≅ᶜ-⟨⟩ Q
        (≅-sym (rns (extᵗ ρv) eg (rq-gen (ren-after ρv prsL (sL h))) c)
        ⟫ ≅-sym (sl-≅ (renameᵗ-shift ρv (substᵗ (δl δ) A)) _
          ⟫ ren-sl (extᵗ ρv) eg (substᵗ-shift (δl δ) A)
              (subst∼ (gen-SubstEnv∼ (sL h)) c)))

    castR₂ : ∀ (Q : Term (storeR w₁))
      → Q ⟨ ⌈ subst∼ (sR hyp₂) g ⌉ ⟩
        ≡ Q ⟨ renameᵐ⇝ (ρS e₁) (renameᵐ⇝ ρs ⌈ cr ⌉) ⟩
    castR₂ Q =
      trans
        (≅ᶜ-⟨⟩ Q
          (≅-sym (rns ρ″ e₂ (ren-after ρ″ e₂ (renSE ρs (sR h))) g)
          ⟫ ren-≅ e₂ e₂ (≅-sym (rns ρsv prs (ren-after ρsv prs (sR h)) g))))
        (cong (Q ⟨_⟩) (sym (trans
          (cong (renameᵐ⇝ (ρS e₁)) (⌈⌉-renameᵐ ρs cr))
          (⌈⌉-renameᵐ (ρS e₁) (renameᵐᶜ ρs cr)))))
      where
      ρ″ = toRenameᵗ (ρS e₁)
      ρsv = toRenameᵗ ρs
      prs = renameEnv∼-preserves ρs (νR h)
      e₂ = renameEnv∼-preserves (ρS e₁) (renameEnv∼ ρs (νR h))

    -- the source, weakened past X, at the body's source
    renI : RenI (wk-onlyᴿ {Ψ = Φs}) ((srcI h ↑ᴵ e) ↑ᴵ e₁) (srcI hyp₂)
    rl≡ renI X = shL X
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    p₁ : only Φs ⊢ ⇑ᵗ A ⊑ C′
    p₁ = wk-onlyᵖ p

    Vr₁ : Term (storeR w₁)
    Vr₁ = renameᵗᵐ (ρS e₁) Vr′

    srcH : ∀ {s} → s ≤ n → 𝒱 d s p₁ w₁ (srcI hyp₂) (⇑ᵗᵐ Vl′) Vr₁
    srcH {s} s≤ =
      to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) w₁)
        (to (𝒱-ren d s (wk-onlyᴿ {Ψ = Φs}) p w₁ renI)
          (subst (λ M → 𝒱 d s p w₁ ((srcI h ↑ᴵ e) ↑ᴵ e₁) M Vr₁)
            (shift-term T Vl′)
            (𝒱-down d s≤ p w₁
              (GoodI-↑ {δ = srcI h ↑ᴵ e}
                (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)
              (𝒱-mono d n p e₁ (GoodI-↑ {δ = srcI h} (goodS h) e)
                (𝒱-mono d n p e (goodS h) a)))))

    typed₁ : Typedᴿ w₁ (substᵗ (δr (srcI hyp₂)) C′) Vr₁
    typed₁ =
      Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e₁)) (δr δe) C′)
        (Typedᴿ-mono e₁
          (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
            (Typedᴿ-mono e t)))

    vl₁ : Value (⇑ᵗᵐ Vl′)
    vl₁ = renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl)

    vr₁ : Value Vr₁
    vr₁ = renameᵗᵐ-preserves-Value (ρS e₁)
      (renameᵗᵐ-preserves-Value ρs vr)

    -- the body against the whole right cast, by the induction hypothesis
    inner : ∀ {s} → s ≤ n
      → ℰ d s r₁ w₁ L.δβ (⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩)
          (renameᵗᵐ ρs (Vr ⟨ ⌈ cr ⌉ ⟩))
    inner {s} s≤ =
      ℰ-resp d s r₁ w₁ δ′≈
        (ℰᵍ-≡ (castL₂ (⇑ᵗᵐ Vl′))
          (trans (castR₂ Vr₁)
            (renameᵗᵐ-id (renameᵗᵐ ρs (Vr ⟨ ⌈ cr ⌉ ⟩))))
          (ih d s p₁ r₁ w₁ hyp₂ preC₂ preA₂ vl₁ vr₁ (typed₁ , srcH s≤)))

    out : ℰ d n′ r₁ w′ (extOnlyI T L.Lt δe)
      (renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (renameᵗᵐ ρs (Vr ⟨ ⌈ cr ⌉ ⟩))
    out = allocL d r₁ stepL (tagsLE w′ tg) (okBindLE w′ T tg)
      (λ {s} ls₀ →
        ℰᵍ-≡ (cong (λ X → ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ X 〗♯ ⟩) eBg)
          refl
          (L.lamOnly (≤-trans (LStage-≤ d ls₀) (m≤n+m∸n n′ sl))
            (inner (≤-trans (LStage-≤ d ls₀) (≤′⇒≤ le)))))

  goal : OnlyCl d sl n r₁ w δ (Vl ⟨ ⌈ cw ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  goal e le (sdesc Xs Ys c₀) oc =
    ℰᵍ-map d _ _
      (λ l w″ e′ V V′ a′ → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a′)
      (Clause.out e le Xs Ys c₀)

------------------------------------------------------------------------
-- A right value cast
------------------------------------------------------------------------

-- a right `gen` at a value is a value
genValueR : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) {Θ} {νR : Env∼ Θ}
    {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ) {V : Term Θ}
  → Value V → Value (V ⟨ ⌈ subst∼ s ((gen c′) C≢★) ⌉ ⟩)
genValueR {C′ = C′} c′ C≢★ {σ = σ} s v with substᵗ σ C′ ≟Ty ★
genValueR {C′ = C′} ⦃ Dnv ⦄ ⦃ zD ⦄ c′ C≢★ {σ = σ} s v | yes eq =
  ⊥-elim (genSrc★ Dnv zD c′ C≢★ σ eq)
genValueR {C′ = C′} ⦃ Dnv ⦄ ⦃ zD ⦄ c′ C≢★ {σ = σ} s v | no ne =
  v 《 CT.genᵥ ⦃ Bnv = substNonVar (extsᵗ σ) Dnv ⦄
         ⦃ z∈B = subst-∈ᵗ zD var-∈ ⦄ ne
         (gen-safe _ ne (substNonVar (extsᵗ σ) Dnv) (subst-∈ᵗ zD var-∈)) 》

-- case 5 against a right value cast (`↦`, `∀ᶜ`, `gen`): the induction
-- hypothesis at the body against the whole right cast
caseGenVal : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) {C′ T′ : Ty Δ′}
    (g : ν′ ⊢ C′ ∼ T′) → T′ ≢ ★ → CastCase c g
  → (∀ {Θ} {νR : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
       {V : Term Θ} → Value V → Value (V ⟨ ⌈ subst∼ s g ⌉ ⟩))
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (b : NonVar B)
      (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) T′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) ((gen c) A≢★) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) g ⌉ ⟩)
caseGenVal {A = A} c A≢★ g T≢★ ih gv d n p b z r₁ w {δ} h pC pA vl vr hyp
    with substᵗ (δl δ) A ≟Ty ★
caseGenVal {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ g T≢★ ih gv d n p b z r₁ w {δ} h
    pC pA vl vr hyp | yes eq = ⊥-elim (genSrc★ Bnv zB c A≢★ (δl δ) eq)
caseGenVal {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ g T≢★ ih gv d n p b z r₁ w {δ} h
    pC pA {Vl} {Vr} vl vr (t , a) | no ne =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl)
    (gv (sR h) vr)
    (only→𝒱 d n b z r₁ T≢★ w
      (MainGB.goal ⦃ Bnv ⦄ ⦃ zB ⦄ c g ih d 0 n p r₁ (revL₀ d both r₁) w h
        pC pA vl vr t a ne))

------------------------------------------------------------------------
-- A right `inst`: case 6's replay around `MainGB`
------------------------------------------------------------------------

-- the replay's stage: the clause's in `≺`, after the run's counted steps
-- in `≻`
stg : Dir → ℕ → ℕ → ℕ
stg ≺ k n′ = n′
stg ≻ k n′ = k + n′

stg≤ : ∀ d {K n′ m n} → n′ ≤ m → RunB d K m n → stg d K n′ ≤′ n
stg≤ ≺ le b = ≤⇒≤′ (≤-trans le b)
stg≤ ≻ {K} le b = ≤⇒≤′ (≤-trans (+-monoʳ-≤ K le) b)

-- the replay, with no left step before it
replay0 : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {w₁ w₂ w′ : World} (e₂ : w₂ ⊒ w₁) (e : w′ ⊒ w₂)
    (δᵇ : ℕ → Interp Δ Δ′ (ΔL w′) (ΔR w′)) {Ml : Term (ΔL w′)}
    {Mr₁ : Term (storeR w₁)} {k₀}
    {χs₀ : StoreChanges (storeR w₁) (storeR w₂)} {W : Term (storeR w₂)}
  → (∀ b → GoodI (δᵇ b)) → Mr₁ —→^ k₀ [ χs₀ ] W → Value W
  → StoreRen (ρS e) (Reduction.applyStores χs₀ (ΣR w₁)) (ΣR w′)
  → (∀ {w″} (e″ : w″ ⊒ w′) {m} → 0 < m → m ≤ n′ → ∀ {V V′}
       → 𝒱 d m q w″ (δᵇ (stg d k₀ n′) ↑ᴵ e″) V V′
       → 𝒱 d m q w″ (δᵇ n′ ↑ᴵ e″) V V′)
  → ℰ d (stg d k₀ n′) q (replayW w′ (replayPre (⊒-trans e e₂)) (ΣR w₁))
      (δᵇ (stg d k₀ n′)) Ml Mr₁
  → ℰ d n′ q w′ (δᵇ n′) Ml (renameᵗᵐ (ρS e) W)
replay0 ≺ {n′} q e₂ e δᵇ g r v hR low k =
  ℰ-replay≺ᵛ (replayPre (⊒-trans e e₂)) (replayPre e) (ρS e) q
    (release-coh e (replayPre e)) hR (g n′) r v k
replay0 ≻ {n′} q {w′ = w′} e₂ e δᵇ {k₀ = k₀} g r v hR low k =
  ℰᵍ-map⁺ ≻ n′ w′
    (λ le pos w″ e″ V V′ a →
      𝒱≤-cast ≻ ≤′-refl le q w″
        (low e″ pos (≤′⇒≤ le) {V} {V′} (𝒱≤-cast ≻ le ≤′-refl q w″ a)))
    (ℰ-replay≻ᵛ (replayPre (⊒-trans e e₂)) (replayPre e) (ρS e) q
      (release-coh e (replayPre e)) hR (g (k₀ + n′)) r v k)

-- the leaf at the replay's stage read back at the clause's: the same in
-- `≺`; in `≻` by the substitution lemma at the identity (`lowB`)
lowStg : ∀ d {K n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (q : only Φ ⊢ A ⊑ B)
    {w : World} (T : Ty (ΔL w)) (cd : SDesc (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {w″} (e″ : w″ ⊒ w) {m}
  → 0 < m → m ≤ n′ → ∀ {V V′}
  → 𝒱 d m q w″
      (extOnlyI T (sem (onlyLeafS d (≤′-refl {stg d K n′}) cd)) δ ↑ᴵ e″)
      V V′
  → 𝒱 d m q w″ (extOnlyI T (sem (onlyLeafS d (≤′-refl {n′}) cd)) δ ↑ᴵ e″)
      V V′
lowStg ≺ q T cd δ e″ pos le r = r
lowStg ≻ {K} {n′} q T cd δ e″ pos le r =
  lowB ≻ (r≻ {K} {n′}) q T cd δ e″ pos le r

module _ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCase c ((inst c₁′) B≢★))
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′)
    (b : NonVar B) (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ B′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′)) (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n p w (srcI h) Vl Vr)
    (ne : substᵗ (δl δ) A ≢ ★)
  where

  private
    module GB = MainGB c ((inst c₁′) B≢★) ih d 0 n p r₁ (revL₀ d both r₁) w
      h preC preA vl vr (proj₁ hyp) (proj₂ hyp) ne

  cr = GB.cr
  cw = GB.cw

  -- a clause of the target's left-only clause, at the arrival of the
  -- right's run
  module AtClause {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (run : Vr ⟨ ⌈ cr ⌉ ⟩ —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ} (st : Steps (pre w) χs p₁ ρ)
      {m} (bb : RunB d K m n) {w′} (e : w′ ⊒ arrW w st) {n′} (le : n′ ≤ m)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′))
    where

    cd : SDesc (ΔL w′) (ΔR w′)
    cd = sdesc Xs Ys c₀

    E : w′ ⊒ w
    E = ⊒-trans e (arrE w st)

    -- the replay world is a future of w with w's store
    R : replayW w′ (replayPre E) (ΣR w) ⊒ w
    R = replay-⊒ E

    T : Ty (ΔL w′)
    T = leftTyS cd

    δ₀ : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δ₀ = (δ ↑ᴵ arrE w st) ↑ᴵ e

    δᵇ : ℕ → Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δᵇ k = extOnlyI T (sem (onlyLeafS d (≤′-refl {k}) cd)) δ₀

    gb : ∀ b′ → GoodI (δᵇ b′)
    gb b′ = GoodI-extOnlyI {T = T} {δ = δ₀}
      (onlyLeafS-good d (≤′-refl {b′}) cd)
      (GoodI-↑ {δ = δ ↑ᴵ arrE w st}
        (GoodI-↑ {δ = δ} (good h) (arrE w st)) e)

    -- the replay world's interpretation is the clause's
    δR≈ : δ ↑ᴵ R ≈ᴵ δ₀
    δR≈ = ≈ᴵ-sym (↑ᴵ-trans δ e (arrE w st))

    s₀ = stg d K n′

    le₀ : s₀ ≤′ n
    le₀ = stg≤ d le bb

    eqM : renameᵗᵐ (ρL R) (Vl ⟨ ⌈ cw ⌉ ⟩)
        ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ R))) B [ T ]
      ≡ renameᵗᵐ (ρL e) (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δ₀)) B [ T ]
    eqM = cong₂ (λ M C → M ⦂∀ C [ T ])
      (trans (sym (renameᵗᵐ-∘ (ρL e) id↪ᵗ (Vl ⟨ ⌈ cw ⌉ ⟩)))
        (cong (renameᵗᵐ (ρL e)) (renameᵗᵐ-id (Vl ⟨ ⌈ cw ⌉ ⟩))))
      (substᵗ-cong B (exts-cong (δl≡ δR≈)))

    -- at the replay world: `MainGB`'s clause, the right at its
    -- cast-time term
    coreR : ℰ d s₀ r₁ (replayW w′ (replayPre E) (ΣR w)) (δᵇ s₀)
      (renameᵗᵐ (ρL e) (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δ₀)) B [ T ])
      (Vr ⟨ ⌈ cr ⌉ ⟩)
    coreR =
      ℰᵍ-≡ eqM (renameᵗᵐ-id (Vr ⟨ ⌈ cr ⌉ ⟩))
        (ℰ-resp d _ r₁ _
          (extOnlyI-resp (onlyLeafS-≈ d le₀ ≤′-refl cd) δR≈)
          (GB.Clause.out R le₀ Xs Ys c₀))

    clause : ℰ d n′ r₁ w′ (δᵇ n′)
      (renameᵗᵐ (ρL e) (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δ₀)) B [ T ])
      (renameᵗᵐ (ρS e) U)
    clause =
      replay0 d r₁ (arrE w st) e δᵇ gb run vU (ΣR⊒ e)
        (λ e″ pos le′ → lowStg d r₁ T cd δ₀ e″ pos le′) coreR

  -- the right runs to a value; the left is one
  fromRun : ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
    → Vr ⟨ ⌈ cr ⌉ ⟩ —→^ K [ χs ] U → Value U
    → ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ cw ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  fromRun run vU =
    ℰ-runR d (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl) run vU
      (λ st {m} bb →
        only→𝒱 d m b z r₁ B≢★ _
          (allOnly-from d m r₁ _ {Vl = Vl ⟨ ⌈ cw ⌉ ⟩}
            (λ { e le (sdesc Xs Ys c₀) oc →
                   AtClause.clause run vU st bb e le Xs Ys c₀ })))

  caseGenInstO′ : ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ cw ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  caseGenInstO′ with subst∼-inst (sR h) c₁′ B≢★
  caseGenInstO′ | ne′ , eq
      with inst-cast-value ⦃ substNonVar (extsᵗ (σR h)) Anv′ ⦄
        ⦃ subst-∈ᵗ z′ var-∈ ⦄
        (subst-right-∼ (substᵗ-shift (σR h) B′)
          (subst∼ (inst-SubstEnv∼ (sR h)) c₁′))
        ne′ vr (pre-typed preC (proj₁ hyp))
  caseGenInstO′ | ne′ , eq | K , Θ′ , χs , U , run , vU =
    fromRun (subst (λ cc → Vr ⟨ ⌈ cc ⌉ ⟩ —→^ K [ χs ] U) (sym eq) run) vU

-- case 5 against a right `inst`: the right runs first; each clause
-- replays its run (`caseGenInstO′`)
caseGenInstO : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) {C₁′ : Ty (suc Δ′)}
    {B′ : Ty Δ′} ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → CastCase c ((inst c₁′) B≢★)
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′) (b : NonVar B)
      (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ B′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C₁′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) ((gen c) A≢★) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ ⟩)
caseGenInstO {A = A} c A≢★ c₁′ B≢★ ih d n p b z r₁ w {δ} h pC pA vl vr
    hyp with substᵗ (δl δ) A ≟Ty ★
caseGenInstO {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ c₁′ B≢★ ih d n p b z r₁ w {δ} h
    pC pA vl vr hyp | yes eq = ⊥-elim (genSrc★ Bnv zB c A≢★ (δl δ) eq)
caseGenInstO {A = A} c A≢★ c₁′ B≢★ ih d n p b z r₁ w {δ} h pC pA vl vr
    hyp | no ne =
  caseGenInstO′ c c₁′ B≢★ ih d n p b z r₁ w h pC pA vl vr hyp ne
