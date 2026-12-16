module proof.LR.CaseLInst where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `inst` (case 4; notes/logrel-dgg.md, "The left cast alone"), from a
--     source `∀⊑` (X left-only): the right value does not move.
--     Example: left `(Λ ƛ x) ⟨inst (？X ↦ X!)⟩`, right `ƛ y`, from
--     `∀X.X→X ⊑ ★→★` to `★→★ ⊑ ★→★`.
--   * The left's `β-inst` allocates α := `★` (`allocL`: counted in `≺`
--     only); the hypothesis's clause at `sdesc [α] [] (desc ★⊑★ [] [])`
--     relates the left's instantiation at α to the right; the main
--     conversion lemma in mode left reveals α as `★` (`revC`, or `rev★G`
--     with slack 1 for the guarded clause into `★` in `≻`); the
--     substitution X := `★` (`SubI★`: the revealed leaf is `★⊑★`) gives
--     the body at `A [★]`; the induction hypothesis at `c [ ★/0 ]ᶜ`
--     relates the casts, read through the world after the allocation
--     (`HypL.hyp₂`: the casts as in case 6's right, `CastR`).
--   * No new hypothesis: `CastHyp` and `VarI` are moved to the futures
--     of the allocation world (`VarI-≅`, `HypL`).
--   * `InstL` is generic in the right: its term is the right value in a
--     frame (`fr`: none here, the right's cast in
--     `proof.LR.CaseInstInst.caseInstOnly`), and the casts are related
--     by the caller (`ihK`; here `ihL`, the left cast alone).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; _∸_;
  _≤′_;
  ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤⇒≤′;
  ≤′⇒≤; ≤-pred)
open import Data.Product using (_,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; ↑⇝_)
open import proof.Coercion using (⌈⌉-renameᵐ; ⌈⌉-↑; ⌈⌉-close-inst)
open import CastTerms using (Term; Value; _⟨_⟩; _⦂∀_[_]; ⇑ᵗᵐ; blame)
open import Reduction using (StoreChange; bind; applyBody; []; _∷_; β-inst;
  _—→[_]_;
  ↠-refl; ↠-step)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (embedᶜˢ; more; none)
open import proof.LR.Frame using (cast)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.WorldProps using (⊒-trans;
  stepExt)
open import proof.LR.InterpProps using (_≈ᴵ_; ≈ᴵ-sym; ≈ᴵ-trans; ↑ᴵ-trans;
  ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡)
open import proof.LR.Monotone using (GoodI-↑; onlyLeafS-good; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-anti-≺;
  ℰ-anti-≻; Typedᴿ-mono; MFrame; mplug; renameMFrame)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.SubstLemma using (SubI; sl≡; sr≡; sonly; spair;
  SubI-↑; 𝒱-subst; Gᵇ-subst; 𝒱-substR; 𝒱-XY; 𝒱-X★; leafBelow-⇔;
  leafG-⇔; ℰᵍ-map⁺; to; from; onlyBound)
open import proof.LR.PrecisionSubst using (singleOˢ; substᵖ)
open import proof.LR.ConvSyntax using (sealₛ; renₛ)
open import proof.LR.ConvLemma using (ConvI; FreshI; fgood; fP; fO; forc;
  ConvI-newO; ConvI-↑; module SealNewO; PreB; PreB-↑; _↑ˢ_; FreshP-↑;
  FreshO-↑; both; m-left; OnlyCl; leafLe; ∸-mono; UpB; UpB-∸;
  slack-∸; PreM-nothing; revRen; ⟨rev⟩-ren; shift-ty;
  shift-term; annot; open0; new-bind; embed-bind; extL; worldL; tagsL;
  okBindL)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.ConvLambda using (RevL; revL₀; revL₁)
open import proof.LR.ConvMain using (Gᵇ⇔𝒱; allOnlyG→Cl;
  nv⊑var; ⊑ι-closed)
open import proof.LR.CastLemma using (CastCaseL; CastHyp; sL; sR; σR; νL;
  νR; srcI; good; goodS; freshP; freshO; freshR; freshPS; freshOS;
  freshRS; starFree; starFreeR; var; varF; VarI; VarI-≅; renSE; _⟪_⟫; ls;
  ren≡★; agree-refl)
open import proof.LR.CastSubst using (module CastR; Agree; agree-ren;
  agree-flip; renAfter; ren-≅; ⟨⟩-inj; ≅ᶜ-⟨⟩)
open import proof.LR.CastCases using (castVar)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case6 using (to-∘∘)
open import proof.LR.Case7 using (𝒱→only)

------------------------------------------------------------------------
-- The left's allocation
------------------------------------------------------------------------

-- the stage after a left store step: one lower in `≺`, the same in `≻`
LStage : Dir → ℕ → ℕ → Set
LStage ≺ s n = suc s ≤ n
LStage ≻ s n = s ≡ n

LStage-≤ : ∀ d {s n} → LStage d s n → s ≤ n
LStage-≤ ≺ lt = ≤-trans (n≤1+n _) lt
LStage-≤ ≻ refl = ≤-refl

LStage-up : ∀ d {s n} → LStage d s n → UpB d s n
LStage-up ≺ lt = tt
LStage-up ≻ refl = ≤-refl

-- one left store step
allocL : ∀ d {n} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘL} {Ml : Term (ΔL w)}
    {Ml′ : Term ΘL} {Mr : Term (storeR w)} {χL : StoreChange (ΔL w) ΘL}
  → Ml —→[ χL ] Ml′
  → (tags : TyVar ΘL → Tag ΘL (ΔR w))
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ (χL ∷ [])) X)
            ≡ renameTag (embedᶜˢ (χL ∷ [])) id↪ᵗ (tag w X))
  → (∀ {s} → LStage d s n
       → ℰ d s p (mkWorld ΘL (ΔR w) tags (storeR w) (pre w) (ΣR w))
           (δ ↑ᴵ stepExt {w = w} (χL ∷ []) [] (done refl) tags ok)
           Ml′ Mr)
  → ℰ d n p w δ Ml Mr
allocL ≺ {zero} p sl tags ok k = ℰ-zero ≺ p _
allocL ≺ {suc s} p sl tags ok k =
  ℰ-anti-≺ p (more sl none) ↠-refl (done refl) tags ok (k ≤-refl)
allocL ≻ p sl tags ok k =
  ℰ-anti-≻ p (↠-step sl ↠-refl) none (done refl) tags ok (k refl)

------------------------------------------------------------------------
-- The substitution X := ★ at the revealed leaf
------------------------------------------------------------------------

-- `★` against `★`: the contents of α's values, and X's leaf after α's
-- reveal
core★ : ∀ {ΘL ΘR} → Desc ΘL ΘR
core★ = desc (★⊑★ {Φ = []}) []ᵛ []ᵛ

-- X left-only with leaf `★⊑★` (bound b) is X := `★`
SubI★ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} d {b n} (le : b ≤′ n) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → SubI (singleOˢ (★⊑★ {Φ = Φ})) d (onlyBound d b) w
      (extOnlyI ★ (sem (onlyLeafS d le (sdesc [] [] core★))) δ) δ
sl≡ (SubI★ d le w δ) zero = refl
sl≡ (SubI★ d le w δ) (suc X) = refl
sr≡ (SubI★ d le w δ) Y = refl
sonly (SubI★ ≺ le w δ) only-here {w′} e {k} pos lt =
  leafBelow-⇔ ≺ le ★⊑★ []ᵛ []ᵛ lt w′ _ _
sonly (SubI★ ≻ le w δ) only-here {w′} e {zero} () lt
sonly (SubI★ ≻ le w δ) only-here {w′} e {suc j} pos lt =
  leafG-⇔ le ★⊑★ []ᵛ []ᵛ (≤-pred lt) w′ _ _
sonly (SubI★ d le w δ) (only-only x) e {k} pos lt = 𝒱-X★ d k x _
spair (SubI★ d le w δ) (↔-only x) e {k} lt = 𝒱-XY d k x _

-- the body at X := ★
p★ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A C′} → only Φ ⊢ A ⊑ C′ → Φ ⊢ A [ ★ ]ᵗ ⊑ C′
p★ {Φ = Φ} {A} {C′} p =
  subst (λ D → Φ ⊢ A [ ★ ]ᵗ ⊑ D) (substᵗ-id C′)
    (substᵖ (singleOˢ (★⊑★ {Φ = Φ})) p)

-- at a positive stage, `Gᵇ` at a body gives `𝒱`
Gᵇ→𝒱 : ∀ j {Δ Δ′} {Φ : Corr Δ Δ′} {D} (q : Φ ⊢ D ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ ≻ (suc j) q w δ V V′ → 𝒱 ≻ (suc j) q w δ V V′
Gᵇ→𝒱 j ★⊑★ w ()
Gᵇ→𝒱 j ι⊑★ w ()
Gᵇ→𝒱 j (X⊑★ x) w ()
Gᵇ→𝒱 j (⇒⊑★ p q) w r = r
Gᵇ→𝒱 j (∀⊑ a z p) w r = r
Gᵇ→𝒱 j (∀⊑★ p) w r = r
Gᵇ→𝒱 j bot⊑★ w ()

------------------------------------------------------------------------
-- The reveal and the substitution, with slack g
------------------------------------------------------------------------

-- the substitution X := ★ at the stages after the left's step
SubG : Dir → ℕ → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A C′} → only Φ ⊢ A ⊑ C′
  → Set₁
SubG d g n {Δ} {Δ′} {Φ} p =
  ∀ {s} → LStage d s n → ∀ {w′}
    {δ₁ : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)}
    {δ₂ : Interp Δ Δ′ (ΔL w′) (ΔR w′)}
  → SubI (singleOˢ (★⊑★ {Φ = Φ})) d (onlyBound d (n ∸ g)) w′ δ₁ δ₂
  → ∀ {k} → 0 < k → k ≤ s → ∀ {V V′}
  → 𝒱 d k p w′ δ₁ V V′ → 𝒱 d k (p★ p) w′ δ₂ V V′

-- no slack
subG₀ : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A C′} (p : only Φ ⊢ A ⊑ C′)
  → SubG d 0 n p
subG₀ ≺ n {C′ = C′} p ls {w′} hS {k} pos k≤s r =
  to (𝒱-substR ≺ k (substᵗ-id C′) _ w′)
    (to (𝒱-subst ≺ k (singleOˢ ★⊑★) p w′ hS pos
          (≤-trans (s≤s k≤s) ls)) r)
subG₀ ≻ n {C′ = C′} p refl {w′} hS {k} pos k≤s r =
  to (𝒱-substR ≻ k (substᵗ-id C′) _ w′)
    (to (𝒱-subst ≻ k (singleOˢ ★⊑★) p w′ hS pos (s≤s k≤s)) r)

-- the guarded clause into `★` in `≻`: slack 1
subG₁ : ∀ m {Δ Δ′} {Φ : Corr Δ Δ′} {A} (a : NonVar A) (z : zero ∈ᵗ A)
    (p : only Φ ⊢ A ⊑ ★)
  → SubG ≻ 1 (suc m) p
subG₁ m a z p refl hS {zero} () k≤s r
subG₁ m a z p refl {w′} hS {suc j} pos k≤s r =
  Gᵇ→𝒱 j (p★ p) w′
    (to (Gᵇ-subst ≻ (suc j) (singleOˢ ★⊑★) a p w′ hS k≤s)
      (from (Gᵇ⇔𝒱 j p z a w′) r))

------------------------------------------------------------------------
-- Case 4
------------------------------------------------------------------------

-- the left's world cast, when the target is not read as `★`
cwL : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄ {Θ} {μ : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ ν μ σ → instᵐ ν ⊢ A ∼ ⇑ᵗ B → substᵗ σ B ≢ ★
  → μ ⊢ `∀ (substᵗ (extsᵗ σ) A) ∼ substᵗ σ B
cwL {B = B} ⦃ Anv ⦄ ⦃ zA ⦄ {σ = σ} s c ne =
  (inst_ ⦃ substNonVar (extsᵗ σ) Anv ⦄ ⦃ subst-∈ᵗ zA var-∈ ⦄
    (subst-right-∼ (substᵗ-shift σ B) (subst∼ (inst-SubstEnv∼ s) c))) ne

-- an `inst`'s body cast closed at `★`, read in the store after α
cl★ : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ} {Θ} {μ : Env∼ Θ}
    {σ : Δ ⇒ˢ Θ} → SubstEnv∼ ν μ σ → instᵐ ν ⊢ A ∼ ⇑ᵗ B
  → renameEnv∼ wk↪ᵗ μ
    ⊢ renameᵗ (toRenameᵗ wk↪ᵗ) ((substᵗ (extsᵗ σ) A) [ ★ ]ᵗ)
    ∼ renameᵗ (toRenameᵗ wk↪ᵗ) (substᵗ σ B)
cl★ {B = B} {σ = σ} s c =
  ↑ᶜ ((subst-right-∼ (substᵗ-shift σ B) (subst∼ (inst-SubstEnv∼ s) c))
    [ ★/0 ]ᶜ)

-- the hypotheses, read in a future of a left allocation (case 6's
-- `CastR`, at the left)
module HypL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Φs Φt : Corr Δ Δ′}
    (d : Dir) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) {w″} (e″ : w″ ⊒ worldL w) where

  e₁ : worldL w ⊒ w
  e₁ = extL w ★

  hτ : ∀ X → CastR.σC (sL h) (ρL e″) X ≡ δl ((δ ↑ᴵ e₁) ↑ᴵ e″) X
  hτ X =
    trans (CastR.σC-eq (sL h) (ρL e″) X)
      (sym (trans (renameᵗ-comp (toRenameᵗ (ρL e₁)) (toRenameᵗ (ρL e″))
                     (δl δ X))
        (renameᵗ-cong (δl δ X)
          (λ Y → cong (toRenameᵗ (ρL e″))
            (cong (λ ρ → toRenameᵗ ρ Y) (embed-bind ★))))))

  sL₂ = CastR.envR (sL h) (ρL e″) hτ
  sR₂ = renSE (ρS e″) (renSE (ρS e₁) (sR h))

  νe : Env∼ (storeR (worldL w))
  νe = renameEnv∼ (ρS e₁) (νR h)

  module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
      (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
        ≡ CastR.νC (sL h) (ρL e″) ‼ X)
      {νR′ : Env∼ (storeR w‴)}
      (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
        ≡ renameEnv∼ (ρS e″) νe ‼ Y) where

    e₃ : w‴ ⊒ worldL w
    e₃ = ⊒-trans e‴ e″

    E′ : w‴ ⊒ w
    E′ = ⊒-trans e₃ e₁

    pwL : ∀ X → toRenameᵗ (ρL e‴) (CastR.ρC (sL h) (ρL e″) X)
      ≡ toRenameᵗ (ρL E′) X
    pwL X = trans (to-∘∘ (ρL e‴) (ρL e″) wk↪ᵗ X)
      (cong (λ ρ → toRenameᵗ ((ρL e‴ ∘↪ ρL e″) ∘↪ ρ) X)
        (sym (embed-bind ★)))

    -- the old variables keep their modes in νL′
    eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
    eνL′ X = trans (cong (νL′ ‼_) (sym (pwL X)))
      (trans (eνL (CastR.ρC (sL h) (ρL e″) X)) (CastR.eC (sL h) (ρL e″) X))

    sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

    aL : Agree (λ X → X)
      (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
    aL = agree-ren {ν₂ = νL′} {νL′} (CastR.ρC (sL h) (ρL e″))
      (toRenameᵗ (ρL e‴)) (toRenameᵗ (ρL E′)) (CastR.eC (sL h) (ρL e″))
      eνL eνL′ refl pwL (CastR.envR-old (sL h) (ρL e″) hτ)

    prs = renameEnv∼-preserves (ρS e₁) (νR h)

    π₃ : storeR w ⇒ʳ storeR w″
    π₃ X = toRenameᵗ (ρS e″) (toRenameᵗ (ρS e₁) X)

    e₃′ : ∀ X → renameEnv∼ (ρS e″) νe ‼ π₃ X ≡ νR h ‼ X
    e₃′ X = trans (renameEnv∼-preserves (ρS e″) νe (toRenameᵗ (ρS e₁) X))
      (prs X)

    a₁ : Agree (λ Y → Y) (renAfter {ν′ = renameEnv∼ (ρS e″) νe} π₃ e₃′
           (sR h)) sR₂
    a₁ = agree-ren {ν₂ = renameEnv∼ (ρS e″) νe}
      {renameEnv∼ (ρS e″) νe} (toRenameᵗ (ρS e₁)) (toRenameᵗ (ρS e″)) π₃
      prs (renameEnv∼-preserves (ρS e″) νe) e₃′ refl (λ X → refl)
      (agree-refl (renSE (ρS e₁) (sR h)))

    pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
    pw₂ = to-∘∘ (ρS e‴) (ρS e″) (ρS e₁)

    eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
    eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
      (trans (eν (π₃ Y)) (e₃′ Y))

    aR : Agree (λ Y → Y)
      (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
      (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
    aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
      (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

    δ₂t δ₂s : Interp Δ Δ′ (ΔL w‴) (ΔR w‴)
    δ₂t = ((δ ↑ᴵ e₁) ↑ᴵ e″) ↑ᴵ e‴
    δ₂s = (((δ ↑ᴵ e₁) ↑ᴵ e″) ⟪ leaf ((srcI h ↑ᴵ e₁) ↑ᴵ e″) ⟫) ↑ᴵ e‴

    ht : δ ↑ᴵ E′ ≈ᴵ δ₂t
    ht = ≈ᴵ-sym (≈ᴵ-trans (↑ᴵ-trans (δ ↑ᴵ e₁) e‴ e″)
      (↑ᴵ-trans δ e₃ e₁))

    hs : srcI h ↑ᴵ E′ ≈ᴵ δ₂s
    hs = ≈ᴵ-sym (≈ᴵ-trans (↑ᴵ-trans (srcI h ↑ᴵ e₁) e‴ e″)
      (↑ᴵ-trans (srcI h) e₃ e₁))

    var₂ : VarI Φs Φt d w‴ δ₂s δ₂t sL‴
      (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
    var₂ = VarI-≅ d w‴ hs ht (λ Z → refl) (λ Y → refl) aL aR
      (CastHyp.var h E′ eνL′ eν′)

    varF₂ : VarI Φt Φs d w‴ δ₂t δ₂s (flip-SubstEnv∼ sL‴)
      (flip-SubstEnv∼ (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
    varF₂ = VarI-≅ d w‴ ht hs (λ Z → refl) (λ Y → refl) (agree-flip aL)
      (agree-flip aR) (CastHyp.varF h E′ eνL′ eν′)

  hyp₂ : CastHyp Φs Φt d w″ ((δ ↑ᴵ e₁) ↑ᴵ e″) ν ν′
  hyp₂ = record
    { sL = sL₂
    ; σR = (σR h ↑ˢ e₁) ↑ˢ e″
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
    ; starFree = λ Z ne′ eq → starFree h Z ne′
        (ren≡★ (toRenameᵗ (ρL e₁)) (ren≡★ (toRenameᵗ (ρL e″)) eq))
    ; starFreeR = λ Y ne′ eq → starFreeR h Y ne′
        (ren≡★ (toRenameᵗ (ρS e₁)) (ren≡★ (toRenameᵗ (ρS e″)) eq))
    ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
    ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
    }

  -- the left's body cast, read in w″
  castL₂ : ∀ {A : Ty (suc Δ)} {B : Ty Δ} (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
      (Q : Term (ΔL w″))
    → Q ⟨ ⌈ subst∼ (sL hyp₂) (c [ ★/0 ]ᶜ) ⌉ ⟩
      ≡ Q ⟨ ⌈ renameᵐᶜ (ρL e″) (cl★ (sL h) c) ⌉ ⟩
  castL₂ c Q = CastR.castR (sL h) (ρL e″) hτ c Q

  -- a right cast, read in w″
  castR₂ : ∀ {C′ D′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ D′) (Q : Term (storeR w″))
    → Q ⟨ ⌈ subst∼ (sR hyp₂) c′ ⌉ ⟩
      ≡ Q ⟨ ⌈ renameᵐᶜ (ρS e″) (renameᵐᶜ (ρS e₁) (subst∼ (sR h) c′)) ⌉ ⟩
  castR₂ c′ Q =
    trans (sym (castRen (ρS e″) (renSE (ρS e₁) (sR h)) c′ Q))
      (trans (cong (λ c₀ → Q ⟨ c₀ ⟩) (⌈⌉-renameᵐ (ρS e″) _))
        (≅ᶜ-⟨⟩ Q (ren-≅ eS eS (⟨⟩-inj (sym eq₁)))))
    where
    eS = renameEnv∼-preserves (ρS e″) (renameEnv∼ (ρS e₁) (νR h))
    eq₁ : blame ⟨ ⌈ renameᵐᶜ (ρS e₁) (subst∼ (sR h) c′) ⌉ ⟩
      ≡ blame ⟨ ⌈ subst∼ (renSE (ρS e₁) (sR h)) c′ ⌉ ⟩
    eq₁ = trans (cong (λ c₀ → blame ⟨ c₀ ⟩)
        (sym (⌈⌉-renameᵐ (ρS e₁) (subst∼ (sR h) c′))))
      (castRen (ρS e₁) (sR h) c′ blame)

module InstL {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
    (d : Dir) (g n : ℕ) {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′}
    {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (t : Typedᴿ w (substᵗ (δr (srcI h)) C′) Vr)
    (hyp : OnlyCl d g n p₁ w (srcI h) Vl Vr)
    (ne : substᵗ (δl δ) B ≢ ★) (RV : RevL d g both p₁) (SB : SubG d g n p₁)
    -- the right: its term Mr, Vr in the frame fr at the allocation, and
    -- the casts related in the allocation's futures
    {D′ : Ty Δ′} (r : Φt ⊢ B ⊑ D′) {Mr : Term (storeR w)}
    (fr : MFrame (storeR w)) (eqR : mplug fr Vr ≡ Mr)
    (ihK : ∀ {w″} (e″ : w″ ⊒ worldL w) {k} {Ql Qr} → Value Ql → Value Qr
      → 𝒱ᵀ d k (p★ p₁) w″ ((srcI h ↑ᴵ extL w ★) ↑ᴵ e″) Ql Qr
      → ℰ d k r w″ ((δ ↑ᴵ extL w ★) ↑ᴵ e″)
          (Ql ⟨ ⌈ renameᵐᶜ (ρL e″) (cl★ (sL h) c) ⌉ ⟩)
          (mplug (renameMFrame (ρS e″) fr) Qr))
  where

  A₀ : Ty (suc (ΔL w))
  A₀ = substᵗ (extsᵗ (δl δ)) A


  -- the left's instantiation at α, before the reveal
  Il : Term (suc (ΔL w))
  Il = ⇑ᵗᵐ Vl ⦂∀ (bind ★ ▷ᵇ A₀) [ ＇ zero ]

  Ml₁ : Term (suc (ΔL w))
  Ml₁ = Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩ ⟨ ⌈ cl★ (sL h) c ⌉ ⟩

  stepL : Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩ —→[ bind ★ ] Ml₁
  stepL = β-inst ⦃ Anv = substNonVar (extsᵗ (δl δ)) Anv ⦄
    ⦃ z∈A = subst-∈ᵗ zA var-∈ ⦄ vl ne
    (sym (trans (cong ↑⇝_ (⌈⌉-close-inst cI)) (⌈⌉-↑ (cI [ ★/0 ]ᶜ))))
    where
    cI = subst-right-∼ (substᵗ-shift (δl δ) B)
      (subst∼ (inst-SubstEnv∼ (sL h)) c)

  w₁ : World
  w₁ = worldL w

  e₁ : w₁ ⊒ w
  e₁ = extL w ★

  -- X's leaf after the reveal: `★⊑★`, bounded by n ∸ g
  Lt : Leaf (ΔL w) (ΔR w)
  Lt = sem (onlyLeafS d (leafLe g (≤′-refl {n})) (sdesc [] [] core★))

  δtg : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
  δtg = extOnlyI ★ Lt (srcI h) ↑ᴵ e₁

  subI : SubI (singleOˢ (★⊑★ {Φ = Φs})) d (onlyBound d (n ∸ g)) w
    (extOnlyI ★ Lt (srcI h)) (srcI h)
  subI = SubI★ d (leafLe g (≤′-refl {n})) w (srcI h)

  -- the source's leaves are closed under conversions
  fδ : FreshI Φs d (n ∸ g) both w (srcI h) (σR h)
  fgood fδ = goodS h
  fP fδ = freshPS h
  fO fδ = freshOS h
  forc fδ = oracle-all d (n ∸ g)

  typed₁ : Typedᴿ w₁ (substᵗ (δr (srcI h ↑ᴵ e₁)) C′) Vr
  typed₁ = subst (Typedᴿ w₁ _) (renameᵗᵐ-id Vr)
    (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e₁)) (δr δ) C′)
      (Typedᴿ-mono e₁ t))

  -- the stages after the left's step
  module AtS {s} (ls₀ : LStage d s n) where

    s≤n : s ≤ n
    s≤n = LStage-≤ d ls₀

    le_s : s ≤′ n
    le_s = ≤⇒≤′ s≤n

    -- the clause's descriptor: α's values, `★` inside
    c″ : SDesc (ΔL w₁) (ΔR w₁)
    c″ = sdesc (zero ∷ []) [] core★

    oc″ : OnlyS c″
    oc″ = ((λ ()) , (λ ())) , refl

    Ls : Leaf (ΔL w₁) (ΔR w₁)
    Ls = sem (onlyLeafS d (leafLe g le_s) c″)

    δsβ : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
    δsβ = extOnlyI (＇ zero) Ls (srcI h ↑ᴵ e₁)

    hβ : ConvI d (s ∸ g) both w₁ (m-left {Φ = only Φs} {X = zero}) zero
      δsβ δtg (σR h ↑ˢ e₁) (σR h ↑ˢ e₁)
    hβ = ConvI-newO e₁ (new-bind ★) {Ls = Ls} {Lt = Lt} {Tl = ★}
      (∸-mono g s≤n) fδ (onlyLeafS-good d (leafLe g le_s) c″)
      (onlyLeafS-good d (leafLe g (≤′-refl {n})) (sdesc [] [] core★))
      (proj₂ (oracle-all d (n ∸ g)) (leafLe g (≤′-refl {n})) ≤-refl
        (sdesc [] [] core★))
      (SealNewO.sealNewO d (leafLe g le_s) (leafLe g (≤′-refl {n}))
        (∸-mono g s≤n) e₁ [] [] core★ zero {Φ = Φs} {δt = srcI h}
        {σt = σR h} (UpB-∸ d g (LStage-up d ls₀)))

    -- the hypothesis's clause at α
    clause : ℰ d s p₁ w₁ δsβ Il Vr
    clause =
      ℰᵍ-≡
        (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term ★ Vl)
          (annot ★ (δl δ) A))
        (renameᵗᵐ-id Vr)
        (ℰᵍ-map d s w₁
          (λ le′ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le′ le_s) le′ p₁ w″)
          (hyp e₁ le_s c″ oc″))

    -- the reveal of α as `★`
    K₂ : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w₃ (δsβ ↑ᴵ e₃) Ql Qr
      → ℰ d k p₁ w₃ (δtg ↑ᴵ e₃)
          (mplug (renameMFrame (ρL e₃)
            (just (cast 〖 zero , ★ ↑ A₀ 〗♯))) Ql) Qr
    K₂ e₃ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡
        (trans
          (revRen e₃ (m-left {Φ = only Φs} {X = zero}) (sealₛ zero) δsβ δtg
            Ql A)
          (⟨rev⟩-ren (ρL e₃) refl (sealₛ zero) (shift-ty ★ ★)
            (open0 ★ (δl δ) A)))
        refl
        (RV (ConvI-↑ e₃ hβ) (renₛ (ρL e₃) (sealₛ zero))
          (PreM-nothing refl refl) (≤-trans k≤s (slack-∸ s g)) ql qr q)

    inner : ℰ d s p₁ w₁ δtg (Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩) Vr
    inner = ℰ-bind₂ d s p₁ p₁ w₁ {δ₁ = δsβ} {δ₂ = δtg}
      (just (cast 〖 zero , ★ ↑ A₀ 〗♯)) nothing clause K₂

    -- X := ★
    inner★ : ℰ d s (p★ p₁) w₁ (srcI h ↑ᴵ e₁) (Il ⟨ 〖 zero , ★ ↑ A₀ 〗♯ ⟩)
      Vr
    inner★ =
      ℰᵍ-map⁺ d s w₁
        (λ le pos w₂ e₂ V V′ a →
          𝒱≤-cast d ≤′-refl le (p★ p₁) w₂
            (SB ls₀ (SubI-↑ (SubI-↑ subI e₁) e₂) pos (≤′⇒≤ le)
              (𝒱≤-cast d le ≤′-refl p₁ w₂ a)))
        inner

    -- the casts
    coreI : ℰ d s r w₁ (δ ↑ᴵ e₁) Ml₁ (mplug fr Vr)
    coreI =
      ℰ-bind₂ᵀ d s (p★ p₁) r w₁ {δ₁ = srcI h ↑ᴵ e₁} {δ₂ = δ ↑ᴵ e₁}
        (just (cast ⌈ cl★ (sL h) c ⌉)) fr typed₁ inner★
        (λ e″ {k} k≤ {Ql} ql qr q tq →
          ℰᵍ-≡ (cong (λ c₀ → Ql ⟨ c₀ ⟩)
                 (sym (⌈⌉-renameᵐ (ρL e″) (cl★ (sL h) c))))
            refl (ihK e″ ql qr (tq , q)))

  out : ℰ d n r w δ (Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩) Mr
  out = subst (ℰ d n r w δ (Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩)) eqR
    (allocL d r stepL (tagsL w) (okBindL w ★) (λ ls₀ → AtS.coreI ls₀))

-- the body of an `inst` does not cast into a variable
instTgt : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {X}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ＇ X → ⊥
instTgt nv z c with castVar c
instTgt () z c | inj₁ refl
instTgt nv () c | inj₂ (refl , m)

-- so the target, not `★`, is not read as `★`
instB★ : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ} {Θ}
  → NonVar A → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → B ≢ ★
  → (σ : Δ ⇒ˢ Θ) → substᵗ σ B ≡ ★ → ⊥
instB★ {B = ★} nv z c ne σ eq = ne refl
instB★ {B = ＇ X} nv z c ne σ eq = instTgt nv z c
instB★ {B = ‵ ι} nv z c ne σ ()
instB★ {B = B₁ ⇒ B₂} nv z c ne σ ()
instB★ {B = `∀ B₁} nv z c ne σ ()

-- the casts, from the hypothesis at the body closed at `★`, the right
-- unmoved
ihL : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) → CastCaseL (c [ ★/0 ]ᶜ)
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d {Φs Φt : Corr Δ Δ′}
      (p₁ : only Φs ⊢ A ⊑ C′) (r : Φt ⊢ B ⊑ C′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {w″} (e″ : w″ ⊒ worldL w) {k} {Ql Qr} → Value Ql → Value Qr
  → 𝒱ᵀ d k (p★ p₁) w″ ((srcI h ↑ᴵ extL w ★) ↑ᴵ e″) Ql Qr
  → ℰ d k r w″ ((δ ↑ᴵ extL w ★) ↑ᴵ e″)
      (Ql ⟨ ⌈ renameᵐᶜ (ρL e″) (cl★ (sL h) c) ⌉ ⟩)
      (mplug (renameMFrame (ρS e″) nothing) Qr)
ihL c ih d p₁ r w h pC e″ {k} {Ql} ql qr hq =
  ℰᵍ-≡ (HypL.castL₂ d w h e″ c Ql) refl
    (ih d k (p★ p₁) r _ (HypL.hyp₂ d w h e″)
      (PreB-↑ (PreB-↑ pC (extL w ★)) e″) ql qr hq)

-- the clause of the hypothesis, by the right type: into `★` in `≻` it is
-- the guarded one, read with slack 1
caseLInstNo : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) → CastCaseL (c [ ★/0 ]ᶜ)
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (a : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (r : Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → (ne : substᵗ (δl δ) B ≢ ★)
  → ℰ d n r w δ (Vl ⟨ ⌈ cwL (sL h) c ne ⌉ ⟩) Vr
caseLInstNo c ih {C′ = ★} ≺ n a z p₁ r w h pC vl vr (t , i , cl) ne =
  InstL.out c ≺ 0 n p₁ w h vl t cl ne (revL₀ ≺ both p₁) (subG₀ ≺ n p₁) r
    nothing refl (ihL c ih ≺ p₁ r w h pC)
caseLInstNo c ih {C′ = ★} ≻ zero a z p₁ r w h pC vl vr hyp ne =
  ℰ-zero ≻ r w
caseLInstNo c ih {C′ = ★} ≻ (suc k) a z p₁ r w h pC vl vr (t , i , cl)
    ne =
  InstL.out c ≻ 1 (suc k) p₁ w h vl t (allOnlyG→Cl a z p₁ k w cl) ne
    (revL₁ both a p₁) (subG₁ k a z p₁) r nothing refl
    (ihL c ih ≻ p₁ r w h pC)
caseLInstNo c ih {C′ = ＇ Y} d n a z p₁ r w h pC vl vr hyp ne =
  ⊥-elim (nv⊑var p₁ a)
caseLInstNo c ih {C′ = ‵ ι} d n a z p₁ r w h pC vl vr hyp ne =
  ⊥-elim (⊑ι-closed p₁ z)
caseLInstNo c ih {C′ = C₁ ⇒ C₂} d n a z p₁ r w h pC vl vr (t , cl) ne =
  InstL.out c d 0 n p₁ w h vl t (𝒱→only d n a z p₁ (λ ()) w cl) ne
    (revL₀ d both p₁) (subG₀ d n p₁) r nothing refl
    (ihL c ih d p₁ r w h pC)
caseLInstNo c ih {C′ = `∀ C₁} d n a z p₁ r w h pC vl vr (t , cl) ne =
  InstL.out c d 0 n p₁ w h vl t (𝒱→only d n a z p₁ (λ ()) w cl) ne
    (revL₀ d both p₁) (subG₀ d n p₁) r nothing refl
    (ihL c ih d p₁ r w h pC)

-- case 4: a left `inst` alone, from a source `∀⊑` (X left-only)
caseLInst : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ zA : zero ∈ᵗ A ⦄
    (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B) (B≢★ : B ≢ ★) → CastCaseL (c [ ★/0 ]ᶜ)
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (a : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (r : Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ a z p₁) w (srcI h) Vl Vr
  → ℰ d n r w δ (Vl ⟨ ⌈ subst∼ (sL h) ((inst c) B≢★) ⌉ ⟩) Vr
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    with substᵗ (δl δ) B ≟Ty ★
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | yes eq = ⊥-elim (instB★ a z c B≢★ (δl δ) eq)
caseLInst {B = B} c B≢★ ih d n a z p₁ r w {δ} h pC vl vr hyp
    | no ne = caseLInstNo c ih d n a z p₁ r w h pC vl vr hyp ne
