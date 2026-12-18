module proof.LR.CaseGen where

-- File Charter:
--   * The rows of a left `gen` against a right cast other than `gen`
--     against `gen` into `∀⊑∀` (`proof.LR.CaseGenGen`) and `inst`
--     (`proof.LR.RightInst`):
--       - a right value cast (`↦`, `∀ᶜ`, `gen`) into a target `∀⊑`
--         (`caseGenVal`).  Example: left `gen ((X!) ↦ (？X)) : ★→★ ∼
--         ∀X.X→X`, right `id ★ ↦ id ★`, from `★→★ ⊑ ★→★` to
--         `∀X.X→X ⊑ ★→★`.  Both sides are values; at a clause of the
--         target's left-only clause (new left name α, tagged by its own
--         leaf as in `CaseLGen`) the left takes `β-ν•` and the right
--         does not move; the induction hypothesis relates the left's
--         body cast, under `CaseLGen.hypGen`, against the whole right
--         cast (`MainGV`).
--       - impossible: a right `∀ᶜ` into `∀⊑∀` (`genAllPairR`, by
--         positions), a right ground variable or `ι` (`genShape`).
--   * `genShape`, `projShape`: a `gen` keeps the shape, so a right
--     injection's or projection's ground has the left's target shape.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤′⇒≤; ≤⇒≤′)
open import Data.Product using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import Coercion using (SealEnv; ⌈_⌉ˢ; keepˢ; _⊢♯_)
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; ⇑ᵗᵐ)
open import Reduction using (_—→_; StoreChanges)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.TypeSafety.InstValue using (inst-cast-value)
open import proof.LR.EagerCast using (Eager; NotInst)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Relation
open import proof.LR.WorldProps using (onlyW⊒; ⊒-trans; ∘↪-idʳ)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰᵍ-map; ℰ-resp; 𝒱-resp;
  Typedᴿ-≡; ≈ᴵ-trans; ≈ᴵ-sym; ↑ᴵ-trans; ↑ᴼ-resp; extOnlyI-resp)
open import proof.LR.Monotone using (𝒱-mono; 𝒱-down; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; Typedᴿ-mono)
open import proof.LR.IdentityCast using (fromℰ; ℰ-stepL≤)
open import proof.LR.SubstLemma using (to; 𝒱-ren; 𝒱-substR; RenI; rl≡;
  rr≡; rleaf)
open import proof.LR.ConvLemma using (PreB; PreB-↑; pre-typed)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; srcI; castˢ; CastHyp-↑; only→𝒱; renSE; renameˢ; ℰ-runR; RunB;
  arrW; arrE)
open import proof.LR.CastCases using (subst∼-inst)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.LemmaL using (ℰ-world)
open import proof.LR.Case7Body using (δT; δS; δB; δB≈; srcOnly≈;
  PreB-only; Typedᴿ-only)
open import proof.LR.CaseLGen using (genValueL; stepG; tG; hypGen)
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
-- Case 5 against a right value cast
------------------------------------------------------------------------

module MainGV {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C′ T′ : Ty Δ′} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (g : ν′ ⊢ C′ ∼ T′)
    (ih : CastCase c g) (d : Dir) {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′)
    (r₁ : only Φt ⊢ B ⊑ T′) (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    (preA : PreB w (δr δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (tyR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  cG = (gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) cG) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) g) Vr

  module Clause {n} (a : 𝒱 d n p w (srcI h) Vl Vr) {w′} (e : w′ ⊒ w)
      {n′} (le : n′ ≤′ n) (nw : NewOnly w′) where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vl′ = renameᵗᵐ-preserves-Value (ρL e) vl
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
    t = tG w′ nw
    W₀ = onlyW w′ nw t
    h₂ = hypGen h′ nw

    RI : RenI (wk-onlyᴿ {Ψ = Φs}) (srcI h′ ↑ᴼ nw) (δS h′ nw t)
    rl≡ RI X = refl
    rr≡ RI Y = refl
    rleaf RI X = refl

    -- the source, weakened past the new name
    src : ∀ {s} → s ≤ n′
      → 𝒱 d s (wk-onlyᵖ p) W₀ (srcI h₂) (⇑ᵗᵐ Vl′) Vr′
    src {s} s≤ =
      𝒱-resp d s (wk-onlyᵖ p) W₀ (srcOnly≈ h′ nw t)
        (to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) W₀)
          (to (𝒱-ren d s wk-onlyᴿ p W₀ RI)
            (subst (𝒱 d s p W₀ (srcI h′ ↑ᴼ nw) (⇑ᵗᵐ Vl′))
              (renameᵗᵐ-id Vr′)
              (𝒱-mono d s p (onlyW⊒ w′ nw t)
                (𝒱-mono d s p e
                  (𝒱-down d (≤-trans s≤ (≤′⇒≤ le)) p w a))))))

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ nw t {B = C′}
      (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
        (Typedᴿ-mono e tyR))

    K : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δB h′ nw t)
          (castˢ (eL h₂) (subst∼ (sL h₂) c) (⇑ᵗᵐ Vl′))
          (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    K {s} s≤ =
      ih d s (wk-onlyᵖ p) r₁ W₀ h₂
        (PreB-only h′ nw t (PreB-↑ preC e))
        (PreB-only h′ nw t (PreB-↑ preA e))
        (renameᵗᵐ-preserves-Value wk↪ᵗ vl′) vr′ (typedH , src s≤)

    body : ℰ d n′ r₁ W₀ (δT h′ nw t)
      (castˢ (eL h′) (subst∼ (sL h′) cG) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) g) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (stepG c A≢★ (sL h′) (eL h′) vl′)
        (λ s≤ → ℰ-resp d _ r₁ W₀ (δB≈ h′ nw t) (K s≤))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (onlyW w′ nw t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extOnlyI (＇ zero) (entryᴼ nw) ((δ ↑ᴵ e) ↑ᴼ nw) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) cG Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) g Vr′))
      (fromℰ d le r₁ W₀ body)

-- case 5 against a right value cast (`↦`, `∀ᶜ`, `gen`): the induction
-- hypothesis at the body against the whole right cast
caseGenVal : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → ∀ {C′ T′ : Ty Δ′} (g : ν′ ⊢ C′ ∼ T′) → T′ ≢ ★ → CastCase c g
  → (∀ {Θ} {νR νC : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
       (e : SealEnv νR νC) {V : Term Θ}
       → Value V → Value (castˢ e (subst∼ s g) V))
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (b : NonVar B)
      (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) T′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) g) Vr)
caseGenVal c A≢★ ec ni g T≢★ ih gv d n p b z r₁ w h pC pA vl vr
    (ty , a) =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl)
    (gv (sR h) (eR h) vr)
    (only→𝒱 d n b z r₁ T≢★ w (λ e le nw →
      MainGV.Clause.out c A≢★ g ih d p r₁ w h pC pA vl vr ty a e le nw))
