module proof.LR.CaseGen where

-- File Charter:
--   * The rows of a left `gen` against a right cast other than `gen`
--     against `gen` into `∀⊑∀` (`proof.LR.CaseGenGen`):
--       - a right value cast (`↦`, `∀ᶜ`, `gen`) into a target `∀⊑`
--         (`caseGenVal`).  Example: left `gen ((X!) ↦ (？X)) : ★→★ ∼
--         ∀X.X→X`, right `id ★ ↦ id ★`, from `★→★ ⊑ ★→★` to
--         `∀X.X→X ⊑ ★→★`.  Both sides are values; at a clause of the
--         target's left-only clause (new left name α, tagged by its own
--         leaf as in `CaseLGen`) the left takes `β-ν•` and the right
--         does not move; the induction hypothesis relates the left's
--         body cast, under `CaseLGen.hypGen`, against the whole right
--         cast (`MainGV`).
--       - a right `inst` (`ν̅`) into a target `∀⊑` (`caseGenInstO`), as
--         `proof.LR.CaseBAllInst`'s `∀instOnlyO`: the right runs to a
--         value (allocating on the way); at a clause the left takes
--         `β-ν•` and the right's run is replayed from its cast-time term
--         `Vr ⟨ ν̅ … ⟩` over w's store (`Case6.clauseFrom`), where
--         `MainGV`'s core applies with g the whole `inst`.  The tag is
--         the new name's own leaf (`tG`), as in `caseGenVal`.  Example:
--         left `gen (∀ᶜ (id Z ↦ ？X))` on `∀Z.Z→★`, right
--         `inst (？Y ↦ id ★)` on `∀Y.Y→★`, from `∀Z.Z→★ ⊑ ∀Y.Y→★` to
--         `∀X.∀Z.Z→X ⊑ ★→★`.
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
open import proof.LR.Case6 using (clauseFrom; rstage≤)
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

------------------------------------------------------------------------
-- Case 5 against a right `inst`: replayed
------------------------------------------------------------------------

module InstO {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) (ec : Eager c) (ni : NotInst c)
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′}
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
  where

  g = (inst c₁′) B≢★

  open MainGV c A≢★ g ih d p r₁ w h preC preA vl vr (proj₁ hyp)
    using (cG; Ll; Rr; module Clause)

  -- a clause of the target's left-only clause, at the arrival of the
  -- right's run
  module AtClause {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (run : Rr —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₁} (st : Steps (pre w) χs p₁ ρ₁)
      {w′₀} (e₀ : w′₀ ⊒ arrW w st) (nw : NewOnly w′₀)
    where

    E : w′₀ ⊒ w
    E = ⊒-trans e₀ (arrE w st)

    -- the replay world over w's store, a future of w
    R₀ : World
    R₀ = replayW w′₀ (replayPre E) (ΣR w)

    E₀ : R₀ ⊒ w
    E₀ = replay-⊒ E

    -- the new left name at R₀ (R₀ and w′₀ have the same scopes)
    nw₀ : NewOnly R₀
    nw₀ = newOnly (entryᴼ nw) (only-ok nw)

    ρE : ρL E₀ ≡ ρL e₀
    ρE = ∘↪-idʳ (ρL e₀)

    δg : Interp (suc Δ) Δ′ (suc (ΔL w′₀)) (ΔR w′₀)
    δg = extOnlyI (＇ zero) (entryᴼ nw) (((δ ↑ᴵ arrE w st) ↑ᴵ e₀) ↑ᴼ nw)

    Vl₀ : Term (ΔL w′₀)
    Vl₀ = renameᵗᵐ (ρL E₀) Vl

    -- the left after its step `β-ν•`: the body cast at R₀
    Ml₁ : Term (suc (ΔL w′₀))
    Ml₁ = ⇑ᵗᵐ Vl₀
      ⟨ ⌈ subst∼ (gen-SubstEnv∼ (renSE (ρL E₀) (sL h))) c ⌉ˢ
          (keepˢ (renameˢ (ρL E₀) (eL h))) ⟩

    stepL : renameᵗᵐ (ρL e₀) Ll • —→ Ml₁
    stepL =
      subst (λ π → renameᵗᵐ π Ll • —→ Ml₁) ρE
        (subst (λ M → M • —→ Ml₁)
          (sym (castRen (ρL E₀) (sL h) (eL h) cG Vl₀))
          (stepG c A≢★ (renSE (ρL E₀) (sL h)) (renameˢ (ρL E₀) (eL h))
            (renameᵗᵐ-preserves-Value (ρL E₀) vl)))

    -- at the replay world: `MainGV`'s core (the hypothesis at the body
    -- c against the whole right `inst`), the right at its cast-time
    -- term; the tag is the new name's own leaf (`tG`)
    core : ∀ {s} → s ≤ n → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
      ℰ d s r₁ (replayW (onlyW w′₀ nw t) (replayPre E) (ΣR w)) δg Ml₁ Rr
    core {s} s≤n =
      MC.t ,
      ℰ-world d s r₁ (λ { zero → refl ; (suc X) → refl })
        (ℰ-resp d s r₁ _
          (≈ᴵ-trans (δB≈ MC.h′ nw₀ MC.t)
            (extOnlyI-resp
              (↑ᴼ-resp (≈ᴵ-sym (↑ᴵ-trans δ e₀ (arrE w st))) nw)))
          (ℰᵍ-≡ refl
            (trans (sym (castRen (ρS E₀) (sR h) (eR h) g
                          (renameᵗᵐ (ρS E₀) Vr)))
              (renameᵗᵐ-id Rr))
            (MC.K ≤-refl)))
      where
      module MC = Clause (proj₂ hyp) E₀ (≤⇒≤′ s≤n) nw₀

    -- the clause, from the replay
    clause : ∀ {m} → RunB d K m n → ∀ {n′} (le : n′ ≤′ m)
      → Σ[ t ∈ Tag (suc (ΔL w′₀)) (ΔR w′₀) ]
          ℰᵍ d n′ (onlyW w′₀ nw t)
            (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″ (δg ↑ᴵ e′))
            (renameᵗᵐ (ρL e₀) Ll •) (renameᵗᵐ (ρS e₀) U)
    clause bb le
        with clauseFrom d r₁ (arrE w st) e₀ nw δg stepL run vU (ΣR⊒ e₀)
               (λ rs → core (rstage≤ d rs (≤′⇒≤ le) bb ≤-refl))
    clause bb le | t , r =
      t , ℰᵍ-map d _ _
            (λ le′ w″ e′ V V′ a → 𝒱≤-cast d le′ (≤′-trans le′ le) r₁ w″ a)
            r

  -- the right runs to a value; the left is one
  fromRun : ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
    → Rr —→^ K [ χs ] U → Value U
    → ℰ d n (∀⊑ b z r₁) w δ Ll Rr
  fromRun run vU =
    ℰ-runR d (∀⊑ b z r₁) w (genValueL c A≢★ ec ni (sL h) (eL h) vl) run vU
      (λ st {m} bb → only→𝒱 d m b z r₁ B≢★ (arrW w st)
        (λ {w′₀} e₀ {n′} le nw → AtClause.clause run vU st e₀ nw bb le))

  -- the row: the right's cast is an `inst` (`subst∼-inst`), and it
  -- reaches a value (`inst-cast-value`)
  row : ΣR w ⊢♯ ⌈ subst∼ (sR h) g ⌉ˢ (eR h)
    → ℰ d n (∀⊑ b z r₁) w δ Ll Rr
  row val with subst∼-inst (sR h) c₁′ B≢★
  row val | ne , eq
      with inst-cast-value ⦃ substNonVar (extsᵗ (σR h)) Anv′ ⦄
             ⦃ subst-∈ᵗ z′ var-∈ ⦄ vr (pre-typed preC (proj₁ hyp))
             (subst (λ cc → ΣR w ⊢♯ ⌈ cc ⌉ˢ (eR h)) eq val)
  row val | ne , eq | K , Θ′ , χs , U , run , vU =
    fromRun (subst (λ cc → Vr ⟨ ⌈ cc ⌉ˢ (eR h) ⟩ —→^ K [ χs ] U) (sym eq)
      run) vU

-- case 5 against a right `inst` (target `∀⊑`): the right runs to a value
-- first; each clause replays its run from the cast-time term, the
-- induction hypothesis at the body c against the whole `inst c₁′`
caseGenInstO : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → Eager c → NotInst c
  → ∀ {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} ⦃ Anv′ : NonVar C₁′ ⦄
      ⦃ z′ : zero ∈ᵗ C₁′ ⦄ (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
  → CastCase c ((inst c₁′) B≢★)
  → ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′) (b : NonVar B)
      (z : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ B′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C₁′) → PreB w (δr δ) (σR h) B′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ΣR w ⊢♯ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ˢ (eR h)
  → ℰ d n (∀⊑ b z r₁) w δ (castˢ (eL h) (subst∼ (sL h) ((gen c) A≢★)) Vl)
      (castˢ (eR h) (subst∼ (sR h) ((inst c₁′) B≢★)) Vr)
caseGenInstO c A≢★ ec ni c₁′ B≢★ ih d n p b z r₁ w h pC pA vl vr hyp val =
  InstO.row c A≢★ ec ni c₁′ B≢★ ih d n p b z r₁ w h pC pA vl vr hyp val
