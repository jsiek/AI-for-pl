module proof.LR.CaseBAllInst where

-- File Charter:
--   * A left `∀ᶜ c₁` against a right `inst c₁′`, X left-only in the
--     source and the target (`∀⊑` to `∀⊑`; notes/logrel-dgg.md, "The
--     cast lemma: the case table", `∀instOnly`).  Example: left
--     `∀ᶜ (∀ᶜ (id Z ↦ id X))` on `∀X.∀Z.Z→X`, right `inst (？Y ↦ id ★)`
--     on `∀Y.Y→★`.
--   * Case 6's skeleton: the left is a value; the right runs to a value
--     U (`inst-cast-value`), allocating; at a clause of the target's
--     left-only clause the left takes `β-∀`, and the right's run is
--     replayed at the replay world (`stepReplayB`).  At the replay world
--     the right is its cast-time term `Vr ⟨ inst … ⟩`, so case 7's
--     `MainO` core applies there as for a value cast: the hypothesis's
--     left-only clause at the same descriptor, then the induction
--     hypothesis at `c₁` against the whole `inst c₁′`.
--   * The new variable's leaf bound at the replay (`bnd`): in `≺` one
--     above the replay's stage, as in case 6; in `≻` the replay's stage
--     itself.  Case 6 has a right allocation counted before its replay
--     (`AllocB`), which pays for the extra stage; here the allocation is
--     inside the replayed run, and `MainO` reads the hypothesis's clause
--     only up to the bound, so the bound is the stage.  The leaf is read
--     back at the clause's bound by the substitution lemma (`lowB`).

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _≤′_; ≤′-refl;
  s≤s)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; ≤-trans; ≤-refl;
  n≤1+n; +-monoʳ-≤; m≤n+m)
open import Data.Fin using (zero)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Types
open import Consistency
open import Coercion using (⌈_⌉)
open import CastTerms using (Term; Value; _⟨_⟩; _⦂∀_[_]; _《_》; all;
  renameᵗᵐ)
open import Reduction using (_—→_; StoreChanges; applyStores)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_)
open import proof.LR.Relation
open import proof.TermRename using (renameᵗᵐ-∘; renameᵗᵐ-id)
open import proof.TypeSafety.InstValue using (inst-cast-value)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (ℰ-resp; ℰᵍ-≡; extOnlyI-resp; _≈ᴵ_;
  ≈ᴵ-sym; ↑ᴵ-trans; δl≡; exts-cong)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  onlyLeafS-good; onlyLeafS-≈; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-stepL)
open import proof.LR.SubstLemma using (to; SubI-↑; 𝒱-subst; ℰᵍ-map⁺)
open import proof.LR.PrecisionSubst using (substᵖ)
open import proof.LR.ConvLemma using (PreB; pre-typed)
open import proof.LR.ConvMain using (allOnly-from)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒;
  release-coh; ℰ-replay≻ᵛ)
open import proof.LR.CastLemma using (CastCase; CastHyp; sR; σR;
  srcI; good; only→𝒱; ℰ-runR; RunB; RStage; r≺; r≻; arrW; arrE;
  ℰ-stepReplay; SubI-lower; idOnlyˢ; 𝒱-at)
open import proof.LR.CastCases using (subst∼-inst)
open import proof.LR.Case7 using (module MainO)

------------------------------------------------------------------------
-- The replay with the new leaf bounded at the replay's stage in `≻`
------------------------------------------------------------------------

bnd : Dir → ℕ → ℕ
bnd ≺ s = suc s
bnd ≻ s = s

-- the bound is at most the hypothesis's stage, and at least the
-- replay's
bnd≤ : ∀ d {K n′ m n s} → RStage d K n′ s → n′ ≤ m → RunB d K m n
  → bnd d s ≤′ n
bnd≤ ≺ r≺ le b = ≤⇒≤′ (≤-trans le b)
bnd≤ ≻ {K} r≻ le b = ≤⇒≤′ (≤-trans (+-monoʳ-≤ K le) b)

bnd≥ : ∀ d {K n′ s} → RStage d K n′ s → s ≤ bnd d s
bnd≥ ≺ r≺ = n≤1+n _
bnd≥ ≻ r≻ = ≤-refl

-- the leaf at the replay's bound read back at the clause's
lowB : ∀ d {k₀ n′ s} → RStage d k₀ n′ s
  → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (q : only Φ ⊢ A ⊑ B) {w : World}
    (T : Ty (ΔL w)) (c : SDesc (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {w″} (e″ : w″ ⊒ w) {m}
  → 0 < m → m ≤ n′ → ∀ {V V′}
  → 𝒱 d m q w″
      (extOnlyI T (sem (onlyLeafS d (≤′-refl {bnd d s}) c)) δ ↑ᴵ e″) V V′
  → 𝒱 d m q w″
      (extOnlyI T (sem (onlyLeafS d (≤′-refl {n′}) c)) δ ↑ᴵ e″) V V′
lowB ≺ r≺ q T c δ e″ pos le r = r
lowB ≻ {k₀} {n′} r≻ {A = A} {B} q {w} T c δ {w″} e″ {m} pos le r =
  𝒱-at ≻ m (substᵗ-id A) (substᵗ-id B) (substᵖ idOnlyˢ q) q w″
    (to (𝒱-subst ≻ m idOnlyˢ q w″
          (SubI-↑ (SubI-lower {w = w} T c δ (m≤n+m n′ k₀)) e″)
          pos (s≤s le))
      r)

-- `ℰ-stepReplay` with the replay's leaf at `bnd`
stepReplayB : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {w₁ w₂ w′ : World} (e₂ : w₂ ⊒ w₁) (e : w′ ⊒ w₂)
    (δᵇ : ℕ → Interp Δ Δ′ (ΔL w′) (ΔR w′)) {Ml Ml₁ : Term (ΔL w′)}
    {Mr₁ : Term (storeR w₁)} {k₀}
    {χs₀ : StoreChanges (storeR w₁) (storeR w₂)} {W : Term (storeR w₂)}
  → (∀ b → GoodI (δᵇ b)) → Ml —→ Ml₁ → Mr₁ —→^ k₀ [ χs₀ ] W → Value W
  → StoreRen (ρS e) (applyStores χs₀ (ΣR w₁)) (ΣR w′)
  → (∀ {s} → RStage d k₀ n′ s → ∀ {w″} (e″ : w″ ⊒ w′) {m} → 0 < m
       → m ≤ n′ → ∀ {V V′} → 𝒱 d m q w″ (δᵇ (bnd d s) ↑ᴵ e″) V V′
       → 𝒱 d m q w″ (δᵇ n′ ↑ᴵ e″) V V′)
  → (∀ {s} → RStage d k₀ n′ s
       → ℰ d s q (replayW w′ (replayPre (⊒-trans e e₂)) (ΣR w₁))
           (δᵇ (bnd d s)) Ml₁ Mr₁)
  → ℰ d n′ q w′ (δᵇ n′) Ml (renameᵗᵐ (ρS e) W)
stepReplayB ≺ q e₂ e δᵇ g sl r v hR low k =
  ℰ-stepReplay ≺ q e₂ e δᵇ g sl r v hR low k
stepReplayB ≻ {n′} q {w′ = w′} e₂ e δᵇ {k₀ = k₀} g sl r v hR low k =
  ℰ-stepL ≻ n′ q _ sl
    (ℰᵍ-map⁺ ≻ n′ w′
      (λ le pos w″ e″ V V′ a →
        𝒱≤-cast ≻ ≤′-refl le q w″
          (low r≻ e″ pos (≤′⇒≤ le) {V} {V′}
            (𝒱≤-cast ≻ le ≤′-refl q w″ a)))
      (ℰ-replay≻ᵛ (replayPre (⊒-trans e e₂)) (replayPre e) (ρS e) q
        (release-coh e (replayPre e)) hR (g (k₀ + n′)) r v (k r≻)))

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

module _ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCase c₁ ((inst c₁′) B≢★))
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Cnv : NonVar C₁) (z : zero ∈ᵗ C₁) (q : only Φs ⊢ C₁ ⊑ `∀ C₁′)
    (Bnv : NonVar A₁) (zB : zero ∈ᵗ A₁) (r₁ : only Φt ⊢ A₁ ⊑ B′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′)) (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Cnv z q) w (srcI h) Vl Vr)
  where

  open MainO c₁ ((inst c₁′) B≢★) (λ ()) B≢★ ih d n Cnv z q Bnv zB r₁ w h
    preC preA vl vr hyp using (cl₁; cr; module Clause)

  -- a clause of the target's left-only clause, at the arrival of the
  -- right's run
  module AtClause {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (run : Vr ⟨ ⌈ cr ⌉ ⟩ —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ} (st : Steps (pre w) χs p₁ ρ)
      {m} (b : RunB d K m n) {w′} (e : w′ ⊒ arrW w st) {n′} (le : n′ ≤ m)
      (c : SDesc (ΔL w′) (ΔR w′)) (oc : OnlyS c)
    where

    E : w′ ⊒ w
    E = ⊒-trans e (arrE w st)

    -- the replay world is a future of w with w's store
    R : replayW w′ (replayPre E) (ΣR w) ⊒ w
    R = replay-⊒ E

    T : Ty (ΔL w′)
    T = leftTyS c

    δ₀ : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δ₀ = (δ ↑ᴵ arrE w st) ↑ᴵ e

    δᵇ : ℕ → Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δᵇ k = extOnlyI T (sem (onlyLeafS d (≤′-refl {k}) c)) δ₀

    g : ∀ b′ → GoodI (δᵇ b′)
    g b′ = GoodI-extOnlyI {T = T} {δ = δ₀} (onlyLeafS-good d (≤′-refl {b′}) c)
      (GoodI-↑ {δ = δ ↑ᴵ arrE w st}
        (GoodI-↑ {δ = δ} (good h) (arrE w st)) e)

    -- the replay world's interpretation is the clause's
    δR≈ : δ ↑ᴵ R ≈ᴵ δ₀
    δR≈ = ≈ᴵ-sym (↑ᴵ-trans δ e (arrE w st))

    module C₀ = Clause R (≤′-refl {n}) c oc

    -- the left's `β-∀`, as `MainO` takes it at R
    stepL : renameᵗᵐ (ρL e) (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
        ⦂∀ substᵗ (extsᵗ (δl δ₀)) A₁ [ T ]
      —→ C₀.Ml₁
    stepL = subst (λ M → M —→ C₀.Ml₁) eqM C₀.stepL
      where
      eqM : renameᵗᵐ (ρL R) (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
          ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ R))) A₁ [ T ]
        ≡ renameᵗᵐ (ρL e) (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
          ⦂∀ substᵗ (extsᵗ (δl δ₀)) A₁ [ T ]
      eqM = cong₂ (λ M C → M ⦂∀ C [ T ])
        (trans (sym (renameᵗᵐ-∘ (ρL e) id↪ᵗ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)))
          (cong (renameᵗᵐ (ρL e)) (renameᵗᵐ-id (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩))))
        (substᵗ-cong A₁ (exts-cong (δl≡ δR≈)))

    -- at the replay world: `MainO`'s core, the right at its cast-time
    -- term
    coreR : ∀ {s} → RStage d K n′ s
      → ℰ d s r₁ (replayW w′ (replayPre E) (ΣR w)) (δᵇ (bnd d s)) C₀.Ml₁
          (Vr ⟨ ⌈ cr ⌉ ⟩)
    coreR rs =
      ℰᵍ-≡ refl (renameᵗᵐ-id (Vr ⟨ ⌈ cr ⌉ ⟩))
        (ℰ-resp d _ r₁ _
          (extOnlyI-resp (onlyLeafS-≈ d (bnd≤ d rs le b) ≤′-refl c) δR≈)
          (Clause.coreO R (bnd≤ d rs le b) c oc (bnd≥ d rs)))

    clause : ℰ d n′ r₁ w′ (δᵇ n′)
      (renameᵗᵐ (ρL e) (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
        ⦂∀ substᵗ (extsᵗ (δl δ₀)) A₁ [ T ])
      (renameᵗᵐ (ρS e) U)
    clause =
      stepReplayB d r₁ (arrE w st) e δᵇ g stepL run vU (ΣR⊒ e)
        (λ rs e″ pos le′ → lowB d rs r₁ T c δ₀ e″ pos le′) coreR

  -- the right runs to a value; the left is one
  fromRun : ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
    → Vr ⟨ ⌈ cr ⌉ ⟩ —→^ K [ χs ] U → Value U
    → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  fromRun run vU =
    ℰ-runR d (∀⊑ Bnv zB r₁) w (vl 《 all 》) run vU
      (λ st {m} b →
        only→𝒱 d m Bnv zB r₁ B≢★ _
          (allOnly-from d m r₁ _
            (λ e le c oc → AtClause.clause run vU st b e le c oc)))

  ∀instOnlyO : ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  ∀instOnlyO with subst∼-inst (sR h) c₁′ B≢★
  ∀instOnlyO | ne , eq
      with inst-cast-value ⦃ substNonVar (extsᵗ (σR h)) Anv′ ⦄
        ⦃ subst-∈ᵗ z′ var-∈ ⦄
        (subst-right-∼ (substᵗ-shift (σR h) B′)
          (subst∼ (inst-SubstEnv∼ (sR h)) c₁′))
        ne vr (pre-typed preC (proj₁ hyp))
  ∀instOnlyO | ne , eq | K , Θ′ , χs , U , run , vU =
    fromRun (subst (λ cc → Vr ⟨ ⌈ cc ⌉ ⟩ —→^ K [ χs ] U) (sym eq) run) vU
