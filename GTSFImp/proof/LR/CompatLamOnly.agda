module proof.LR.CompatLamOnly where

-- File Charter:
--   * The compatibility lemma for the left-only `Λ⊑` of
--     `proof.LR.CastPrecision` (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas").  The right term need not be a value, so
--     the proof follows `caseGenInstO` (`proof.LR.CaseGen`):
--       - the core (`Core.out`): at a future and a descriptor
--         `sdesc Xs Ys c₀`, the left takes `β-Λ` (`allocL`), allocating
--         β := T with tag `(nothing , seals β Xs Ys c₀)`; `LamOnly`
--         reveals β; inside, the premise's judgment at the body, with
--         β's leaf its store entry (`FundI-only`), against the right
--         term unchanged;
--       - the right's run: the core at the reflexive extension relates a
--         value (the left body) to the right term, so the right runs to
--         a value U (`ℰ ≺ 1`), or in `≻` runs out or arrives;
--       - the clauses at the arrival (`ℰ-runR`): at each clause the run
--         is replayed at the replay world, where the right is its
--         original term and the core applies (`replay0`).
--   * Into `★`: in `≺` the clause also says that U is injected at the
--     body's ground (`injOf p U`, from the core's arrival, `injSame`);
--     in `≻` the arrival is read by `G`, the guarded clause with slack 1
--     (`Cl→allOnlyG`), whose replayed leaf is read back one stage down
--     by `Gᵇ-subst` (`lowG`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _≤′_;
  ≤′-refl) renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤⇒≤′;
  ≤′⇒≤; m≤n+m∸n; ∸-monoˡ-≤; +-cancelˡ-≤; +-identityʳ; m≤m+n)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Types
open import TyStore using (TyStore; store-lift)
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; wk↪ᵗ; id↪ᵗ)
open import Conversion using (〖_,_↑_〗)
open import CastTerms using (Term; Value; Λ_; _⦂∀_[_]; _↑_; ⇑ᵗᵐ;
  renameᵗᵐ; liftˢ; blame; _⊢_⦂_; ⟨_,_,_⟩)
import CastTerms as CT
open import Reduction using (_—→[_]_; β-Λ; bind; []; _∷_; StoreChanges;
  _—↠[_]_; ↠-refl; ↠-step; applyStores)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TermRename using (renameᵗᵐ-id; renameᵗᵐ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.Reduction.Determinism using (value-run-stops;
  notValue-blame)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (_—→^_[_]_; none; more; Runs; embedᶜˢ)
open import proof.LR.Semantic
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; substᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  onlyLeafS-good; onlyLeafS-≈; 𝒱-mono; 𝒱-down; 𝒱≤-cast)
open import proof.LR.InterpProps using (_≈ᴵ_; ℰᵍ-≡; ℰ-resp; extOnlyI-resp;
  ≈ˡ-refl; ≈ᴵ-sym; ≈ᴵ-refl; ↑ᴵ-trans; ↑ᴵ-resp; δl≡; exts-cong; 𝒱-resp;
  Typedᴿ-≡)
open import proof.LR.Expression using (ℰ-value; tickR)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (both; FreshI; leafLe; OnlyCl;
  shift-term; embed-var)
open import proof.LR.ConvMain using (allOnly-from; OnlyCl-from;
  Cl→allOnlyG; Gᵇ⇔𝒱)
open import proof.LR.ConvLambda using (StoreI; σI; FreshI-store; RevL;
  revL₀; revL₁; tagsLE; okBindLE; module LamOnly)
open import proof.LR.SubstLemma using (to; from; 𝒱-ren; RenI; rl≡; rr≡;
  rleaf; 𝒱-substR; SubI-↑; Gᵇ-subst)
open import proof.LR.CastLemma using (only→𝒱; ℰ-runR; RunB; arrW; arrE;
  SubI-lower; idOnlyˢ; 𝒱-at)
open import proof.LR.CaseLInst using (allocL; LStage-≤)
open import proof.LR.CaseLGen using (injSame)
open import proof.LR.CaseGen using (stg; stg≤; replay0; lowStg)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒)
open import proof.LR.CompatSubst using (close-ren; close-Λ)
open import proof.LR.CompatBase
open import proof.LR.CompatLam using (storeIF)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

rightCtx-only : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
  → LiftOnly γ γ′ → rightCtx γ′ ≡ rightCtx γ
rightCtx-only lo-[] = refl
rightCtx-only (lo-∷ lo) = cong (_ ∷_) (rightCtx-only lo)

liftOnly-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
  → LiftOnly γ γ′ → ∀ {x A′ B′ q′} → γ′ ∋ᵖ x ⦂ ⟪ A′ , B′ , q′ ⟫
  → Σ[ A ∈ Ty Δ ] Σ[ q ∈ Φ ⊢ A ⊑ B′ ]
      (γ ∋ᵖ x ⦂ ⟪ A , B′ , q ⟫ × A′ ≡ ⇑ᵗ A)
liftOnly-∋ (lo-∷ {A = A} {p = p} lo) Zᵖ = A , p , Zᵖ , refl
liftOnly-∋ (lo-∷ lo) (Sᵖ x∈) with liftOnly-∋ lo x∈
liftOnly-∋ (lo-∷ lo) (Sᵖ x∈) | A , q , y∈ , eA = A , q , Sᵖ y∈ , eA

-- a counted run from a run
↠→^ : ∀ {Θ Θ′} {M : Term Θ} {χs : StoreChanges Θ Θ′} {N : Term Θ′}
  → M —↠[ χs ] N → Σ[ k ∈ ℕ ] (M —→^ k [ χs ] N)
↠→^ ↠-refl = zeroℕ , none
↠→^ (↠-step s r) with ↠→^ r
↠→^ (↠-step s r) | k , r′ = sucℕ k , more s r′

-- a value does not run to blame
noBlame : ∀ {Θ Θ′ k} {M : Term Θ} {χs : StoreChanges Θ Θ′}
  → Value M → M —→^ k [ χs ] blame → ⊥
noBlame v none = notValue-blame v
noBlame v (more s ss) with value-run-stops none v (more s ss)
noBlame v (more s ss) | ()

-- `Gᵇ` along an equation of the left type
Gᵇ-at : ∀ d n {Δ Δ′} {Ψ : Corr Δ Δ′} {A₁ A₂} → A₁ ≡ A₂
  → (s₁ : Ψ ⊢ A₁ ⊑ ★) (s₂ : Ψ ⊢ A₂ ⊑ ★) → ∀ w
  → ∀ {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ d n s₁ w δ V V′ → Gᵇ d n s₂ w δ V V′
Gᵇ-at d n refl s₁ s₂ w {δ} {V} {V′} r =
  subst (λ s → Gᵇ d n s w δ V V′) (⊑-unique s₁ s₂) r

-- the guarded body's leaf at the replay's bound, read back one stage
-- down at the clause's (slack 1, `≻`)
lowG : ∀ {K n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A} (a : NonVar A) (z : zero ∈ᵗ A)
    (q : only Φ ⊢ A ⊑ ★) {w : World}
    (T : Ty (ΔL w)) (c : SDesc (ΔL w) (ΔR w))
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {w″} (e″ : w″ ⊒ w) {m}
  → zeroℕ < m → m ≤ n′ → ∀ {V V′}
  → 𝒱 ≻ m q w″ (extOnlyI T
      (sem (onlyLeafS ≻ (leafLe 1 (≤′-refl {K + n′})) c)) δ ↑ᴵ e″) V V′
  → 𝒱 ≻ m q w″ (extOnlyI T
      (sem (onlyLeafS ≻ (leafLe 1 (≤′-refl {n′})) c)) δ ↑ᴵ e″) V V′
lowG {K} {sucℕ n″} {A = A} a z q {w} T c δ {w″} e″ {sucℕ i} (s≤s z≤n)
    le r =
  𝒱-resp ≻ (sucℕ i) q w″
    (↑ᴵ-resp (extOnlyI-resp
      (onlyLeafS-≈ ≻ ≤′-refl (leafLe 1 (≤′-refl {sucℕ n″})) c) ≈ᴵ-refl) e″)
    (to (Gᵇ⇔𝒱 i q z a w″)
      (Gᵇ-at ≻ (sucℕ i) (substᵗ-id A) (substᵖ idOnlyˢ q) q w″
        (to (Gᵇ-subst ≻ (sucℕ i) idOnlyˢ a q w″
              (SubI-↑ (SubI-lower {w = w} T c δ
                (∸-monoˡ-≤ 1 (m≤n+m′ K))) e″)
              le)
          (from (Gᵇ⇔𝒱 i q z a w″)
            (𝒱-resp ≻ (sucℕ i) q w″
              (↑ᴵ-resp (extOnlyI-resp
                (onlyLeafS-≈ ≻ (leafLe 1 (≤′-refl {K + sucℕ n″}))
                  ≤′-refl c) ≈ᴵ-refl) e″)
              r)))))
  where
  m≤n+m′ : ∀ j → sucℕ n″ ≤ j + sucℕ n″
  m≤n+m′ zeroℕ = ≤-refl
  m≤n+m′ (sucℕ j) = ≤-trans (m≤n+m′ j) (n≤1+n _)

------------------------------------------------------------------------
-- The core and the clauses at the right's arrival
------------------------------------------------------------------------

module Main {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ B}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p) (d : Dir) (n : ℕ) (w : World)
    (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ)
    (σL : CT.Subst (ΔL w)) (σR : CT.Subst (storeR w))
    (G : 𝒢 d n γ w δ σL σR) where

  bodyL : Term (sucℕ (ΔL w))
  bodyL = CT.subst (liftˢ σL) (renameᵗᵐ (keep ηL) V)

  VL : Term (ΔL w)
  VL = Λ bodyL

  NR : Term (storeR w)
  NR = close ηR σR N′

  vbody : Value bodyL
  vbody = subst-preserves-Value (liftˢ σL)
    (renameᵗᵐ-preserves-Value (keep ηL) v)

  vVL : Value VL
  vVL = Λ vbody

  -- the left's type application at a descriptor, against the right term
  module Core {w′} (e : w′ ⊒ w) (sl : ℕ) (RV : RevL d sl both p) {n′}
      (n′≤n : n′ ≤ n) (Xs : List (TyVar (ΔL w′)))
      (Ys : List (Wrap (ΔR w′))) (c₀ : Desc (ΔL w′) (ΔR w′)) where

    ρ = ρL e
    ρs = ρS e
    ηL′ = ρ ∘↪ ηL
    ηR′ = ρs ∘↪ ηR
    T = repL Xs c₀
    δe = δ ↑ᴵ e
    fe = FundI-↑ f e
    sv = storeIF fe

    bL = renameᵗᵐ (keep ρ) bodyL

    vbL : Value bL
    vbL = renameᵗᵐ-preserves-Value (keep ρ) vbody

    BtL = substᵗ (extsᵗ (δl δe)) A

    stepL : renameᵗᵐ ρ VL ⦂∀ BtL [ T ]
      —→[ bind T ] bL ↑ 〖 zero , ⇑ᵗ T ↑ BtL 〗
    stepL = β-Λ vbL

    ρ₁ : ΔL w′ ↪ᵗ sucℕ (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    E₁ : Entry (sucℕ (ΔL w′)) (ΔR w′)
    E₁ = seals zero (map (renameVar ρ₁) Xs) (map (renameWrap id↪ᵗ) Ys)
      (renameDesc ρ₁ id↪ᵗ c₀)

    tg : Tag (sucℕ (ΔL w′)) (ΔR w′)
    tg = nothing , E₁

    module L = LamOnly d sl {N = n′ ∸ sl} ≤-refl (leafLe sl (≤′-refl {n′}))
      p RV w′ {δ = δe} {σ = σI sv}
      (FreshI-store d (n′ ∸ sl) both (goodF fe) sv) Xs Ys c₀ tg

    w₁ = L.w₁
    e₁ = L.e₁

    f₁ : FundI (only Φ) w₁ (keep ηL′) (ρS e₁ ∘↪ ηR′) L.δβ
    f₁ = FundI-only (FundI-↑ fe e₁) (keep ηL′)
      (λ X → sym (trans (toRenameᵗ-∘ (ρL e₁) ηL′ X)
                   (embed-var T (toRenameᵗ ηL′ X))))
      E₁ refl refl

    σL₁ = λ x → ⇑ᵗᵐ (renameᵗᵐ ρ (σL x))
    σR₁ = λ x → renameᵗᵐ (ρS e₁) (renameᵗᵐ ρs (σR x))

    renI : RenI (wk-onlyᴿ {Ψ = Φ}) (δe ↑ᴵ e₁) L.δβ
    rl≡ renI X = refl
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    -- the closing substitutions, after the left's allocation
    G₁ : ∀ s → s ≤ n → 𝒢 d s γ′ w₁ L.δβ σL₁ σR₁
    G₁ s s≤ {x} {p = q′} x∈′ with liftOnly-∋ lo x∈′
    G₁ s s≤ {x} {p = q′} x∈′ | A₀ , q , x∈ , refl with G x∈
    G₁ s s≤ {x} {B = B₀} {p = q′} x∈′ | A₀ , q , x∈ , refl
        | vl , vr , t , a =
      renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl) ,
      renameᵗᵐ-preserves-Value (ρS e₁) (renameᵗᵐ-preserves-Value ρs vr) ,
      typed-↑ e₁ {δ = δe} B₀ (typed-↑ e {δ = δ} B₀ t) ,
      subst (λ q₁ → 𝒱 d s q₁ w₁ L.δβ _ _)
        (⊑-unique (subst (λ C → only Φ ⊢ ⇑ᵗ A₀ ⊑ C) (renameᵗ-id B₀)
          (renᵖ wk-onlyᴿ q)) q′)
        (to (𝒱-substR d s (renameᵗ-id B₀) (renᵖ wk-onlyᴿ q) w₁)
          (to (𝒱-ren d s (wk-onlyᴿ {Ψ = Φ}) q w₁ renI)
            (subst (λ M → 𝒱 d s q w₁ (δe ↑ᴵ e₁) M (σR₁ x))
              (shift-term T (renameᵗᵐ ρ (σL x)))
              (𝒱-down d s≤ q w₁ (GoodI-↑ {δ = δe} (goodF fe) e₁)
                (𝒱-mono d n q e₁ (goodF fe)
                  (𝒱-mono d n q e (goodF f) a))))))

    eqR : renameᵗᵐ ρs NR ≡ close (ρS e₁ ∘↪ ηR′) σR₁ N′
    eqR = trans (close-ren ρs ηR σR N′)
      (trans (sym (renameᵗᵐ-id (close ηR′ (λ x → renameᵗᵐ ρs (σR x)) N′)))
        (close-ren (ρS e₁) ηR′ (λ x → renameᵗᵐ ρs (σR x)) N′))

    -- the body against the right term, by the premise
    inner : ∀ s → s ≤ n → ℰ d s p w₁ L.δβ bL (renameᵗᵐ ρs NR)
    inner s s≤ =
      ℰᵍ-≡ (sym (close-Λ ρ ηL σL V)) (sym eqR)
        (run h d s w₁ (keep ηL′) (ρS e₁ ∘↪ ηR′) L.δβ f₁ σL₁ σR₁ (G₁ s s≤))

    out : ℰ d n′ p w′ (extOnlyI T L.Lt δe) (renameᵗᵐ ρ VL ⦂∀ BtL [ T ])
      (renameᵗᵐ ρs NR)
    out = allocL d p stepL (tagsLE w′ tg) (okBindLE w′ T tg)
      (λ {s} ls₀ →
        L.lamOnly (≤-trans (LStage-≤ d ls₀) (m≤n+m∸n n′ sl))
          (inner s (≤-trans (LStage-≤ d ls₀) n′≤n)))

  -- the clauses at the arrival of the right's run, replayed
  module AtArr {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (runU : NR —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₀} (st : Steps (pre w) χs p₁ ρ₀)
      {m} (bb : RunB d K m n) (sl : ℕ) (RV : RevL d sl both p)
      (low : ∀ {w′} (T : Ty (ΔL w′)) (cd : SDesc (ΔL w′) (ΔR w′))
         (δ₀ : Interp Δ Δ′ (ΔL w′) (ΔR w′)) {n′} {w″}
         (e″ : w″ ⊒ w′) {k} → zeroℕ < k → k ≤ n′ → ∀ {V V′}
       → 𝒱 d k p w″ (extOnlyI T (sem (onlyLeafS d
           (leafLe sl (≤′-refl {stg d K n′})) cd)) δ₀ ↑ᴵ e″) V V′
       → 𝒱 d k p w″ (extOnlyI T (sem (onlyLeafS d
           (leafLe sl (≤′-refl {n′})) cd)) δ₀ ↑ᴵ e″) V V′)
    where

    wa = arrW w st
    ea = arrE w st
    δa = δ ↑ᴵ ea

    clause : ∀ {w′} (e : w′ ⊒ wa) {n′} → n′ ≤ m
      → (c : SDesc (ΔL w′) (ΔR w′)) → OnlyS c
      → ℰ d n′ p w′ (extOnlyI (leftTyS c)
            (sem (onlyLeafS d (leafLe sl (≤′-refl {n′})) c)) (δa ↑ᴵ e))
          (renameᵗᵐ (ρL e) VL ⦂∀ substᵗ (extsᵗ (δl (δa ↑ᴵ e))) A
            [ leftTyS c ])
          (renameᵗᵐ (ρS e) U)
    clause {w′} e {n′} le (sdesc Xs Ys c₀) oc =
      replay0 d p ea e δᵇ gb runU vU (ΣR⊒ e)
        (λ e″ pos le′ → low T cd δ₀ e″ pos le′) coreR
      where
      cd = sdesc Xs Ys c₀
      E = ⊒-trans e ea
      R = replay-⊒ E
      T = repL Xs c₀
      δ₀ = δa ↑ᴵ e

      δᵇ : ℕ → Interp (sucℕ Δ) Δ′ (ΔL w′) (ΔR w′)
      δᵇ k = extOnlyI T (sem (onlyLeafS d (leafLe sl (≤′-refl {k})) cd)) δ₀

      gb : ∀ k → GoodI (δᵇ k)
      gb k = GoodI-extOnlyI {T = T} {δ = δ₀}
        (onlyLeafS-good d (leafLe sl (≤′-refl {k})) cd)
        (GoodI-↑ {δ = δa} (GoodI-↑ {δ = δ} (goodF f) ea) e)

      δR≈ : δ ↑ᴵ R ≈ᴵ δ₀
      δR≈ = ≈ᴵ-sym (↑ᴵ-trans δ e ea)

      s₀ = stg d K n′

      eqM : renameᵗᵐ (ρL R) VL ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ R))) A [ T ]
        ≡ renameᵗᵐ (ρL e) VL ⦂∀ substᵗ (extsᵗ (δl δ₀)) A [ T ]
      eqM = cong₂ (λ M C → M ⦂∀ C [ T ])
        (trans (sym (renameᵗᵐ-∘ (ρL e) id↪ᵗ VL))
          (cong (renameᵗᵐ (ρL e)) (renameᵗᵐ-id VL)))
        (substᵗ-cong A (exts-cong (δl≡ δR≈)))

      coreR : ℰ d s₀ p (replayW w′ (replayPre E) (ΣR w)) (δᵇ s₀)
        (renameᵗᵐ (ρL e) VL ⦂∀ substᵗ (extsᵗ (δl δ₀)) A [ T ]) NR
      coreR =
        ℰᵍ-≡ eqM (renameᵗᵐ-id NR)
          (ℰ-resp d s₀ p _ (extOnlyI-resp ≈ˡ-refl δR≈)
            (Core.out R sl RV (≤′⇒≤ (stg≤ d le bb)) Xs Ys c₀))

------------------------------------------------------------------------
-- The right's run, from the core at the reflexive extension
------------------------------------------------------------------------

Pos : Dir → ℕ → Set
Pos ≺ m = ⊤
Pos ≻ m = zeroℕ < m

-- the body related to the right's value, at the arrival of its run
RelU : Dir → ∀ {Φ : Corr Δ Δ′} {A B} → only Φ ⊢ A ⊑ B
  → ∀ {Θ} → TyStore Θ → ∀ {Θ′} → StoreChanges Θ Θ′ → Term Θ′ → Set₁
RelU {Δ = Δ} {Δ′} d p {Θ} Σ {Θ′} χs U =
  Σ[ j ∈ ℕ ] Σ[ ΔL′ ∈ TyCtx ] Σ[ Δ₁ ∈ TyCtx ]
  Σ[ tags ∈ (TyVar ΔL′ → Tag ΔL′ Δ₁) ] Σ[ p′ ∈ Prefix Θ′ Δ₁ ]
  Σ[ δW ∈ Interp (sucℕ Δ) Δ′ ΔL′ Δ₁ ] Σ[ Vl ∈ Term ΔL′ ]
    𝒱 d (tickR d j) p (mkWorld ΔL′ Δ₁ tags Θ′ p′ (applyStores χs Σ)) δW
      Vl U

nope : ∀ {k} → sucℕ k ≤ zeroℕ → ⊥
nope ()

extract≺ : ∀ {w₁ : World} {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
    {δβ : Interp (sucℕ Δ) Δ′ (ΔL w₁) (ΔR w₁)} {bL : Term (ΔL w₁)}
    {MR : Term (storeR w₁)}
  → Value bL → ℰ ≺ 1 p w₁ δβ bL MR
  → Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR w₁) Θ′ ]
    Σ[ U ∈ Term Θ′ ]
      ((MR —→^ K [ χs ] U) × Value U × RelU ≺ p (ΣR w₁) χs U)
extract≺ p vb (inj₁ (Δ″ , χs , N , ss)) =
  ⊥-elim (nope (value-run-stops none vb ss))
extract≺ p vb (inj₂ (inj₁ (k , Δ″ , χs , lt , ss))) = ⊥-elim (noBlame vb ss)
extract≺ p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  proj₁ (↠→^ sr) , ΘR′ , χsR , Vr , proj₂ (↠→^ sr) , vr ,
  (n″ , ΔL′ , Δ₁ , tags , p₁ , _ , Vl , 𝒱≤-cast ≺ le ≤′-refl p _ a)

-- in `≻`, a value read at a positive stage arrived at one
posArr : ∀ {k n″ m n} → k + n″ ≡ n → k + m ≤ n → zeroℕ < m
  → Σ[ j ∈ ℕ ] n″ ≡ sucℕ j
posArr {k} {zeroℕ} {sucℕ m} refl bb (s≤s z≤n) =
  ⊥-elim (nope (+-cancelˡ-≤ k (sucℕ m) zeroℕ bb))
posArr {n″ = sucℕ j} eq bb pos = j , refl

extract≻ : ∀ {n} {w₁ : World} {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
    {δβ : Interp (sucℕ Δ) Δ′ (ΔL w₁) (ΔR w₁)} {bL : Term (ΔL w₁)}
    {MR : Term (storeR w₁)}
  → Value bL → ℰ ≻ n p w₁ δβ bL MR
  → Runs MR n
    ⊎ (Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR w₁) Θ′ ]
       Σ[ U ∈ Term Θ′ ]
         ((MR —→^ K [ χs ] U) × Value U
          × (∀ {m} → K + m ≤ n → zeroℕ < m → RelU ≻ p (ΣR w₁) χs U)))
extract≻ p vb (inj₁ r) = inj₁ r
extract≻ p vb (inj₂ (inj₁ (Δ″ , χs , b))) =
  ⊥-elim (noBlame vb (proj₂ (↠→^ b)))
extract≻ {w₁ = w₁} p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ ,
    χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  inj₂ (k , ΘR′ , χsR , Vr , sr , vr ,
    λ bb pos → relFrom n″ {le} a (posArr eq bb pos))
  where
  relFrom : ∀ n″′ {le′ : n″′ ≤′ _} {δW Vl′}
    → 𝒱≤ ≻ le′ p
        (mkWorld ΔL′ Δ₁ tags ΘR′ p₁ (applyStores χsR (ΣR w₁))) δW Vl′ Vr
    → Σ[ j ∈ ℕ ] n″′ ≡ sucℕ j → RelU ≻ p (ΣR w₁) χsR Vr
  relFrom .(sucℕ j) {le′} {δW} {Vl′} a′ (j , refl) =
    j , ΔL′ , Δ₁ , tags , p₁ , δW , Vl′ , 𝒱≤-cast ≻ le′ ≤′-refl p _ a′

------------------------------------------------------------------------
-- The relation at the arrival, and the goal
------------------------------------------------------------------------

-- what the clauses give at the arrival of the right's run
Asm : ∀ {Φ : Corr Δ Δ′} {A B} → NonVar A → zero ∈ᵗ A → only Φ ⊢ A ⊑ B
  → Dir → ℕ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Set₁
Asm Anv z p d n w δ VL NR =
  ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
  → NR —→^ K [ χs ] U → Value U
  → (∀ {m} → RunB d K m n → Pos d m → RelU d p (ΣR w) χs U)
  → ∀ {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₀} (st : Steps (pre w) χs p₁ ρ₀) {m}
  → RunB d K m n
  → 𝒱 d m (∀⊑ Anv z p) (arrW w st) (δ ↑ᴵ arrE w st) VL U

goalGen : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ B}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p) d n w ηL ηR
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ) σL σR
    (G : 𝒢 d n γ w δ σL σR)
  → Asm Anv z p d n w δ (close ηL σL (Λ V)) (close ηR σR N′)
  → ℰ d n (∀⊑ Anv z p) w δ (close ηL σL (Λ V)) (close ηR σR N′)
goalGen Anv z lo v h ≺ zeroℕ w ηL ηR δ f σL σR G asm = ℰ-zero ≺ _ w
goalGen Anv z lo v {p} h ≺ (sucℕ n₁) w ηL ηR δ f σL σR G asm =
  fin (extract≺ p C.vbL (C.inner 1 (s≤s z≤n)))
  where
  module M = Main Anv z lo v h ≺ (sucℕ n₁) w ηL ηR δ f σL σR G
  module C = M.Core (⊒-refl w) 0 (revL₀ ≺ both p) ≤-refl [] []
    (desc (★⊑★ {Φ = []}) []ᵛ []ᵛ)

  fin : Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR w) Θ′ ]
      Σ[ U ∈ Term Θ′ ]
        ((renameᵗᵐ id↪ᵗ M.NR —→^ K [ χs ] U) × Value U
         × RelU ≺ p (ΣR w) χs U)
    → ℰ ≺ (sucℕ n₁) (∀⊑ Anv z p) w δ M.VL M.NR
  fin (K , Θ′ , χs , U , r , vU , rel) =
    ℰ-runR ≺ (∀⊑ Anv z p) w M.vVL runU vU
      (asm runU vU (λ bb pos → rel))
    where
    runU = subst (λ M′ → M′ —→^ K [ χs ] U) (renameᵗᵐ-id M.NR) r
goalGen Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G asm =
  fin (extract≻ p C.vbL (C.inner n ≤-refl))
  where
  module M = Main Anv z lo v h ≻ n w ηL ηR δ f σL σR G
  module C = M.Core (⊒-refl w) 0 (revL₀ ≻ both p) ≤-refl [] []
    (desc (★⊑★ {Φ = []}) []ᵛ []ᵛ)

  fin : Runs (renameᵗᵐ id↪ᵗ M.NR) n
      ⊎ (Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR w) Θ′ ]
         Σ[ U ∈ Term Θ′ ]
           ((renameᵗᵐ id↪ᵗ M.NR —→^ K [ χs ] U) × Value U
            × (∀ {m} → K + m ≤ n → zeroℕ < m → RelU ≻ p (ΣR w) χs U)))
    → ℰ ≻ n (∀⊑ Anv z p) w δ M.VL M.NR
  fin (inj₁ (Δ″ , χs , N , ss)) =
    inj₁ (Δ″ , χs , N ,
      subst (λ M′ → M′ —→^ n [ χs ] N) (renameᵗᵐ-id M.NR) ss)
  fin (inj₂ (K , Θ′ , χs , U , r , vU , rel)) =
    ℰ-runR ≻ (∀⊑ Anv z p) w M.vVL runU vU (asm runU vU rel)
    where
    runU = subst (λ M′ → M′ —→^ K [ χs ] U) (renameᵗᵐ-id M.NR) r

-- into a type other than `★`: the left-only clause, slack 0
asmN : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ B}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p) d n w ηL ηR
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ) σL σR
    (G : 𝒢 d n γ w δ σL σR) → B ≢ ★
  → Asm Anv z p d n w δ (close ηL σL (Λ V)) (close ηR σR N′)
asmN Anv z lo v {p} h d n w ηL ηR δ f σL σR G ne {K} runU vU rel st {m}
    bb =
  only→𝒱 d m Anv z p ne (arrW w st)
    (allOnly-from d m p (arrW w st) A.clause)
  where
  module M = Main Anv z lo v h d n w ηL ηR δ f σL σR G
  module A = M.AtArr runU vU st bb 0 (revL₀ d both p)
    (λ T cd δ₀ {n′} e″ pos le′ → lowStg d {K} {n′} p T cd δ₀ e″ pos le′)

-- the right's value injected at the body's ground
injAt : ∀ d {Φ : Corr Δ Δ′} {A} (p : only Φ ⊢ A ⊑ ★) {Θ} {Σ : TyStore Θ}
    {Θ′} {χs : StoreChanges Θ Θ′} {U : Term Θ′}
  → Value U → RelU d p Σ χs U → injOf p U
injAt d p vU (j , ΔL′ , Δ₁ , tags , p′ , δW , Vl , a) =
  injSame d j p p refl _ vU a

-- into `★`: in `≺` the clause and the injection; in `≻` the guarded
-- clause with slack 1, at positive stages
asm★ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ ★}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ ★ ∶ p) d n w ηL ηR
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ) σL σR
    (G : 𝒢 d n γ w δ σL σR)
  → Asm Anv z p d n w δ (close ηL σL (Λ V)) (close ηR σR N′)
asm★ Anv z lo v {p} h ≺ n w ηL ηR δ f σL σR G {K} {_} {χs} runU vU rel st
    {m} bb =
  injAt ≺ p {Σ = ΣR w} {χs = χs} vU (rel bb tt) ,
  allOnly-from ≺ m p (arrW w st) A.clause
  where
  module M = Main Anv z lo v h ≺ n w ηL ηR δ f σL σR G
  module A = M.AtArr runU vU st bb 0 (revL₀ ≺ both p)
    (λ T cd δ₀ {n′} e″ pos le′ → lowStg ≺ {K} {n′} p T cd δ₀ e″ pos le′)
asm★ Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G {K} runU vU rel st {zeroℕ}
    bb = tt
asm★ Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G {K} {_} {χs} runU vU rel st
    {sucℕ k} bb =
  injAt ≻ p {Σ = ΣR w} {χs = χs} vU (rel bb (s≤s z≤n)) ,
  Cl→allOnlyG Anv z p k (arrW w st)
    (OnlyCl-from ≻ 1 (sucℕ k) p (arrW w st) A.clause)
  where
  module M = Main Anv z lo v h ≻ n w ηL ηR δ f σL σR G
  module A = M.AtArr runU vU st bb 1 (revL₁ both Anv p)
    (λ T cd δ₀ {n′} e″ pos le′ → lowG {K} {n′} Anv z p T cd δ₀ e″ pos le′)

------------------------------------------------------------------------
-- Λ ⊑
------------------------------------------------------------------------

compat-Λ⊑ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B p} (Anv : NonVar A) (z∈A : zero ∈ᵗ A)
  → LiftOnly γ γ′ → Value V
  → only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p
  → Φ ∣ γ ⊨ Λ V ⊑ N′ ⦂ `∀ A ⊑ B ∶ ∀⊑ Anv z∈A p
typedR (compat-Λ⊑ {Δ′ = Δ′} {N′ = N′} {B = B} Anv z lo v h) =
  subst (λ Γ → ⟨ Δ′ , liftsᵗ Δ′ , Γ ⟩ ⊢ N′ ⦂ B) (rightCtx-only lo)
    (typedR h)
run (compat-Λ⊑ {B = ★} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goalGen Anv z lo v h d n w ηL ηR δ f σL σR G
    (asm★ Anv z lo v h d n w ηL ηR δ f σL σR G)
run (compat-Λ⊑ {B = ＇ Y} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goalGen Anv z lo v h d n w ηL ηR δ f σL σR G
    (asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = ‵ ι} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goalGen Anv z lo v h d n w ηL ηR δ f σL σR G
    (asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = B₁ ⇒ B₂} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goalGen Anv z lo v h d n w ηL ηR δ f σL σR G
    (asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = `∀ B₁} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goalGen Anv z lo v h d n w ηL ηR δ f σL σR G
    (asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
