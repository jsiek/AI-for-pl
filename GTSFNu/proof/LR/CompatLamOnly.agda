module proof.LR.CompatLamOnly where

-- File Charter:
--   * The compatibility lemma for the left-only `Λ⊑` of
--     `proof.LR.CastPrecision` (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas").  The right term N′ need not be a value.
--   * The core (`Core.core`): in a future w″ of w with a new left name
--     α (`NewOnly`), tagged `(nothing , E)` with E its entry
--     (notes/step2-f2-options.md, A+: `FundI.tagO` asks exactly that of a
--     left-only variable), the premise relates the body, with α for the
--     bound variable, to N′ unchanged, at the replay world: w″'s left
--     with α, over w's right store (`proof.LR.Replay`).
--   * The right's run: the core at w relates a value to N′, so N′ runs
--     to a value U (in `≻` it may run out first).
--   * The clauses at the arrival of the right's run (`ℰ-runR`): the left
--     steps by `β-Λ•`, `(Λ V) • —→ V`, allocating nothing, and the
--     right's run is replayed (`ℰ-stepReplay`) at the core.
--   * Into `★`: in `≺` the clause also says that U is injected at the
--     body's ground (`injOf p U`, read off the core's arrival); in `≻`
--     the arrival is read by `G`, the guarded clause (`allOnly→G`).

open import Function using (case_of_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; _+_; _≤_; _<_; s≤s; z≤n; _≤′_; ≤′-refl)
  renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤′⇒≤;
  +-cancelˡ-≤; +-monoʳ-≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; wk↪ᵗ; id↪ᵗ; _∘↪_)
open import CastTerms using (Term; Value; Λ_; _•; _⟨_⟩; _《_》; ƛ_; $;
  renameᵗᵐ; liftˢ; blame; _⊢_⦂_; ⟨_,_,_⟩)
import CastTerms as CT
open import Reduction using (β-Λ•; StoreChanges; _—↠[_]_; ↠-refl; ↠-step;
  applyStores)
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
open import proof.LR.Steps using (_—→^_[_]_; none; more; Runs)
open import proof.LR.Semantic
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; ∀⊑ᴸ★⊥)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; onlyW⊒; ∘↪-idʳ;
  ∘↪-idˡ; ∘↪-assoc)
open import proof.LR.Monotone using (𝒱≤-cast)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; extOnlyI-resp;
  ≈ᴵ-sym; ≈ᴵ-trans; ↑ᴵ-trans; ↑ᴼ-resp; transportI-∘)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.IdentityCast using (fromℰ)
open import proof.LR.SubstLemma using (to; 𝒱-ren; RenI; rl≡; rr≡; rleaf)
open import proof.LR.CastLemma using (only→𝒱; ℰ-runR; RunB; RStage; r≺;
  r≻; arrW; arrE; ℰ-stepReplay; 𝒱-at)
open import proof.LR.RevealSubst using (allOnly→G)
open import proof.LR.Replay using (replayW; replayPre; replay-⊒;
  Prefix-unique)
open import proof.LR.CompatSubst using (close-ren; close-Λ)
open import proof.LR.CompatBase
open import proof.LR.CompatLam using (wk-var)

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

-- a variable of the context under the `Λ`, read before it
liftOnly-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
  → LiftOnly γ γ′ → ∀ {x A′ B′ q′} → γ′ ∋ᵖ x ⦂ ⟪ A′ , B′ , q′ ⟫
  → Σ[ A ∈ Ty Δ ] Σ[ q ∈ Φ ⊢ A ⊑ B′ ]
      (γ ∋ᵖ x ⦂ ⟪ A , B′ , q ⟫ × A′ ≡ ⇑ᵗ A)
liftOnly-∋ (lo-∷ {A = A} {p = p} lo) Zᵖ = A , p , Zᵖ , refl
liftOnly-∋ (lo-∷ lo) (Sᵖ x∈) with liftOnly-∋ lo x∈
liftOnly-∋ (lo-∷ lo) (Sᵖ x∈) | A , q , y∈ , eA = A , q , Sᵖ y∈ , eA

-- a new left name's entry is sealed outermost by it
onlyEntry-ty : ∀ {ΘL ΘR} {E : Entry (sucℕ ΘL) ΘR}
  → OnlyEntry E → entryTy E ≡ ＇ zero
onlyEntry-ty (only-entry wf rs) = refl

-- a new left name, its entry the empty descriptor's
no₀ : (w : World) → NewOnly w
no₀ w = newOnly (seals zero [] [] (desc (★⊑★ {Φ = []}) []ᵛ []ᵛ))
  (only-entry ((λ ()) , (λ ())) refl)

-- a counted run from a run
↠→^ : ∀ {Θ Θ′} {M : Term Θ} {χs : StoreChanges Θ Θ′} {N : Term Θ′}
  → M —↠[ χs ] N → Σ[ k ∈ ℕ ] (M —→^ k [ χs ] N)
↠→^ ↠-refl = zeroℕ , none
↠→^ (↠-step s r) with ↠→^ r
↠→^ (↠-step s r) | k , r′ = sucℕ k , more s r′

nope : ∀ {k} → sucℕ k ≤ zeroℕ → ⊥
nope ()

-- a value does not run to blame
noBlame : ∀ {Θ Θ′ k} {M : Term Θ} {χs : StoreChanges Θ Θ′}
  → Value M → M —→^ k [ χs ] blame → ⊥
noBlame v none = notValue-blame v
noBlame v (more s ss) with value-run-stops none v (more s ss)
noBlame v (more s ss) | ()

-- the stage of a replay is within the clause's bound
rs≤ : ∀ d {K n′ m n s} → RStage d K n′ s → n′ ≤′ m → RunB d K m n
  → s ≤ n
rs≤ ≺ {s = s} r≺ le bb = ≤-trans (n≤1+n s) (≤-trans (≤′⇒≤ le) bb)
rs≤ ≻ {K} r≻ le bb = ≤-trans (+-monoʳ-≤ K (≤′⇒≤ le)) bb

------------------------------------------------------------------------
-- The right's injection, read off the relation into `★`
------------------------------------------------------------------------

injOf≺ : ∀ n {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V U}
  → Value U → 𝒱 ≺ n p w δ V U → injOf p U
injOf≺ n ★⊑★ w vU a = tt
injOf≺ n ι⊑★ w vU a = tt
injOf≺ n (X⊑★ x) w vU a = tt
injOf≺ n (⇒⊑★ p q) w (vU 《 i 》) a = proj₁ a
injOf≺ n (⇒⊑★ p q) w (ƛ N) ()
injOf≺ n (⇒⊑★ p q) w (Λ vU) ()
injOf≺ n (⇒⊑★ p q) w ($ κ) ()
injOf≺ n (∀⊑ Anv z p) w vU a = proj₁ a
injOf≺ n (∀⊑ᴸ y Anv z p) w vU a = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf≺ n (∀⊑★ p) w (vU 《 i 》) a = proj₁ a
injOf≺ n (∀⊑★ p) w (ƛ N) ()
injOf≺ n (∀⊑★ p) w (Λ vU) ()
injOf≺ n (∀⊑★ p) w ($ κ) ()
injOf≺ n bot⊑★ w vU ()

injOf≻ : ∀ j {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V U}
  → Value U → 𝒱 ≻ (sucℕ j) p w δ V U → injOf p U
injOf≻ j ★⊑★ w vU a = tt
injOf≻ j ι⊑★ w vU a = tt
injOf≻ j (X⊑★ x) w vU a = tt
injOf≻ j (⇒⊑★ p q) w (vU 《 i 》) a = proj₁ a
injOf≻ j (⇒⊑★ p q) w (ƛ N) ()
injOf≻ j (⇒⊑★ p q) w (Λ vU) ()
injOf≻ j (⇒⊑★ p q) w ($ κ) ()
injOf≻ j (∀⊑ Anv z p) w vU a = proj₁ a
injOf≻ j (∀⊑ᴸ y Anv z p) w vU a = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf≻ j (∀⊑★ p) w (vU 《 i 》) a = proj₁ a
injOf≻ j (∀⊑★ p) w (ƛ N) ()
injOf≻ j (∀⊑★ p) w (Λ vU) ()
injOf≻ j (∀⊑★ p) w ($ κ) ()
injOf≻ j bot⊑★ w vU ()

-- the relation at the arrival of a right run to U, in some world
RelU : Dir → ℕ → ∀ {Ψ : Corr Δ Δ′} {A B} → Ψ ⊢ A ⊑ B
  → ∀ {Θ′} → Term Θ′ → Set₁
RelU {Δ = Δ} {Δ′} d j p {Θ′} U =
  Σ[ ΔL′ ∈ TyCtx ] Σ[ Δ₁ ∈ TyCtx ]
  Σ[ tags ∈ (TyVar ΔL′ → Tag ΔL′ Δ₁) ] Σ[ p′ ∈ Prefix Θ′ Δ₁ ]
  Σ[ Σ′ ∈ TyStore Θ′ ] Σ[ δW ∈ Interp Δ Δ′ ΔL′ Δ₁ ] Σ[ Vl ∈ Term ΔL′ ]
    𝒱 d j p (mkWorld ΔL′ Δ₁ tags Θ′ p′ Σ′) δW Vl U

-- at a positive stage in `≻`
RelAt : Dir → ∀ {Ψ : Corr Δ Δ′} {A B} → Ψ ⊢ A ⊑ B
  → ∀ {Θ′} → Term Θ′ → Set₁
RelAt ≺ p U = Σ[ j ∈ ℕ ] RelU ≺ j p U
RelAt ≻ p U = Σ[ j ∈ ℕ ] RelU ≻ (sucℕ j) p U

injAt : ∀ d {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) {Θ′} {U : Term Θ′}
  → Value U → RelAt d p U → injOf p U
injAt ≺ p vU (j , ΔL′ , Δ₁ , tags , p′ , Σ′ , δW , Vl , a) =
  injOf≺ j p _ vU a
injAt ≻ p vU (j , ΔL′ , Δ₁ , tags , p′ , Σ′ , δW , Vl , a) =
  injOf≻ j p _ vU a

Pos : Dir → ℕ → Set
Pos ≺ m = ⊤
Pos ≻ m = zeroℕ < m

------------------------------------------------------------------------
-- The right's run, from a value related to the right term
------------------------------------------------------------------------

extract≺ : ∀ {W : World} {Ψ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ B)
    {δβ : Interp Δ Δ′ (ΔL W) (ΔR W)} {bL : Term (ΔL W)}
    {MR : Term (storeR W)}
  → Value bL → ℰ ≺ 1 p W δβ bL MR
  → Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR W) Θ′ ]
    Σ[ U ∈ Term Θ′ ]
      ((MR —→^ K [ χs ] U) × Value U × RelAt ≺ p U)
extract≺ p vb (inj₁ (Δ″ , χs , N , ss)) =
  ⊥-elim (nope (value-run-stops none vb ss))
extract≺ p vb (inj₂ (inj₁ (k , Δ″ , χs , lt , ss))) = ⊥-elim (noBlame vb ss)
extract≺ p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  proj₁ (↠→^ sr) , ΘR′ , χsR , Vr , proj₂ (↠→^ sr) , vr ,
  (n″ , ΔL′ , Δ₁ , tags , p₁ , _ , _ , Vl , 𝒱≤-cast ≺ le ≤′-refl p _ a)

-- in `≻`, a value read at a positive stage arrived at one
posArr : ∀ {k n″ m n} → k + n″ ≡ n → k + m ≤ n → zeroℕ < m
  → Σ[ j ∈ ℕ ] n″ ≡ sucℕ j
posArr {k} {zeroℕ} {sucℕ m} refl bb (s≤s z≤n) =
  ⊥-elim (nope (+-cancelˡ-≤ k (sucℕ m) zeroℕ bb))
posArr {n″ = sucℕ j} eq bb pos = j , refl

extract≻ : ∀ {n} {W : World} {Ψ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ B)
    {δβ : Interp Δ Δ′ (ΔL W) (ΔR W)} {bL : Term (ΔL W)}
    {MR : Term (storeR W)}
  → Value bL → ℰ ≻ n p W δβ bL MR
  → Runs MR n
    ⊎ (Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (storeR W) Θ′ ]
       Σ[ U ∈ Term Θ′ ]
         ((MR —→^ K [ χs ] U) × Value U
          × (∀ {m} → K + m ≤ n → zeroℕ < m → RelAt ≻ p U)))
extract≻ p vb (inj₁ r) = inj₁ r
extract≻ p vb (inj₂ (inj₁ (Δ″ , χs , b))) =
  ⊥-elim (noBlame vb (proj₂ (↠→^ b)))
extract≻ {W = W} p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ ,
    χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  inj₂ (k , ΘR′ , χsR , Vr , sr , vr ,
    λ bb pos → relFrom n″ {le} a (posArr eq bb pos))
  where
  relFrom : ∀ n‴ {le′ : n‴ ≤′ _} {δW Vl′}
    → 𝒱≤ ≻ le′ p
        (mkWorld ΔL′ Δ₁ tags ΘR′ p₁ (applyStores χsR (ΣR W))) δW Vl′ Vr
    → Σ[ j ∈ ℕ ] n‴ ≡ sucℕ j → RelAt ≻ p Vr
  relFrom .(sucℕ j) {le′} {δW} {Vl′} a′ (j , refl) =
    j , ΔL′ , Δ₁ , tags , p₁ , _ , δW , Vl′ , 𝒱≤-cast ≻ le′ ≤′-refl p _ a′

------------------------------------------------------------------------
-- The core and the clauses at the right's arrival
------------------------------------------------------------------------

module Main {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (lo : LiftOnly γ γ′) (v : Value V)
    {p : only Φ ⊢ A ⊑ B}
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

  -- in a future w″ with a new left name α, tagged (nothing , E): the
  -- body against the right term, at the replay world over w's store
  module Core {w″} (ec : w″ ⊒ w) (no : NewOnly w″) where

    t : Tag (sucℕ (ΔL w″)) (ΔR w″)
    t = nothing , entryᴼ no

    Wo = onlyW w″ no t
    E = ⊒-trans (onlyW⊒ w″ no t) ec
    Wp = replayW Wo (replayPre E) (ΣR w)
    R = replay-⊒ E

    δR : Interp (sucℕ Δ) Δ′ (ΔL Wp) (ΔR Wp)
    δR = extOnlyI (＇ zero) (entryᴼ no) (δ ↑ᴵ R)

    bL : Term (ΔL Wp)
    bL = renameᵗᵐ (keep (ρL ec)) bodyL

    vbL : Value bL
    vbL = renameᵗᵐ-preserves-Value (keep (ρL ec)) vbody

    ηL₂ = keep (ρL ec ∘↪ ηL)

    f₁ : FundI (only Φ) Wp ηL₂ (id↪ᵗ ∘↪ ηR) δR
    f₁ = FundI-only (FundI-↑ f R) ηL₂
      (λ X → trans (wk-var (ρL ec ∘↪ ηL) X)
        (cong (λ π → toRenameᵗ π X) (sym (∘↪-assoc wk↪ᵗ (ρL ec) ηL))))
      (entryᴼ no) refl (onlyEntry-ty (only-ok no))

    σL₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρL ec) (σL x))
    σR₁ = λ x → renameᵗᵐ id↪ᵗ (σR x)

    renI : RenI (wk-onlyᴿ {Ψ = Φ}) (δ ↑ᴵ R) δR
    rl≡ renI X = refl
    rr≡ renI Y = refl
    rleaf renI X = refl

    -- the closing substitutions, in the replay world
    G₁ : ∀ {s} → s ≤ n → 𝒢 d s γ′ Wp δR σL₁ σR₁
    G₁ s≤ {x} {p = q′} x∈′ with liftOnly-∋ lo x∈′
    G₁ {s} s≤ {x} {B = B₀} {p = q′} x∈′ | A₀ , q , x∈ , refl
        with 𝒢-down d s≤ (𝒢-mono d n R G) x∈
    G₁ {s} s≤ {x} {B = B₀} {p = q′} x∈′ | A₀ , q , x∈ , refl
        | vl , vr , ty , a =
      subst Value (sym (renameᵗᵐ-∘ wk↪ᵗ (ρL ec) (σL x))) vl , vr , ty ,
      subst (λ M → 𝒱 d s q′ Wp δR M (σR₁ x))
        (sym (renameᵗᵐ-∘ wk↪ᵗ (ρL ec) (σL x)))
        (𝒱-at d s refl (renameᵗ-id B₀) (renᵖ wk-onlyᴿ q) q′ Wp
          (to (𝒱-ren d s (wk-onlyᴿ {Ψ = Φ}) q Wp renI) a))

    eqR : NR ≡ close (id↪ᵗ ∘↪ ηR) σR₁ N′
    eqR = trans (sym (renameᵗᵐ-id NR)) (close-ren id↪ᵗ ηR σR N′)

    core : ∀ {s} → s ≤ n → ℰ d s p Wp δR bL NR
    core s≤ =
      ℰᵍ-≡ (sym (close-Λ (ρL ec) ηL σL V)) (sym eqR)
        (run h d _ Wp ηL₂ (id↪ᵗ ∘↪ ηR) δR f₁ σL₁ σR₁ (G₁ s≤))

  -- the left-only clause at the arrival of the right's run
  module AtArr {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
      (runU : NR —→^ K [ χs ] U) (vU : Value U)
      {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₀} (st : Steps (pre w) χs p₁ ρ₀)
      {m} (bb : RunB d K m n) where

    e₂ = arrE w st

    clause : allOnly d m p (arrW w st) (δ ↑ᴵ e₂) VL U
    clause {w″} e {n′} le no =
      C.t , fromℰ d le p C.Wo
        (ℰᵍ-≡ refl eqU
          (ℰ-stepReplay d p e₂ eo δO β-Λ• runU vU (ΣR⊒ eo) k))
      where
      ec = ⊒-trans e e₂
      module C = Core ec no
      eo = ⊒-trans (onlyW⊒ w″ no C.t) e

      δO : Interp (sucℕ Δ) Δ′ (ΔL C.Wo) (ΔR C.Wo)
      δO = extOnlyI (＇ zero) (entryᴼ no) (((δ ↑ᴵ e₂) ↑ᴵ e) ↑ᴼ no)

      δ≈ = extOnlyI-resp {T = ＇ zero} {l = entryᴼ no}
        (≈ᴵ-trans (≈ᴵ-sym (transportI-∘ wk↪ᵗ (ρL ec) id↪ᵗ (ρR ec) δ))
          (↑ᴼ-resp (≈ᴵ-sym (↑ᴵ-trans δ e e₂)) no))

      Ml₁ = renameᵗᵐ (keep (ρL e)) bodyL

      eqL : C.bL ≡ Ml₁
      eqL = cong (λ π → renameᵗᵐ (keep π) bodyL) (∘↪-idʳ (ρL e))

      eqU : renameᵗᵐ (ρS eo) U ≡ renameᵗᵐ (ρS e) U
      eqU = cong (λ π → renameᵗᵐ π U) (∘↪-idˡ (ρS e))

      k : ∀ {s} → RStage d K n′ s
        → ℰ d s p (replayW C.Wo (replayPre (⊒-trans eo e₂)) (ΣR w)) δO
            Ml₁ NR
      k {s} rs =
        subst (λ pr → ℰ d s p (replayW C.Wo pr (ΣR w)) δO Ml₁ NR)
          (Prefix-unique (replayPre C.E) (replayPre (⊒-trans eo e₂)))
          (ℰᵍ-≡ eqL refl
            (ℰ-resp d s p C.Wp δ≈ (C.core (rs≤ d rs le bb))))

------------------------------------------------------------------------
-- The goal, from the clauses at the arrival
------------------------------------------------------------------------

module Goal {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ B}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p) (d : Dir) (n : ℕ) (w : World)
    (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ)
    (σL : CT.Subst (ΔL w)) (σR : CT.Subst (storeR w))
    (G : 𝒢 d n γ w δ σL σR) where

  open Main lo v h d n w ηL ηR δ f σL σR G public

  -- what is asked at the arrival of the right's run
  Asm : Set₁
  Asm =
    ∀ {K Θ′} {χs : StoreChanges (storeR w) Θ′} {U : Term Θ′}
    → (runU : NR —→^ K [ χs ] U) → Value U
    → (∀ {m} → RunB d K m n → Pos d m → RelAt d p U)
    → ∀ {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ₀} (st : Steps (pre w) χs p₁ ρ₀) {m}
    → RunB d K m n
    → 𝒱 d m (∀⊑ Anv z p) (arrW w st) (δ ↑ᴵ arrE w st) VL U

  module C₀ = Core (⊒-refl w) (no₀ w)

  -- into a type other than `★`
  asmN : B ≢ ★ → Asm
  asmN ne runU vU rel st {m} bb =
    only→𝒱 d m Anv z p ne (arrW w st) (AtArr.clause runU vU st bb)

-- the right's run, extracted from the core at w, then its arrival
goal : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ B}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p) d n w ηL ηR
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ) σL σR
    (G : 𝒢 d n γ w δ σL σR)
  → Goal.Asm Anv z lo v h d n w ηL ηR δ f σL σR G
  → ℰ d n (∀⊑ Anv z p) w δ (close ηL σL (Λ V)) (close ηR σR N′)
goal Anv z lo v h ≺ zeroℕ w ηL ηR δ f σL σR G asm = ℰ-zero ≺ _ w
goal Anv z lo v {p} h ≺ (sucℕ n₁) w ηL ηR δ f σL σR G asm =
  case extract≺ p M.C₀.vbL (M.C₀.core (s≤s z≤n)) of λ where
    (K , Θ′ , χs , U , runU , vU , rel) →
      ℰ-runR ≺ (∀⊑ Anv z p) w M.vVL runU vU
        (λ st bb → asm runU vU (λ _ _ → rel) st bb)
  where
  module M = Goal Anv z lo v h ≺ (sucℕ n₁) w ηL ηR δ f σL σR G
goal Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G asm =
  case extract≻ p M.C₀.vbL (M.C₀.core ≤-refl) of λ where
    (inj₁ r) → inj₁ r
    (inj₂ (K , Θ′ , χs , U , runU , vU , rel)) →
      ℰ-runR ≻ (∀⊑ Anv z p) w M.vVL runU vU
        (λ st bb → asm runU vU rel st bb)
  where
  module M = Goal Anv z lo v h ≻ n w ηL ηR δ f σL σR G

------------------------------------------------------------------------
-- Λ ⊑
------------------------------------------------------------------------

-- into `★`: in `≺` the clause and the injection; in `≻` the guarded
-- clause at positive stages
asm★ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A} (Anv : NonVar A) (z : zero ∈ᵗ A) (lo : LiftOnly γ γ′)
    (v : Value V) {p : only Φ ⊢ A ⊑ ★}
    (h : only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ ★ ∶ p) d n w ηL ηR
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (f : FundI Φ w ηL ηR δ) σL σR
    (G : 𝒢 d n γ w δ σL σR)
  → Goal.Asm Anv z lo v h d n w ηL ηR δ f σL σR G
asm★ Anv z lo v {p} h ≺ n w ηL ηR δ f σL σR G runU vU rel st {m} bb =
  injAt ≺ p vU (rel bb tt) ,
  Goal.AtArr.clause Anv z lo v h ≺ n w ηL ηR δ f σL σR G runU vU st bb
asm★ Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G runU vU rel st {zeroℕ}
    bb = tt
asm★ Anv z lo v {p} h ≻ n w ηL ηR δ f σL σR G runU vU rel st
    {sucℕ k} bb =
  injAt ≻ p vU (rel bb (s≤s z≤n)) ,
  allOnly→G Anv z p k (arrW w st)
    (Goal.AtArr.clause Anv z lo v h ≻ n w ηL ηR δ f σL σR G runU vU st bb)

compat-Λ⊑ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {γ′ : PrecCtx (only Φ)}
    {V N′ A B p} (Anv : NonVar A) (z∈A : zero ∈ᵗ A)
  → LiftOnly γ γ′ → Value V
  → only Φ ∣ γ′ ⊨ V ⊑ N′ ⦂ A ⊑ B ∶ p
  → Φ ∣ γ ⊨ Λ V ⊑ N′ ⦂ `∀ A ⊑ B ∶ ∀⊑ Anv z∈A p
typedR (compat-Λ⊑ {Δ′ = Δ′} {N′ = N′} {B = B} Anv z lo v h) =
  subst (λ Γ → ⟨ Δ′ , liftsᵗ Δ′ , Γ ⟩ ⊢ N′ ⦂ B) (rightCtx-only lo)
    (typedR h)
run (compat-Λ⊑ {B = ★} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goal Anv z lo v h d n w ηL ηR δ f σL σR G
    (asm★ Anv z lo v h d n w ηL ηR δ f σL σR G)
run (compat-Λ⊑ {B = ＇ Y} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goal Anv z lo v h d n w ηL ηR δ f σL σR G
    (Goal.asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = ‵ ι} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goal Anv z lo v h d n w ηL ηR δ f σL σR G
    (Goal.asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = B₁ ⇒ B₂} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goal Anv z lo v h d n w ηL ηR δ f σL σR G
    (Goal.asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
run (compat-Λ⊑ {B = `∀ B₁} Anv z lo v h) d n w ηL ηR δ f σL σR G =
  goal Anv z lo v h d n w ηL ηR δ f σL σR G
    (Goal.asmN Anv z lo v h d n w ηL ηR δ f σL σR G (λ ()))
