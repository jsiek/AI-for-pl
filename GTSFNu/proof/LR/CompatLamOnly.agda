module proof.LR.CompatLamOnly where

-- File Charter:
--   * The compatibility lemma for the left-only `Λ⊑` of
--     `proof.LR.CastPrecision`.  The right term N′ need not be a value.
--   * The core (`Core.core`): in a future w″ of w with a new left name
--     α, whose tag is its entry (`FundI.tagO`), the premise relates the
--     body, with α for the bound variable, to N′ unchanged, at the replay
--     world: w″'s left with α, over w's right store (`proof.LR.Replay`).
--   * The right's run: the core at w relates a value to N′, so N′ runs to
--     a value U (in `≻` it may run out first), and U is injected at the
--     body's ground if the right type is `★` (`injOf p U`).
--   * The clause at the arrival of the right's run (`ℰ-runR`): the left
--     steps by `β-Λ•`, and the right's run is replayed (`ℰ-stepReplay`) at
--     the core.

open import Function using (case_of_)
open import Data.Empty using (⊥-elim; ⊥)
open import Data.List using ([]; _∷_)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; _+_; _≤_; s≤s; z≤n; _<_; _≤′_; ≤′-refl) renaming
  (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; +-monoʳ-≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym;
  trans; cong; subst)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; wk↪ᵗ; id↪ᵗ; _∘↪_)
open import CastTerms using (Term; Value; Λ_; _•; _《_》; ƛ_; $; renameᵗᵐ; liftˢ;
  _⊢_⦂_; ⟨_,_,_⟩; _⟨_⟩; blame)
import CastTerms as CT
open import Reduction using (β-Λ•; StoreChanges; _—↠[_]_; ↠-refl; ↠-step)
open import proof.TermRename using (renameᵗᵐ-id; renameᵗᵐ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value; renameᵗ-id)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.Reduction.Determinism using (value-run-stops; notValue-blame)
open import Data.Vec using () renaming ([] to []ᵛ)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation
open import proof.LR.StoreSteps using (Prefix; Steps; ∘↪-idʳ; ∘↪-idˡ; ∘↪-assoc;
  more)
open import proof.LR.Steps using (_—→^_[_]_; none; Runs; more)
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; ∀⊑ᴸ★⊥)
open import proof.LR.Iff using (to; from)
open import proof.LR.CastLemma using (RunB; RStage; r≺; r≻; ℰ-runR; arrW; arrE;
  ℰ-stepReplay; 𝒱-at; only→𝒱)
open import proof.LR.Replay using (Prefix-unique; replayW; replayPre; replay-⊒)
open import proof.LR.Semantic
open import proof.LR.CompatSubst using (close-ren; close-Λ)
open import proof.LR.CompatLam using (wk-var)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses using (Only; only⇔; ℰ-zero)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp)
open import proof.LR.SubstLemma using (𝒱-ren; RenI; rr≡; rleaf)
open import proof.LR.CompatBase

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

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

-- `★` against `★`
core★ : ∀ {ΘL ΘR} → RImp ΘL ΘR
core★ = clo (★⊑★ {Φ = []}) closedI

-- a new left name, its contents related at `★⊑★`
no₀ : (w : World) → NewOnly w
no₀ w = newOnly ★ core★ (⊢clo (record { pairs = λ () ; onlys = λ () }))

-- the stage of a replay is within the clause's bound
rs≤ : ∀ d {K n′ m n s} → RStage d K n′ s → n′ ≤ m → RunB d K m n
  → s ≤ n
rs≤ ≺ {s = s} r≺ le bb = ≤-trans (n≤1+n s) (≤-trans le bb)
rs≤ ≻ {K} r≻ le bb = ≤-trans (+-monoʳ-≤ K le) bb

------------------------------------------------------------------------
-- The right's injection, read off the relation
------------------------------------------------------------------------

-- at another right type there is nothing to say
injOf-ne : ∀ {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → B ≢ ★ → ∀ {Θ}
    {U : Term Θ} → injOf p U
injOf-ne ★⊑★ ne = tt
injOf-ne ι⊑ι ne = tt
injOf-ne (X⊑Y x) ne = tt
injOf-ne (⇒⊑⇒ p q) ne = tt
injOf-ne (∀⊑∀ p) ne = tt
injOf-ne (⇒⊑★ p q) ne = ⊥-elim (ne refl)
injOf-ne ι⊑★ ne = tt
injOf-ne (X⊑★ x) ne = tt
injOf-ne (∀⊑ Anv z p) ne = injOf-ne p ne
injOf-ne (∀⊑ᴸ y Anv z p) ne = tt
injOf-ne (∀⊑★ p) ne = ⊥-elim (ne refl)
injOf-ne bot-elim ne = tt
injOf-ne bot⊑★ ne = tt

injAt★ : ∀ d n {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V U}
  → Value U → 𝒱 d n p w δ V U → injOf p U
injAt★ d n ★⊑★ w vU a = tt
injAt★ d n ι⊑★ w vU a = tt
injAt★ d n (X⊑★ x) w vU a = tt
injAt★ d n (⇒⊑★ p q) w (vU 《 i 》) a = proj₁ a
injAt★ d n (⇒⊑★ p q) w (ƛ N) ()
injAt★ d n (⇒⊑★ p q) w (Λ vU) ()
injAt★ d n (⇒⊑★ p q) w ($ κ) ()
injAt★ d n (∀⊑ Anv z p) w vU a = proj₁ a
injAt★ d n (∀⊑ᴸ y Anv z p) w vU a = ⊥-elim (∀⊑ᴸ★⊥ z p)
injAt★ d n (∀⊑★ p) w (vU 《 i 》) a = proj₁ a
injAt★ d n (∀⊑★ p) w (ƛ N) ()
injAt★ d n (∀⊑★ p) w (Λ vU) ()
injAt★ d n (∀⊑★ p) w ($ κ) ()
injAt★ d n bot⊑★ w vU ()

injAt : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V U}
  → Value U → 𝒱 d n p w δ V U → injOf p U
injAt d n {B = ★} p w vU a = injAt★ d n p w vU a
injAt d n {B = ＇ Y} p w vU a = injOf-ne p (λ ())
injAt d n {B = ‵ ι} p w vU a = injOf-ne p (λ ())
injAt d n {B = B₁ ⇒ B₂} p w vU a = injOf-ne p (λ ())
injAt d n {B = `∀ B₁} p w vU a = injOf-ne p (λ ())

-- the `∀⊑` clause at any right type
𝒱-only : ∀ d m {Φ : Corr Δ Δ′} {A B} (Anv : NonVar A) (z : zero ∈ᵗ A)
    (p : only Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V U}
  → injOf p U → Only d m p w δ V U → 𝒱 d m (∀⊑ Anv z p) w δ V U
𝒱-only d m {B = ★} Anv z p w i a = i , from (only⇔ d m Anv z p w) a
𝒱-only d m {B = ＇ Y} Anv z p w i a = only→𝒱 d m Anv z p (λ ()) w a
𝒱-only d m {B = ‵ ι} Anv z p w i a = only→𝒱 d m Anv z p (λ ()) w a
𝒱-only d m {B = B₁ ⇒ B₂} Anv z p w i a = only→𝒱 d m Anv z p (λ ()) w a
𝒱-only d m {B = `∀ B₁} Anv z p w i a = only→𝒱 d m Anv z p (λ ()) w a

------------------------------------------------------------------------
-- The right's run, from a value related to the right term
------------------------------------------------------------------------

-- N runs to a value injected as p says
RunsTo : ∀ {Ψ : Corr Δ Δ′} {A B} → Ψ ⊢ A ⊑ B → ∀ {Θ} → Term Θ → Set
RunsTo p {Θ} N =
  Σ[ K ∈ ℕ ] Σ[ Θ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges Θ Θ′ ]
  Σ[ U ∈ Term Θ′ ] ((N —→^ K [ χs ] U) × Value U × injOf p U)

extract≺ : ∀ {W : World} {Ψ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ B)
    {δβ : Interp Δ Δ′ (ΔL W) (ΔR W)} {bL : Term (ΔL W)}
    {MR : Term (storeR W)}
  → Value bL → ℰ ≺ 1 p W δβ bL MR → RunsTo p MR
extract≺ p vb (inj₁ (Δ″ , χs , N , ss)) =
  ⊥-elim (nope (value-run-stops none vb ss))
extract≺ p vb (inj₂ (inj₁ (k , Δ″ , χs , lt , ss))) = ⊥-elim (noBlame vb ss)
extract≺ p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  _ , ΘR′ , χsR , Vr , proj₂ (↠→^ sr) , vr , injAt ≺ n″ p _ vr a

extract≻ : ∀ {n} {W : World} {Ψ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ B)
    {δβ : Interp Δ Δ′ (ΔL W) (ΔR W)} {bL : Term (ΔL W)}
    {MR : Term (storeR W)}
  → Value bL → ℰ ≻ n p W δβ bL MR → Runs MR n ⊎ RunsTo p MR
extract≻ p vb (inj₁ r) = inj₁ r
extract≻ p vb (inj₂ (inj₁ (Δ″ , χs , b))) =
  ⊥-elim (noBlame vb (proj₂ (↠→^ b)))
extract≻ p vb (inj₂ (inj₂ (k , n″ , le , ΔL′ , χsL , Vl , ΘR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , a))) =
  inj₂ (k , ΘR′ , χsR , Vr , sr , vr , injAt ≻ n″ p _ vr a)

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

  -- in a future w″ with a new left name α, tagged by its entry: the
  -- body against the right term, at the replay world over w's store
  module Core {w″} (ec : w″ ⊒ w) (no : NewOnly w″) where

    Wo = leftW w″ (entryᴼ no)
    E = ⊒-trans (leftW⊒ w″ (entryᴼ no)) ec
    Wp = replayW Wo (replayPre E) (ΣR w)
    R = replay-⊒ E

    δR : Interp (sucℕ Δ) Δ′ (ΔL Wp) (ΔR Wp)
    δR = extOnlyI (entryᴼ no) (δ ↑ᴵ R)

    bL : Term (ΔL Wp)
    bL = renameᵗᵐ (keep (ρL ec)) bodyL

    vbL : Value bL
    vbL = renameᵗᵐ-preserves-Value (keep (ρL ec)) vbody

    ηL₂ = keep (ρL ec ∘↪ ηL)

    f₁ : FundI (only Φ) Wp ηL₂ (id↪ᵗ ∘↪ ηR) δR
    f₁ = FundI-only (FundI-↑ f R) ηL₂
      (λ X → trans (wk-var (ρL ec ∘↪ ηL) X)
        (cong (λ π → toRenameᵗ π X) (sym (∘↪-assoc wk↪ᵗ (ρL ec) ηL))))
      (entryᴼ no) refl refl (⊢sealᴸ (Dᴼ-ok no))

    σL₁ = λ x → CT.⇑ᵗᵐ (renameᵗᵐ (ρL ec) (σL x))
    σR₁ = λ x → renameᵗᵐ id↪ᵗ (σR x)

    renV : RenI (wk-onlyᴿ {Ψ = Φ}) (δ ↑ᴵ R) δR
    renV = record { rr≡ = λ Y → refl ; rleaf = λ X → refl }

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
          (to (𝒱-ren d s (wk-onlyᴿ {Ψ = Φ}) q Wp renV) a))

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

    clause : Only d m p (arrW w st) (δ ↑ᴵ e₂) VL U
    clause {w″} e {n′} le no =
      entryᴼ no ,
      ℰᵍ-≡ refl eqU
        (ℰ-stepReplay d p e₂ eo δO β-Λ• runU vU (ΣR⊒ eo) k)
      where
      ec = ⊒-trans e e₂
      module C = Core ec no
      eo = ⊒-trans (leftW⊒ w″ (entryᴼ no)) e

      δO : Interp (sucℕ Δ) Δ′ (ΔL C.Wo) (ΔR C.Wo)
      δO = extOnlyI (entryᴼ no) (((δ ↑ᴵ e₂) ↑ᴵ e) ↑ᴼ no)

      δ≈ : C.δR ≡ δO
      δ≈ = cong (extOnlyI (entryᴼ no))
        (trans (sym (renI-∘ wk↪ᵗ (ρL ec) id↪ᵗ (ρR ec) δ))
          (cong (_↑ᴼ no) (sym (↑ᴵ-trans δ e e₂))))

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
run (compat-Λ⊑ {Φ = Φ} {γ} {V = V} {N′} {p = p} Anv z lo v h)
    d n w ηL ηR δ f σL σR G = goal d n G
  where
  -- the clause at the arrival of the right's run
  arrived : ∀ d n (G : 𝒢 d n γ w δ σL σR)
    → RunsTo p (close ηR σR N′) → ℰ d n (∀⊑ Anv z p) w δ (close ηL σL (Λ V))
        (close ηR σR N′)
  arrived d n G (K , Θ′ , χs , U , runU , vU , i) =
    ℰ-runR d (∀⊑ Anv z p) w M.vVL runU vU λ st {m} bb →
      𝒱-only d m Anv z p (arrW w st) i (M.AtArr.clause runU vU st bb)
    where module M = Main {Φ = Φ} {γ} lo v h d n w ηL ηR δ f σL σR G

  goal : ∀ d n → 𝒢 d n γ w δ σL σR
    → ℰ d n (∀⊑ Anv z p) w δ (close ηL σL (Λ V)) (close ηR σR N′)
  goal ≺ zeroℕ G = ℰ-zero ≺ (∀⊑ Anv z p) w
  goal ≺ (sucℕ n) G =
    arrived ≺ (sucℕ n) G (extract≺ p C.vbL (C.core (s≤s z≤n)))
    where
    module C = Main.Core {Φ = Φ} {γ} lo v h ≺ (sucℕ n) w ηL ηR δ f σL σR G
        (⊒-refl w)
      (no₀ w)
  goal ≻ n G = case extract≻ p C.vbL (C.core ≤-refl) of λ where
      (inj₁ r) → inj₁ r
      (inj₂ r) → arrived ≻ n G r
    where
    module C = Main.Core {Φ = Φ} {γ} lo v h ≻ n w ηL ηR δ f σL σR G (⊒-refl w)
        (no₀ w)
