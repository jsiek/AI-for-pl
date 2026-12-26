module experimental.RuntimeImprecision.Extrinsic.Monotone where

-- File Charter:
--   * Monotonicity (`𝒱-mono`) and downward closure (`𝒱-down`) of the
--     value relation over runtime imprecision, as `proof.LR.Monotone`.
--   * Interpretations are data, so interpretations that agree are equal,
--     and no lemma says that the relation respects equivalent ones.

open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s; _≤′_; ≤′-refl;
  ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (_,_; map₂)
open import Data.Sum using (inj₁; inj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; subst)

open import Types
open import Consistency using (renameGround; _↪ᵗ_; toRenameᵗ; wk↪ᵗ; id↪ᵗ)
open import Coercion using (id; _↦_; ∀ᶜ_; _!; ？_; ν̅ᶜ_; νᶜ_;
  bot-elim; bot-intro; _♯_; _♭_)
open import CastTerms using (Term; renameᵗᵐ; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩;
  _•; $; _⊕[_]_; _⟨_⟩; blame)
open import Reduction using (StoreChanges)
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.LR.Precision
open import proof.LR.Desc using (⊤₁; tt; ⊥₁; atomMono)
open import proof.LR.Relation using (Dir; ≺; ≻; ≤′-trans)
open import proof.LR.Monotone using (IsSeal-rename; IsSealᴿ-rename;
  IsInjVarᴿ-rename; IsInj⇒-rename; IsInj∀-rename; baseInj-mono;
  injOf-rename; atomDown*)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Equal interpretations and terms
------------------------------------------------------------------------

𝒱≤-≡ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → δ ≡ δ′ → 𝒱≤ d le p w δ V V′ → 𝒱≤ d le p w δ′ V V′
𝒱≤-≡ d le p w refl r = r

Gᵇ≤-≡ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → δ ≡ δ′ → Gᵇ≤ d le p w δ V V′ → Gᵇ≤ d le p w δ′ V V′
Gᵇ≤-≡ d le p w refl r = r

Typedᴿ-≡ : ∀ {w : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} (A′ : Ty Δ′)
    {V} → δ ≡ δ′
  → Typedᴿ w (substᵗ (δr δ) A′) V → Typedᴿ w (substᵗ (δr δ′) A′) V
Typedᴿ-≡ A′ refl t = t

Arrive-map : ∀ {ΔL′ ΔR′} {n n′ : ℕ} {w : World}
    {χsL : StoreChanges (ΔL w) ΔL′} {χsR : StoreChanges (storeR w) ΔR′}
    {VR VR′ : VRel n w} {le : n′ ≤′ n} {Vl Vr}
  → (∀ {n″} (le′ : n″ ≤′ n) w′ (e : w′ ⊒ w) V V′
       → VR le′ w′ e V V′ → VR′ le′ w′ e V V′)
  → Arrive n n′ w χsL χsR VR le Vl Vr
  → Arrive n n′ w χsL χsR VR′ le Vl Vr
Arrive-map f (Δ′ , p′ , ρ , st , tags , ok , v) =
  Δ′ , p′ , ρ , st , tags , ok , f _ _ _ _ _ v

ℰᵍ-map : ∀ d n w {VR VR′ : VRel n w}
  → (∀ {n′} (le : n′ ≤′ n) w′ (e : w′ ⊒ w) V V′
       → VR le w′ e V V′ → VR′ le w′ e V V′)
  → ∀ {Ml Mr} → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR′ Ml Mr
ℰᵍ-map ≺ n w f (inj₁ r) = inj₁ r
ℰᵍ-map ≺ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≺ n w f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , a))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Arrive-map {χsL = χsL} {χsR = χsR} f a))
ℰᵍ-map ≻ n w f (inj₁ r) = inj₁ r
ℰᵍ-map ≻ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≻ n w f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , a))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Arrive-map {χsL = χsL} {χsR = χsR} f a))

ℰᵍ-≡ : ∀ {d n w} {VR : VRel n w} {Ml Ml′ Mr Mr′}
  → Ml ≡ Ml′ → Mr ≡ Mr′ → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR Ml′ Mr′
ℰᵍ-≡ refl refl r = r

------------------------------------------------------------------------
-- Stage-bounded helpers depend only on the stage
------------------------------------------------------------------------

𝒱≤-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) {Φ : Corr Δ Δ′}
    {A A′} (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱≤ d le₁ p w δ V V′ → 𝒱≤ d le₂ p w δ V V′
𝒱≤-cast d (≤′-step le₁) le₂ p w r = 𝒱≤-cast d le₁ le₂ p w r
𝒱≤-cast d ≤′-refl (≤′-step le₂) p w r = 𝒱≤-cast d ≤′-refl le₂ p w r
𝒱≤-cast d ≤′-refl ≤′-refl p w r = r

Gᵇ≤→Gᵇ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ≤ d le p w δ V V′ → Gᵇ d m p w δ V V′
Gᵇ≤→Gᵇ d ≤′-refl p w r = r
Gᵇ≤→Gᵇ d (≤′-step le) p w r = Gᵇ≤→Gᵇ d le p w r

Gᵇ→Gᵇ≤ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ d m p w δ V V′ → Gᵇ≤ d le p w δ V V′
Gᵇ→Gᵇ≤ d ≤′-refl p w r = r
Gᵇ→Gᵇ≤ d (≤′-step le) p w r = Gᵇ→Gᵇ≤ d le p w r

Gᵇ≤-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) {Φ : Corr Δ Δ′}
    {A} (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ≤ d le₁ p w δ V V′ → Gᵇ≤ d le₂ p w δ V V′
Gᵇ≤-cast d le₁ le₂ p w r = Gᵇ→Gᵇ≤ d le₂ p w (Gᵇ≤→Gᵇ d le₁ p w r)

------------------------------------------------------------------------
-- Monotonicity: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) {w w′} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr
  → funRel d n p q w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
funRel-mono d n {A′ = A′} p q e {δ} {Vl} {Vr} f e′ le Wl Wr vl vr a t =
  ℰᵍ-≡ (cong (_· Wl) (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong (_· Wr) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-≡ d (≤′-trans le′ le) q w″
          (cong (_↑ᴵ e″) (sym (↑ᴵ-trans δ e′ e))))
      (f (⊒-trans e′ e) le Wl Wr vl vr
        (𝒱≤-≡ d le p _ (↑ᴵ-trans δ e′ e) a)
        (Typedᴿ-≡ A′ (↑ᴵ-trans δ e′ e) t)))

allPair-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr
  → allPair d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allPair-mono d n p e {δ} {Vl} {Vr} f e′ le np =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-≡ d (≤′-trans le′ le) p w″
          (cong (λ η → extPairI (entryᴺ np) (＇ βᴺ np)
            (renI wk↪ᵗ (ρᴺ np) η) ↑ᴵ e″) (sym (↑ᴵ-trans δ e′ e))))
      h))
    (f (⊒-trans e′ e) le np)

allOnly-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr
  → allOnly d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnly-mono d n p e {δ} {Vl} {Vr} f e′ le no =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-≡ d (≤′-trans le′ le) p w″
          (cong (λ η → extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ η) ↑ᴵ e″)
            (sym (↑ᴵ-trans δ e′ e))))
      h))
    (f (⊒-trans e′ e) le no)

allLink-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} {Y} (p : link Y Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr
  → allLink d n Y p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allLink-mono d n {Y = Y} p e {δ} {Vl} {Vr} f e′ le nl =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-≡ d (≤′-trans le′ le) p w″
          (cong (λ η → extOnlyI (entryᴸ nl) (renI wk↪ᵗ id↪ᵗ η) ↑ᴵ e″)
            (sym (↑ᴵ-trans δ e′ e))))
      h))
    (f (⊒-trans e′ e) le (NewLink-≡ (cong (λ η → δr η Y) (↑ᴵ-trans δ e′ e)) nl))

allOnlyG-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : only Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr
  → allOnlyG d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnlyG-mono d zero p e f = f
allOnlyG-mono d (suc k) p e {δ} {Vl} {Vr} f e′ le no =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        Gᵇ≤-≡ d (≤′-trans le′ le) p w″
          (cong (λ η → extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ η) ↑ᴵ e″)
            (sym (↑ᴵ-trans δ e′ e))))
      h))
    (f (⊒-trans e′ e) le no)

allDead-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr
  → allDead d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDead-mono d n p e {δ} {Vl} {Vr} f e′ le np =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-≡ d (≤′-trans le′ le) p w″
          (cong (λ η → extOnlyI (entryᴺ np) (renI wk↪ᵗ (ρᴺ np) η) ↑ᴵ e″)
            (sym (↑ᴵ-trans δ e′ e))))
      h))
    (f (⊒-trans e′ e) le np)

funStar-mono : ∀ d n {Φ : Corr Δ Δ′} {A B}
    (p : Φ ⊢ A ⊑ ★) (q : Φ ⊢ B ⊑ ★) {w w′} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funStar d n p q w δ Vl Vr
  → funStar d n p q w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
funStar-mono d n p q e {Vr = Wr ⟨ c ⟩} (inj , f) =
  IsInj⇒-rename _ _ c inj , funRel-mono d n p q e f
funStar-mono d n p q e {Vr = ` x₀} ()
funStar-mono d n p q e {Vr = ƛ M₀} ()
funStar-mono d n p q e {Vr = L₀ · M₀} ()
funStar-mono d n p q e {Vr = Λ M₀} ()
funStar-mono d n p q e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
funStar-mono d n p q e {Vr = V₀ •} ()
funStar-mono d n p q e {Vr = $ κ₀} ()
funStar-mono d n p q e {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-mono d n p q e {Vr = blame} ()

allDeadStar-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDeadStar d n p w δ Vl Vr
  → allDeadStar d n p w′ (δ ↑ᴵ e)
      (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDeadStar-mono d n p e {Vr = Wr ⟨ c ⟩} (inj , f) =
  IsInj∀-rename _ _ c inj , allDead-mono d n p e f
allDeadStar-mono d n p e {Vr = ` x₀} ()
allDeadStar-mono d n p e {Vr = ƛ M₀} ()
allDeadStar-mono d n p e {Vr = L₀ · M₀} ()
allDeadStar-mono d n p e {Vr = Λ M₀} ()
allDeadStar-mono d n p e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
allDeadStar-mono d n p e {Vr = V₀ •} ()
allDeadStar-mono d n p e {Vr = $ κ₀} ()
allDeadStar-mono d n p e {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-mono d n p e {Vr = blame} ()

-- the body of a left-only `∀` into `★`
Gᵇ-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ d n p w δ Vl Vr
  → Gᵇ d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
Gᵇ-mono d zero p e r = r
Gᵇ-mono d (suc k) (⇒⊑★ p q) e r = funStar-mono d k p q e r
Gᵇ-mono d (suc k) (∀⊑ Anv z p) e (i , r) =
  injOf-rename p (ρS e) i , allOnlyG-mono d (suc k) p e r
Gᵇ-mono d (suc k) (∀⊑★ p) e r = allDeadStar-mono d k p e r
Gᵇ-mono d (suc k) ★⊑★ e ()
Gᵇ-mono d (suc k) ι⊑★ e ()
Gᵇ-mono d (suc k) (X⊑★ x) e ()
Gᵇ-mono d (suc k) bot⊑★ e ()
Gᵇ-mono d (suc k) (∀⊑ᴸ y Anv z p) e ()

------------------------------------------------------------------------
-- Monotonicity: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr
    → 𝒱 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒱-mono ≺ n ★⊑★ e {Vl = Vl} {Vr} r = star-mono ≺ n e {Vl} {Vr} r
  𝒱-mono ≻ n ★⊑★ e r = G-mono n ★⊑★ e r
  𝒱-mono ≺ n ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  𝒱-mono ≻ n ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  𝒱-mono ≺ n (X⊑Y {X = X} x) e {δ} r = leaf-mono ≺ n e δ X r
  𝒱-mono ≻ n (X⊑Y {X = X} x) e {δ} r = leaf-mono ≻ n e δ X r
  𝒱-mono ≺ n (⇒⊑⇒ p q) e r = funRel-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑⇒ p q) e r = funRel-mono ≻ n p q e r
  𝒱-mono ≺ n (∀⊑∀ p) e r = allPair-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑∀ p) e r = allPair-mono ≻ n p e r
  𝒱-mono ≺ n (⇒⊑★ p q) e r = funStar-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑★ p q) e r = G-mono n (⇒⊑★ p q) e r
  𝒱-mono ≺ n (ι⊑★ {ι = ι}) e (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  𝒱-mono ≻ n ι⊑★ e r = G-mono n ι⊑★ e r
  𝒱-mono ≺ n (X⊑★ {X = X} x) e {δ} r = leaf-mono ≺ n e δ X r
  𝒱-mono ≻ n (X⊑★ {X = X} x) e {δ} r = leaf-mono ≻ n e δ X r
  𝒱-mono ≺ n (∀⊑ {B = ★} Anv z p) e (i , r) =
    injOf-rename p (ρS e) i , allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ＇ Y} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ‵ ι} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = B ⇒ C} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = `∀ B} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ★} Anv z p) e r = G-mono n (∀⊑ Anv z p) e r
  𝒱-mono ≻ n (∀⊑ {B = ＇ Y} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ‵ ι} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = B ⇒ C} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = `∀ B} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≺ n (∀⊑★ p) e r = allDeadStar-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑★ p) e r = G-mono n (∀⊑★ p) e r
  𝒱-mono ≺ n (∀⊑ᴸ y Anv z p) e r = allLink-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑ᴸ y Anv z p) e r = allLink-mono ≻ n p e r
  𝒱-mono ≺ n bot-elim e ()
  𝒱-mono ≻ n bot-elim e ()
  𝒱-mono ≺ n bot⊑★ e ()
  𝒱-mono ≻ n bot⊑★ e ()

  G-mono : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → G n p w δ Vl Vr
    → G n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  G-mono zero p e r = r
  G-mono (suc k) ★⊑★ e {Vl = Vl} {Vr} r =
    star-mono ≻ (suc k) e {Vl} {Vr} r
  G-mono (suc k) ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  G-mono (suc k) (X⊑Y {X = X} x) e {δ} r =
    leaf-mono ≻ k e δ X r
  G-mono (suc k) (⇒⊑⇒ p q) e r = funRel-mono ≻ k p q e r
  G-mono (suc k) (∀⊑∀ p) e r = allPair-mono ≻ k p e r
  G-mono (suc k) (⇒⊑★ p q) e r = funStar-mono ≻ k p q e r
  G-mono (suc k) (ι⊑★ {ι = ι}) e (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  G-mono (suc k) (X⊑★ {X = X} x) e {δ} r =
    leaf-mono ≻ (suc k) e δ X r
  G-mono (suc k) (∀⊑ {B = ★} Anv z p) e (i , r) =
    injOf-rename p (ρS e) i , allOnlyG-mono ≻ (suc k) p e r
  G-mono (suc k) (∀⊑ {B = ＇ Y} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = ‵ ι} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = B ⇒ C} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = `∀ B} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑★ p) e r = allDeadStar-mono ≻ k p e r
  G-mono (suc k) (∀⊑ᴸ y Anv z p) e r = allLink-mono ≻ k p e r
  G-mono (suc k) bot-elim e ()
  G-mono (suc k) bot⊑★ e ()

  leaf-mono : ∀ d n {w w′} (e : w′ ⊒ w)
      (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) X {Vl Vr}
    → ℰnt d n w (leaf δ X) Vl Vr
    → ℰnt d n w′ (leaf (δ ↑ᴵ e) X) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  leaf-mono d n {w′ = w′} e δ X r =
    subst (λ l → ℰnt d n w′ l _ _) (sym (leaf-ren (ρL e) (ρR e) δ X))
      (ℰnt-mono d n e (leaf δ X) r)

  ℰnt-mono : ∀ d n {w w′} (e : w′ ⊒ w) (en : Entry (ΔL w) (ΔR w)) {Vl Vr}
    → ℰnt d n w en Vl Vr
    → ℰnt d n w′ (renE (ρL e) (ρR e) en)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  ℰnt-mono d n e (sealᴸ α A D) {Vl = V ⟨ s ⟩} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) _ s refl is , 𝒟-mono d n e D r
  ℰnt-mono d n e (sealᴸ α A D) {Vl = ` x₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = ƛ M₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = L₀ · M₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = Λ M₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = V₀ •} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = $ κ₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  ℰnt-mono d n e (sealᴸ α A D) {Vl = blame} ()

  𝒟-mono : ∀ d n {w w′} (e : w′ ⊒ w) (D : RImp (ΔL w) (ΔR w)) {Vl Vr}
    → 𝒟 d n w D Vl Vr
    → 𝒟 d n w′ (renR (ρL e) (ρR e) D)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒟-mono d n e (sealᴿ D β B) {Vr = V ⟨ s ⟩} (is , r) =
    IsSealᴿ-rename (coh e) _ s refl is , 𝒟-mono d n e D r
  𝒟-mono d n e (sealᴿ D β B) {Vr = ` x₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = ƛ M₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = L₀ · M₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = Λ M₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = V₀ •} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = $ κ₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒟-mono d n e (sealᴿ D β B) {Vr = blame} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = V ⟨ c ⟩} (is , r) =
    IsInjVarᴿ-rename (coh e) _ c is , 𝒟-mono d n e D r
  𝒟-mono d n e (tagᴿ D β) {Vr = ` x₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = ƛ M₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = L₀ · M₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = Λ M₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = V₀ •} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = $ κ₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒟-mono d n e (tagᴿ D β) {Vr = blame} ()
  𝒟-mono d zero e (atom A A′ R ρl ρr) r = tt
  𝒟-mono d (suc k) e (atom A A′ R ρl ρr) (lift r) =
    lift (atomMono R (ρL e) (ρR e) (ρS e) (coh e) r)
  𝒟-mono ≺ zero e (clo p δ) r = tt
  𝒟-mono ≺ (suc k) e (clo p δ) r = 𝒱-mono ≺ k p e r
  𝒟-mono ≻ n e (clo p δ) r = G-mono n p e r

  star-mono : ∀ d n {w w′} (e : w′ ⊒ w) {Vl Vr}
    → star d n w Vl Vr
    → star d n w′ (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  star-mono d n e {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-mono d n e g r
  star-mono d n e {Vl = ` x₀} ()
  star-mono d n e {Vl = ƛ M₀} ()
  star-mono d n e {Vl = L₀ · M₀} ()
  star-mono d n e {Vl = Λ M₀} ()
  star-mono d n e {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  star-mono d n e {Vl = V₀ •} ()
  star-mono d n e {Vl = $ κ₀} ()
  star-mono d n e {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-mono d n e {Vl = blame} ()
  star-mono d n e {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ν̅ᶜ_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ νᶜ_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-intro ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ _♯_ X₀ R₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ _♭_ X₀ R₀ ⟩} ()

  starGround-mono : ∀ d n {w w′} (e : w′ ⊒ w) {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr
    → starGround d n w′ (renameGround (toRenameᵗ (ρL e)) g)
        (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
  starGround-mono d n {w} {w′} e (＇ X) {W} {Vr} r =
    subst (λ t → ℰnt d n w′ t (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr))
      (sym (tags≡ e X)) (ℰnt-mono d n e (tag w X) r)
  starGround-mono d n e (‵ ι) (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  starGround-mono d zero e ★⇒★ r = r
  starGround-mono d (suc k) e ★⇒★ r = funStar-mono d k (★⊑★ {Φ = []}) ★⊑★ e r
  starGround-mono d zero e ∀★ r = r
  starGround-mono d (suc k) e ∀★ r =
    allDeadStar-mono d k (★⊑★ {Φ = dead []}) e r

------------------------------------------------------------------------
-- Downward closure: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr → funRel d n′ p q w δ Vl Vr
funRel-down d le p q w f e le₁ Wl Wr vl vr a t =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) q w″)
    (f e le₂ Wl Wr vl vr (𝒱≤-cast d le₁ le₂ p _ a) t)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allPair-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : pair Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr → allPair d n′ p w δ Vl Vr
allPair-down d le p w f e le₁ np =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ np)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnly-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : only Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr → allOnly d n′ p w δ Vl Vr
allOnly-down d le p w f e le₁ no =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ no)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allLink-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B} {Y}
    (p : link Y Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr → allLink d n′ Y p w δ Vl Vr
allLink-down d le p w f e le₁ nl =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ nl)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnlyG-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : only Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr → allOnlyG d n′ p w δ Vl Vr
allOnlyG-down d z≤n p w f = tt
allOnlyG-down d (s≤s le) p w f e le₁ no =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      Gᵇ≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ no)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ (s≤s le))

allDead-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr → allDead d n′ p w δ Vl Vr
allDead-down d le p w f e le₁ np =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ np)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

funStar-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : Φ ⊢ A ⊑ ★) (q : Φ ⊢ B ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funStar d n p q w δ Vl Vr → funStar d n′ p q w δ Vl Vr
funStar-down d le p q w {Vr = Wr ⟨ c ⟩} (inj , f) =
  inj , funRel-down d le p q w f
funStar-down d le p q w {Vr = ` x₀} ()
funStar-down d le p q w {Vr = ƛ M₀} ()
funStar-down d le p q w {Vr = L₀ · M₀} ()
funStar-down d le p q w {Vr = Λ M₀} ()
funStar-down d le p q w {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
funStar-down d le p q w {Vr = V₀ •} ()
funStar-down d le p q w {Vr = $ κ₀} ()
funStar-down d le p q w {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-down d le p q w {Vr = blame} ()

allDeadStar-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDeadStar d n p w δ Vl Vr → allDeadStar d n′ p w δ Vl Vr
allDeadStar-down d le p w {Vr = Wr ⟨ c ⟩} (inj , f) =
  inj , allDead-down d le p w f
allDeadStar-down d le p w {Vr = ` x₀} ()
allDeadStar-down d le p w {Vr = ƛ M₀} ()
allDeadStar-down d le p w {Vr = L₀ · M₀} ()
allDeadStar-down d le p w {Vr = Λ M₀} ()
allDeadStar-down d le p w {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
allDeadStar-down d le p w {Vr = V₀ •} ()
allDeadStar-down d le p w {Vr = $ κ₀} ()
allDeadStar-down d le p w {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-down d le p w {Vr = blame} ()

Gᵇ-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ d n p w δ Vl Vr → Gᵇ d n′ p w δ Vl Vr
Gᵇ-down d z≤n p w r = tt
Gᵇ-down d (s≤s le) (⇒⊑★ p q) w r = funStar-down d le p q w r
Gᵇ-down d (s≤s le) (∀⊑ Anv z p) w (i , r) =
  i , allOnlyG-down d (s≤s le) p w r
Gᵇ-down d (s≤s le) (∀⊑★ p) w r = allDeadStar-down d le p w r
Gᵇ-down d (s≤s le) ★⊑★ w ()
Gᵇ-down d (s≤s le) ι⊑★ w ()
Gᵇ-down d (s≤s le) (X⊑★ x) w ()
Gᵇ-down d (s≤s le) bot⊑★ w ()
Gᵇ-down d (s≤s le) (∀⊑ᴸ y Anv z p) w ()

------------------------------------------------------------------------
-- Downward closure: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr → 𝒱 d n′ p w δ Vl Vr
  𝒱-down ≺ le ★⊑★ w {Vl = Vl} {Vr} r = star-down ≺ le w {Vl} {Vr} r
  𝒱-down ≻ le ★⊑★ w r = G-down le ★⊑★ w r
  𝒱-down ≺ le ι⊑ι w r = r
  𝒱-down ≻ le ι⊑ι w r = r
  𝒱-down ≺ le (X⊑Y {X = X} x) w {δ} r = ℰnt-down ≺ le w (leaf δ X) r
  𝒱-down ≻ le (X⊑Y {X = X} x) w {δ} r = ℰnt-down ≻ le w (leaf δ X) r
  𝒱-down ≺ le (⇒⊑⇒ p q) w r = funRel-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑⇒ p q) w r = funRel-down ≻ le p q w r
  𝒱-down ≺ le (∀⊑∀ p) w r = allPair-down ≺ le p w r
  𝒱-down ≻ le (∀⊑∀ p) w r = allPair-down ≻ le p w r
  𝒱-down ≺ le (⇒⊑★ p q) w r = funStar-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑★ p q) w r = G-down le (⇒⊑★ p q) w r
  𝒱-down ≺ le ι⊑★ w r = r
  𝒱-down ≻ le ι⊑★ w r = G-down le ι⊑★ w r
  𝒱-down ≺ le (X⊑★ {X = X} x) w {δ} r = ℰnt-down ≺ le w (leaf δ X) r
  𝒱-down ≻ le (X⊑★ {X = X} x) w {δ} r = ℰnt-down ≻ le w (leaf δ X) r
  𝒱-down ≺ le (∀⊑ {B = ★} Anv z p) w (i , r) =
    i , allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ＇ Y} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ‵ ι} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = B ⇒ C} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = `∀ B} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≻ le (∀⊑ {B = ★} Anv z p) w r = G-down le (∀⊑ Anv z p) w r
  𝒱-down ≻ le (∀⊑ {B = ＇ Y} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = ‵ ι} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = B ⇒ C} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = `∀ B} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≺ le (∀⊑★ p) w r = allDeadStar-down ≺ le p w r
  𝒱-down ≻ le (∀⊑★ p) w r = G-down le (∀⊑★ p) w r
  𝒱-down ≺ le (∀⊑ᴸ y Anv z p) w r = allLink-down ≺ le p w r
  𝒱-down ≻ le (∀⊑ᴸ y Anv z p) w r = allLink-down ≻ le p w r
  𝒱-down ≺ le bot-elim w ()
  𝒱-down ≻ le bot-elim w ()
  𝒱-down ≺ le bot⊑★ w ()
  𝒱-down ≻ le bot⊑★ w ()

  G-down : ∀ {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → G n p w δ Vl Vr → G n′ p w δ Vl Vr
  G-down z≤n p w r = tt
  G-down (s≤s le) ★⊑★ w {Vl = Vl} {Vr} r =
    star-down ≻ (s≤s le) w {Vl} {Vr} r
  G-down (s≤s le) ι⊑ι w r = r
  G-down (s≤s le) (X⊑Y {X = X} x) w {δ} r =
    ℰnt-down ≻ le w (leaf δ X) r
  G-down (s≤s le) (⇒⊑⇒ p q) w r = funRel-down ≻ le p q w r
  G-down (s≤s le) (∀⊑∀ p) w r = allPair-down ≻ le p w r
  G-down (s≤s le) (⇒⊑★ p q) w r = funStar-down ≻ le p q w r
  G-down (s≤s le) ι⊑★ w r = r
  G-down (s≤s le) (X⊑★ {X = X} x) w {δ} r =
    ℰnt-down ≻ (s≤s le) w (leaf δ X) r
  G-down (s≤s le) (∀⊑ {B = ★} Anv z p) w (i , r) =
    i , allOnlyG-down ≻ (s≤s le) p w r
  G-down (s≤s le) (∀⊑ {B = ＇ Y} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = ‵ ι} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = B ⇒ C} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = `∀ B} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑★ p) w r = allDeadStar-down ≻ le p w r
  G-down (s≤s le) (∀⊑ᴸ y Anv z p) w r = allLink-down ≻ le p w r
  G-down (s≤s le) bot-elim w ()
  G-down (s≤s le) bot⊑★ w ()

  ℰnt-down : ∀ d {n n′} (le : n′ ≤ n) w (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → ℰnt d n w en Vl Vr → ℰnt d n′ w en Vl Vr
  ℰnt-down d le w (sealᴸ α A D) {Vl = V ⟨ s ⟩} (is , r) =
    is , 𝒟-down d le w D r
  ℰnt-down d le w (sealᴸ α A D) {Vl = ` x₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = ƛ M₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = L₀ · M₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = Λ M₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = V₀ •} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = $ κ₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  ℰnt-down d le w (sealᴸ α A D) {Vl = blame} ()

  𝒟-down : ∀ d {n n′} (le : n′ ≤ n) w (D : RImp (ΔL w) (ΔR w)) {Vl Vr}
    → 𝒟 d n w D Vl Vr → 𝒟 d n′ w D Vl Vr
  𝒟-down d le w (sealᴿ D β B) {Vr = V ⟨ s ⟩} (is , r) =
    is , 𝒟-down d le w D r
  𝒟-down d le w (sealᴿ D β B) {Vr = ` x₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = ƛ M₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = L₀ · M₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = Λ M₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = V₀ •} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = $ κ₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒟-down d le w (sealᴿ D β B) {Vr = blame} ()
  𝒟-down d le w (tagᴿ D β) {Vr = V ⟨ c ⟩} (is , r) =
    is , 𝒟-down d le w D r
  𝒟-down d le w (tagᴿ D β) {Vr = ` x₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = ƛ M₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = L₀ · M₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = Λ M₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒟-down d le w (tagᴿ D β) {Vr = V₀ •} ()
  𝒟-down d le w (tagᴿ D β) {Vr = $ κ₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒟-down d le w (tagᴿ D β) {Vr = blame} ()
  𝒟-down d z≤n w (atom A A′ R ρl ρr) r = tt
  𝒟-down d (s≤s le) w (atom A A′ R ρl ρr) (lift r) = lift (atomDown* R le r)
  𝒟-down ≺ z≤n w (clo p δ) r = tt
  𝒟-down ≺ (s≤s le) w (clo p δ) r = 𝒱-down ≺ le p w r
  𝒟-down ≻ le w (clo p δ) r = G-down le p w r

  star-down : ∀ d {n n′} (le : n′ ≤ n) w {Vl Vr}
    → star d n w Vl Vr → star d n′ w Vl Vr
  star-down d le w {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-down d le w g r
  star-down d le w {Vl = ` x₀} ()
  star-down d le w {Vl = ƛ M₀} ()
  star-down d le w {Vl = L₀ · M₀} ()
  star-down d le w {Vl = Λ M₀} ()
  star-down d le w {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  star-down d le w {Vl = V₀ •} ()
  star-down d le w {Vl = $ κ₀} ()
  star-down d le w {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-down d le w {Vl = blame} ()
  star-down d le w {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ν̅ᶜ_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ νᶜ_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-intro ⟩} ()
  star-down d le w {Vl = W₀ ⟨ _♯_ X₀ R₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ _♭_ X₀ R₀ ⟩} ()

  starGround-down : ∀ d {n n′} (le : n′ ≤ n) w {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr → starGround d n′ w g W Vr
  starGround-down d le w (＇ X) r = ℰnt-down d le w (tag w X) r
  starGround-down d le w (‵ ι) r = r
  starGround-down d z≤n w ★⇒★ r = tt
  starGround-down d (s≤s le) w ★⇒★ r = funStar-down d le ★⊑★ ★⊑★ w r
  starGround-down d z≤n w ∀★ r = tt
  starGround-down d (s≤s le) w ∀★ r = allDeadStar-down d le ★⊑★ w r

