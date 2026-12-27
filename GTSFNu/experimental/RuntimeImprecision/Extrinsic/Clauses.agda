module experimental.RuntimeImprecision.Extrinsic.Clauses where

-- File Charter:
--   * The clauses of `𝒱` that eliminate a value, stated with `𝒱` and `ℰ`
--     at plain stages: `Fun`, `Pair`, `Dead` (both sides eliminate: the
--     argument is at stage k < n and the result at stage k + 1), `Only`
--     and `Link` (the left alone instantiates: the body is at stage
--     n′ ≤ n).
--   * Congruence of the clauses in the parts they read.
--   * The definition's stage-bounded relations (`𝒱<`, `ℰ<`, `𝒮≤`) are
--     there for the termination checker; the lemmas use these forms.

open import Data.Empty using (⊥-elim)
open import Data.Fin as Fin using (zero)
open import Data.Nat using (ℕ; suc; zero; _+_; _≤_; _<_; _≤′_; _<′_; ≤′-refl;
  ≤′-step)
open import Data.Nat.Properties using (s≤′s; ≤′⇒≤; ≤⇒≤′; m≤n+m; 1+n≰n;
  suc-injective)
open import Data.Product using (Σ-syntax; _,_; map₂)
open import Reduction using ([])
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Nullary using (¬_)

open import Types
open import Consistency using (wk↪ᵗ; id↪ᵗ)
open import CastTerms using (Value; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•; $; _⊕[_]_;
  _⟨_⟩; blame; renameᵗᵐ)
open import proof.LR.Precision
open import proof.LR.Steps using (none; more)
open import proof.LR.SubstLemma using (_⇔_; iff; to; from; ⇔-id; ×-⇔)
open import proof.LR.Relation using (Dir; ≺; ≻; ≤′-trans)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (
  ℰᵍ-map; 𝒱-resp; Typedᴿ-≡)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The stage-bounded relations are `𝒱` and `ℰ`
------------------------------------------------------------------------

𝒱<⇔ : ∀ d {k n} (lt : k <′ n) {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱< d lt p w δ V V′ ⇔ 𝒱 d k p w δ V V′
𝒱<⇔ d ≤′-refl p w = ⇔-id
𝒱<⇔ d (≤′-step lt) p w = 𝒱<⇔ d lt p w

𝒮≤⇔ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒮≤ d le p w δ V V′ ⇔ 𝒮 d m p w δ V V′
𝒮≤⇔ d ≤′-refl p w = ⇔-id
𝒮≤⇔ d (≤′-step le) p w = 𝒮≤⇔ d le p w

-- the body of a left-only `∀` is not a variable, and its bound variable
-- occurs in it
𝒮⇔𝒱 : ∀ d n {Φ : Corr (suc Δ) Δ′} {A A′} → NonVar A → zero ∈ᵗ A
  → (p : Φ ⊢ A ⊑ A′) → ∀ w {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒮 d n p w δ V V′ ⇔ 𝒱 d n p w δ V V′
𝒮⇔𝒱 d n a () ι⊑ι w
𝒮⇔𝒱 d n a () ι⊑★ w
𝒮⇔𝒱 d n a () ★⊑★ w
𝒮⇔𝒱 d n () z (X⊑Y x) w
𝒮⇔𝒱 d n () z (X⊑★ x) w
𝒮⇔𝒱 d n a z (⇒⊑⇒ p q) w = ⇔-id
𝒮⇔𝒱 d n a z (⇒⊑★ p q) w = ⇔-id
𝒮⇔𝒱 d n a z (∀⊑∀ p) w = ⇔-id
𝒮⇔𝒱 d n a z (∀⊑★ p) w = ⇔-id
𝒮⇔𝒱 d n a z (∀⊑ b y p) w = ⇔-id
𝒮⇔𝒱 d n a z (∀⊑ᴸ r b y p) w = ⇔-id
𝒮⇔𝒱 d n a z bot-elim w = ⇔-id
𝒮⇔𝒱 d n a z bot⊑★ w = ⇔-id

body⇔ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr (suc Δ) Δ′} {A A′}
  → NonVar A → zero ∈ᵗ A → (p : Φ ⊢ A ⊑ A′) → ∀ w
    {δ : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → leftBody d le p w δ Ml Mr ⇔ ℰ d m p w δ Ml Mr
body⇔ d {m} le a z p w =
  iff (ℰᵍ-map d m w (λ le′ w′ e V V′ r →
        to (𝒮⇔𝒱 d _ a z p w′) (to (𝒮≤⇔ d (≤′-trans le′ le) p w′) r)))
      (ℰᵍ-map d m w (λ le′ w′ e V V′ r →
        from (𝒮≤⇔ d (≤′-trans le′ le) p w′) (from (𝒮⇔𝒱 d _ a z p w′) r)))

private
  after→ : ∀ d {m k n} (le : m ≤′ suc k) (lt : k <′ n) {Φ : Corr Δ Δ′}
      {A A′} (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → after d le lt p w δ V V′ → 𝒱 d m p w δ V V′
  after→ d ≤′-refl lt p w ()
  after→ d (≤′-step le) lt p w r = to (𝒱<⇔ d (≤′-trans (s≤′s le) lt) p w) r

  →after : ∀ d {m k n} (le : m ≤′ suc k) (lt : k <′ n) → m ≤ k
    → ∀ {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
    → 𝒱 d m p w δ V V′ → after d le lt p w δ V V′
  →after d ≤′-refl lt m≤ p w r = ⊥-elim (1+n≰n m≤)
  →after d (≤′-step le) lt m≤ p w r =
    from (𝒱<⇔ d (≤′-trans (s≤′s le) lt) p w) r

  -- a step was taken, so the stage is lower
  spent : ∀ {j m k} → suc j + m ≡ suc k → m ≤ k
  spent {j} {m} eq = subst (m ≤_) (suc-injective eq) (m≤n+m m j)

-- an elimination is not a value, so it takes a step to reach one
ℰ<⇔ : ∀ d {k n} (lt : k <′ n) {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → ¬ Value Ml → ¬ Value Mr
  → ℰ< d lt p w δ Ml Mr ⇔ ℰ d (suc k) p w δ Ml Mr
ℰ<⇔ d {k} lt p w nl nr =
  iff (ℰᵍ-map d (suc k) w (λ le w′ e V V′ → after→ d le lt p w′)) (go d nl nr)
  where
  go : ∀ d → ∀ {Ml Mr} → ¬ Value Ml → ¬ Value Mr
    → ℰ d (suc k) p w _ Ml Mr → ℰ< d lt p w _ Ml Mr
  go ≺ nl nr (inj₁ r) = inj₁ r
  go ≺ nl nr (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
  go ≺ nl nr (inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , none , sr , vl , vr , a))) = ⊥-elim (nl vl)
  go ≺ nl nr (inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , more s sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , r))) =
    inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , more s sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
      →after ≺ le lt (spent eq) p _ r))
  go ≻ nl nr (inj₁ r) = inj₁ r
  go ≻ nl nr (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
  go ≻ nl nr (inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , sl , none , vl , vr , a))) = ⊥-elim (nr vr)
  go ≻ nl nr (inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , sl , more s sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok , r))) =
    inj₂ (inj₂ (_ , m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
      eq , sl , more s sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
      →after ≻ le lt (spent eq) p _ r))

------------------------------------------------------------------------
-- Stage zero
------------------------------------------------------------------------

-- the expression relation holds there: every term runs 0 steps
ℰᵍ-zero : ∀ d w {VR : VRel 0 w} {Ml Mr} → ℰᵍ d 0 w VR Ml Mr
ℰᵍ-zero ≺ w {Ml = Ml} = inj₁ (_ , [] , Ml , none)
ℰᵍ-zero ≻ w {Mr = Mr} = inj₁ (_ , [] , Mr , none)

ℰ-zero : ∀ d {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr} → ℰ d 0 p w δ Ml Mr
ℰ-zero d p w = ℰᵍ-zero d w

------------------------------------------------------------------------
-- Both sides eliminate
------------------------------------------------------------------------

Fun : Dir → ℕ → ∀ {Φ : Corr Δ Δ′} {A A′ B B′}
  → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → IRel Δ Δ′
Fun d n {A′ = A′} p q w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {k} → k < n → ∀ Wl Wr → Value Wl → Value Wr
  → 𝒱 d k p w′ (δ ↑ᴵ e) Wl Wr
  → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
  → ℰ d (suc k) q w′ (δ ↑ᴵ e)
      (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

fun⇔ : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr ⇔ Fun d n p q w δ Vl Vr
fun⇔ d n p q w =
  iff (λ f e lt Wl Wr vl vr a t →
         to (ℰ<⇔ d (≤⇒≤′ lt) q _ (λ ()) (λ ()))
           (f e (≤⇒≤′ lt) Wl Wr vl vr (from (𝒱<⇔ d (≤⇒≤′ lt) p _) a) t))
      (λ f e lt Wl Wr vl vr a t →
         from (ℰ<⇔ d lt q _ (λ ()) (λ ()))
           (f e (≤′⇒≤ lt) Wl Wr vl vr (to (𝒱<⇔ d lt p _) a) t))

Pair : Dir → ℕ → ∀ {Φ : Corr Δ Δ′} {A B} → pair Φ ⊢ A ⊑ B → IRel Δ Δ′
Pair d n p w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → (np : NewPair w′)
  → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰ d n′ p (pairW w′ np t)
      (extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))
      (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

pair⇔ : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr ⇔ Pair d n p w δ Vl Vr
pair⇔ d n p w = iff at λ f e lt np →
    map₂ (from (ℰ<⇔ d lt p _ (λ ()) (λ ()))) (f e (≤′⇒≤ lt) np)
  where
  -- the clause gives stages k + 1; at stage 0 there is nothing to show
  at : ∀ {δ Vl Vr} → allPair d n p w δ Vl Vr → Pair d n p w δ Vl Vr
  at f e {zero} le np = entryᴺ np , ℰ-zero d p _
  at f e {suc k} lt np =
    map₂ (to (ℰ<⇔ d (≤⇒≤′ lt) p _ (λ ()) (λ ()))) (f e (≤⇒≤′ lt) np)

Dead : Dir → ℕ → ∀ {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
Dead d n p w δ Vl Wr =
  ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → (np : NewPair w′)
  → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰ d n′ p (pairW w′ np t)
      (extOnlyI (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np))
      (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •)

dead⇔ : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr ⇔ Dead d n p w δ Vl Vr
dead⇔ d n p w = iff at λ f e lt np →
    map₂ (from (ℰ<⇔ d lt p _ (λ ()) (λ ()))) (f e (≤′⇒≤ lt) np)
  where
  -- the clause gives stages k + 1; at stage 0 there is nothing to show
  at : ∀ {δ Vl Vr} → allDead d n p w δ Vl Vr → Dead d n p w δ Vl Vr
  at f e {zero} le np = entryᴺ np , ℰ-zero d p _
  at f e {suc k} lt np =
    map₂ (to (ℰ<⇔ d (≤⇒≤′ lt) p _ (λ ()) (λ ()))) (f e (≤⇒≤′ lt) np)

------------------------------------------------------------------------
-- The left alone instantiates
------------------------------------------------------------------------

Only : Dir → ℕ → ∀ {Φ : Corr Δ Δ′} {A B} → only Φ ⊢ A ⊑ B → IRel Δ Δ′
Only d n p w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → (no : NewOnly w′)
  → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰ d n′ p (leftW w′ t)
      (extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)))
      (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

only⇔ : ∀ d n {Φ : Corr Δ Δ′} {A B} → NonVar A → zero ∈ᵗ A
  → (p : only Φ ⊢ A ⊑ B) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr ⇔ Only d n p w δ Vl Vr
only⇔ d n a z p w =
  iff (λ f e le no → map₂ (to (body⇔ d (≤⇒≤′ le) a z p _)) (f e (≤⇒≤′ le) no))
      (λ f e le no → map₂ (from (body⇔ d le a z p _)) (f e (≤′⇒≤ le) no))

Link : Dir → ℕ → ∀ {Φ : Corr Δ Δ′} {A B} → (Y : TyVar Δ′)
  → link Y Φ ⊢ A ⊑ B → IRel Δ Δ′
Link d n Y p w δ Vl Vr =
  ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
  → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰ d n′ p (leftW w′ t)
      (extOnlyI (entryᴸ nl) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)))
      (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

link⇔ : ∀ d n {Φ : Corr Δ Δ′} {A B Y} → NonVar A → zero ∈ᵗ A
  → (p : link Y Φ ⊢ A ⊑ B) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr ⇔ Link d n Y p w δ Vl Vr
link⇔ d n a z p w =
  iff (λ f e le nl → map₂ (to (body⇔ d (≤⇒≤′ le) a z p _)) (f e (≤⇒≤′ le) nl))
      (λ f e le nl → map₂ (from (body⇔ d le a z p _)) (f e (≤′⇒≤ le) nl))

------------------------------------------------------------------------
-- Congruence: derivations that relate the same values
------------------------------------------------------------------------

-- p₁ under δ₁ and p₂ under δ₂ relate the same values, at every stage in
-- every future
record Agrees (d : Dir) (w : World) {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {A₁ B₁ A₂ B₂}
    (p₁ : Φ₁ ⊢ A₁ ⊑ B₁) (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w))
    (p₂ : Φ₂ ⊢ A₂ ⊑ B₂) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)) : Set₁ where
  constructor agrees
  field
    at : ∀ m {w′} (e : w′ ⊒ w) {V V′}
      → 𝒱 d m p₁ w′ (δ₁ ↑ᴵ e) V V′ ⇔ 𝒱 d m p₂ w′ (δ₂ ↑ᴵ e) V V′

open Agrees public

ℰ-cong : ∀ d n w {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
    {A₁ B₁ A₂ B₂} {p₁ : Φ₁ ⊢ A₁ ⊑ B₁} {p₂ : Φ₂ ⊢ A₂ ⊑ B₂}
    {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → Agrees d w p₁ δ₁ p₂ δ₂
  → ∀ {Ml Mr} → ℰ d n p₁ w δ₁ Ml Mr ⇔ ℰ d n p₂ w δ₂ Ml Mr
ℰ-cong d n w h =
  iff (ℰᵍ-map d n w (λ le w′ e V V′ → to (at h _ e)))
      (ℰᵍ-map d n w (λ le w′ e V V′ → from (at h _ e)))

module _ {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} (d : Dir)
    where

  Agrees-↑ : ∀ {w w′} (e : w′ ⊒ w) {A₁ B₁ A₂ B₂} {p₁ : Φ₁ ⊢ A₁ ⊑ B₁}
      {p₂ : Φ₂ ⊢ A₂ ⊑ B₂} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    → Agrees d w p₁ δ₁ p₂ δ₂ → Agrees d w′ p₁ (δ₁ ↑ᴵ e) p₂ (δ₂ ↑ᴵ e)
  Agrees-↑ e {p₁ = p₁} {p₂} {δ₁} {δ₂} h = agrees λ m e′ →
    iff (λ r → 𝒱-resp d m p₂ _ (sym (↑ᴵ-trans δ₂ e′ e))
          (to (at h m (⊒-trans e′ e)) (𝒱-resp d m p₁ _ (↑ᴵ-trans δ₁ e′ e) r)))
        (λ r → 𝒱-resp d m p₁ _ (sym (↑ᴵ-trans δ₁ e′ e))
          (from (at h m (⊒-trans e′ e))
            (𝒱-resp d m p₂ _ (↑ᴵ-trans δ₂ e′ e) r)))

  module _ {n : ℕ} {w : World} {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} where

    funRel-cong : ∀ {A₁ B₁ A₂ B₂ C₁ D₁ C₂ D₂} {p₁ : Φ₁ ⊢ A₁ ⊑ B₁}
        {p₂ : Φ₂ ⊢ A₂ ⊑ B₂} {q₁ : Φ₁ ⊢ C₁ ⊑ D₁} {q₂ : Φ₂ ⊢ C₂ ⊑ D₂}
      → Agrees d w p₁ δ₁ p₂ δ₂ → Agrees d w q₁ δ₁ q₂ δ₂
      → (∀ {w′} (e : w′ ⊒ w)
           → substᵗ (δr (δ₂ ↑ᴵ e)) B₂ ≡ substᵗ (δr (δ₁ ↑ᴵ e)) B₁)
      → ∀ {Vl Vr} → funRel d n p₁ q₁ w δ₁ Vl Vr ⇔ funRel d n p₂ q₂ w δ₂ Vl Vr
    funRel-cong {p₁ = p₁} {p₂} {q₁} {q₂} hp hq ty =
      iff (λ f → from (fun⇔ d n p₂ q₂ w) λ e {k} lt Wl Wr vl vr a t →
             to (ℰ-cong d (suc k) _ (Agrees-↑ e hq))
               (to (fun⇔ d n p₁ q₁ w) f e lt Wl Wr vl vr (from (at hp k e) a)
                 (Typedᴿ-≡ (ty e) t)))
          (λ f → from (fun⇔ d n p₁ q₁ w) λ e {k} lt Wl Wr vl vr a t →
             from (ℰ-cong d (suc k) _ (Agrees-↑ e hq))
               (to (fun⇔ d n p₂ q₂ w) f e lt Wl Wr vl vr (to (at hp k e) a)
                 (Typedᴿ-≡ (sym (ty e)) t)))

    allPair-cong : ∀ {A₁ B₁ A₂ B₂} {p₁ : pair Φ₁ ⊢ A₁ ⊑ B₁}
        {p₂ : pair Φ₂ ⊢ A₂ ⊑ B₂}
      → (∀ {w′} (e : w′ ⊒ w) (np : NewPair w′) t → Agrees d (pairW w′ np t)
           p₁ (extPairI (entryᴺ np) (＇ βᴺ np) ((δ₁ ↑ᴵ e) ↑ᴾ np))
           p₂ (extPairI (entryᴺ np) (＇ βᴺ np) ((δ₂ ↑ᴵ e) ↑ᴾ np)))
      → ∀ {Vl Vr} → allPair d n p₁ w δ₁ Vl Vr ⇔ allPair d n p₂ w δ₂ Vl Vr
    allPair-cong {p₁ = p₁} {p₂} h =
      iff (λ f → from (pair⇔ d n p₂ w) λ e lt np →
             map₂ (to (ℰ-cong d _ _ (h e np _)))
               (to (pair⇔ d n p₁ w) f e lt np))
          (λ f → from (pair⇔ d n p₁ w) λ e lt np →
             map₂ (from (ℰ-cong d _ _ (h e np _)))
               (to (pair⇔ d n p₂ w) f e lt np))

    allDead-cong : ∀ {A₁ A₂} {p₁ : dead Φ₁ ⊢ A₁ ⊑ ★} {p₂ : dead Φ₂ ⊢ A₂ ⊑ ★}
      → (∀ {w′} (e : w′ ⊒ w) (np : NewPair w′) t → Agrees d (pairW w′ np t)
           p₁ (extOnlyI (entryᴺ np) ((δ₁ ↑ᴵ e) ↑ᴾ np))
           p₂ (extOnlyI (entryᴺ np) ((δ₂ ↑ᴵ e) ↑ᴾ np)))
      → ∀ {Vl Vr} → allDead d n p₁ w δ₁ Vl Vr ⇔ allDead d n p₂ w δ₂ Vl Vr
    allDead-cong {p₁ = p₁} {p₂} h =
      iff (λ f → from (dead⇔ d n p₂ w) λ e lt np →
             map₂ (to (ℰ-cong d _ _ (h e np _)))
               (to (dead⇔ d n p₁ w) f e lt np))
          (λ f → from (dead⇔ d n p₁ w) λ e lt np →
             map₂ (from (ℰ-cong d _ _ (h e np _)))
               (to (dead⇔ d n p₂ w) f e lt np))

    allOnly-cong : ∀ {A₁ B₁ A₂ B₂} (a₁ : NonVar A₁) (z₁ : zero ∈ᵗ A₁)
        (a₂ : NonVar A₂) (z₂ : zero ∈ᵗ A₂) {p₁ : only Φ₁ ⊢ A₁ ⊑ B₁}
        {p₂ : only Φ₂ ⊢ A₂ ⊑ B₂}
      → (∀ {w′} (e : w′ ⊒ w) (no : NewOnly w′) t → Agrees d (leftW w′ t)
           p₁ (extOnlyI (entryᴼ no) ((δ₁ ↑ᴵ e) ↑ᴼ no))
           p₂ (extOnlyI (entryᴼ no) ((δ₂ ↑ᴵ e) ↑ᴼ no)))
      → ∀ {Vl Vr} → allOnly d n p₁ w δ₁ Vl Vr ⇔ allOnly d n p₂ w δ₂ Vl Vr
    allOnly-cong a₁ z₁ a₂ z₂ {p₁} {p₂} h =
      iff (λ f → from (only⇔ d n a₂ z₂ p₂ w) λ e {k} le no →
             map₂ (to (ℰ-cong d k _ (h e no _)))
               (to (only⇔ d n a₁ z₁ p₁ w) f e le no))
          (λ f → from (only⇔ d n a₁ z₁ p₁ w) λ e {k} le no →
             map₂ (from (ℰ-cong d k _ (h e no _)))
               (to (only⇔ d n a₂ z₂ p₂ w) f e le no))

    allLink-cong : ∀ {A₁ B₁ A₂ B₂ Y₁ Y₂} (a₁ : NonVar A₁) (z₁ : zero ∈ᵗ A₁)
        (a₂ : NonVar A₂) (z₂ : zero ∈ᵗ A₂) {p₁ : link Y₁ Φ₁ ⊢ A₁ ⊑ B₁}
        {p₂ : link Y₂ Φ₂ ⊢ A₂ ⊑ B₂}
      → (∀ {w′} (e : w′ ⊒ w) → δr (δ₁ ↑ᴵ e) Y₁ ≡ δr (δ₂ ↑ᴵ e) Y₂)
      → (∀ {w′} (e : w′ ⊒ w) (l : Entry (suc (ΔL w′)) (ΔR w′)) t
           → Agrees d (leftW w′ t)
               p₁ (extOnlyI l (renI wk↪ᵗ id↪ᵗ (δ₁ ↑ᴵ e)))
               p₂ (extOnlyI l (renI wk↪ᵗ id↪ᵗ (δ₂ ↑ᴵ e))))
      → ∀ {Vl Vr} → allLink d n Y₁ p₁ w δ₁ Vl Vr
          ⇔ allLink d n Y₂ p₂ w δ₂ Vl Vr
    allLink-cong a₁ z₁ a₂ z₂ {p₁} {p₂} ty h =
      iff (λ f → from (link⇔ d n a₂ z₂ p₂ w) λ e {k} le nl →
             map₂ (to (ℰ-cong d k _ (h e (entryᴸ nl) _)))
               (to (link⇔ d n a₁ z₁ p₁ w) f e le
                 (NewLink-≡ (sym (ty e)) nl)))
          (λ f → from (link⇔ d n a₁ z₁ p₁ w) λ e {k} le nl →
             map₂ (from (ℰ-cong d k _ (h e (entryᴸ nl) _)))
               (to (link⇔ d n a₂ z₂ p₂ w) f e le (NewLink-≡ (ty e) nl)))

    funStar-cong : ∀ {A₁ A₂ B₁ B₂} {p₁ : Φ₁ ⊢ A₁ ⊑ ★} {p₂ : Φ₂ ⊢ A₂ ⊑ ★}
        {q₁ : Φ₁ ⊢ B₁ ⊑ ★} {q₂ : Φ₂ ⊢ B₂ ⊑ ★} {Vl}
      → (∀ {Wr} → funRel d n p₁ q₁ w δ₁ Vl Wr ⇔ funRel d n p₂ q₂ w δ₂ Vl Wr)
      → ∀ {Vr} → funStar d n p₁ q₁ w δ₁ Vl Vr ⇔ funStar d n p₂ q₂ w δ₂ Vl Vr
    funStar-cong h {Vr = Wr ⟨ c ⟩} = ×-⇔ ⇔-id h
    funStar-cong h {Vr = ` x} = iff (λ ()) (λ ())
    funStar-cong h {Vr = ƛ M} = iff (λ ()) (λ ())
    funStar-cong h {Vr = L · M} = iff (λ ()) (λ ())
    funStar-cong h {Vr = Λ M} = iff (λ ()) (λ ())
    funStar-cong h {Vr = ν:= T ∙ L ⟨ c ⟩} = iff (λ ()) (λ ())
    funStar-cong h {Vr = V •} = iff (λ ()) (λ ())
    funStar-cong h {Vr = $ κ} = iff (λ ()) (λ ())
    funStar-cong h {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
    funStar-cong h {Vr = blame} = iff (λ ()) (λ ())

    allDeadStar-cong : ∀ {A₁ A₂} {p₁ : dead Φ₁ ⊢ A₁ ⊑ ★}
        {p₂ : dead Φ₂ ⊢ A₂ ⊑ ★} {Vl}
      → (∀ {Wr} → allDead d n p₁ w δ₁ Vl Wr ⇔ allDead d n p₂ w δ₂ Vl Wr)
      → ∀ {Vr} → allDeadStar d n p₁ w δ₁ Vl Vr
          ⇔ allDeadStar d n p₂ w δ₂ Vl Vr
    allDeadStar-cong h {Vr = Wr ⟨ c ⟩} = ×-⇔ ⇔-id h
    allDeadStar-cong h {Vr = ` x} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = ƛ M} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = L · M} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = Λ M} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = ν:= T ∙ L ⟨ c ⟩} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = V •} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = $ κ} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = L ⊕[ op ] M} = iff (λ ()) (λ ())
    allDeadStar-cong h {Vr = blame} = iff (λ ()) (λ ())
