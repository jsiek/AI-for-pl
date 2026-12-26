module experimental.RuntimeImprecision.Intrinsic.Rows where

-- File Charter:
--   * Tests of the intrinsic version against what the proof of the
--     guarantee asks of entries.
--   * Programs P1 and C1 of notes/step2-f2-options.md: one left name
--     whose leaf and tag differ (`p1-leaf`, `p1-tag`), a tag through two
--     right names (`c1`), and a value with another path is not related
--     (`c1-other`).
--   * The stages of a type application (`core-in`, `core-out`,
--     `core-out★`) and of unsealing at a linked name (`seal-in`,
--     `seal-out`): sealing takes no step on either side, and only a core
--     that is not into `★` needs the stage of the unsealing step.
--   * Case 7: the source's new entry is the target's behind a tag
--     (`noH`), and the two worlds have the same tags (`tagEq`).
--   * The two correspondences of the cast lemma (`Shared`, `case7-src`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.HeterogeneousEquality as H using (_≅_; refl)

open import Types
open import TyStore using (TyStore)
open import Consistency using (Env∼; _‼_; X♯; _⊢_∼★; toRenameᵗ; _↪ᵗ_; id↪ᵗ;
  wk↪ᵗ; _∘↪_)
import Coercion as C
import CastTerms as CT
open import CastTerms using (Term; $; _⟨_⟩)
open import Primitives using (κℕ)
open import Reduction using (bind; applyStore)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (∀⊑ᴸ★⊥)
open import proof.LR.Desc using (⊥₁; tt)
open import proof.LR.WorldProps using (∘↪-idˡ; ∘↪-idʳ)
open import proof.LR.Relation using (Dir; ≺; ≻; IsSealᴿ)
open import experimental.RuntimeImprecision.Intrinsic.Syntax
open import experimental.RuntimeImprecision.Intrinsic.World
open import experimental.RuntimeImprecision.Intrinsic.Relation
open import experimental.RuntimeImprecision.Intrinsic.Monotone

private
  ℕ′ : ∀ {Δ} → Ty Δ
  ℕ′ = ‵ `ℕ

  three : ∀ {Δ} → Term Δ
  three = $ (κℕ 3)

  -- the mode of X, with μ in the type
  record Seals {Δ} (μ : Env∼ Δ) (X : TyVar Δ) : Set where
    constructor seals
    field mode : μ ‼ X ≡ X♯

  -- V ⟨ X ♯ R ⟩ and V ⟨ X ! ⟩
  _⟨_♯_at_⟩ : ∀ {Δ} {μ : Env∼ Δ} → Term Δ → (X : TyVar Δ) → Ty Δ
    → Seals μ X → Term Δ
  _⟨_♯_at_⟩ {μ = μ} V X R (seals m) =
    V ⟨ C._♯_ {μ = μ} X R ⦃ m ⦄ ⟩

  _⟨_!at_⟩ : ∀ {Δ} {μ : Env∼ Δ} → Term Δ → (X : TyVar Δ)
    → μ ⊢ ＇ X ∼★ → Term Δ
  _⟨_!at_⟩ {μ = μ} V X g =
    V ⟨ C._! ⦃ ＇ X ⦄ ⦃ g ⦄ (C.id {μ = μ} (＇ X)) ⦃ nonstar-X ⦄ ⟩

------------------------------------------------------------------------
-- P1: leaf and tag of one left name
------------------------------------------------------------------------

module P1 (Σ : TyStore 1) where

  leafE tagE : Entry 1 1 zero ★
  leafE = sealᴸ (clo (ι⊑★ {Φ = []} {ι = `ℕ}) [] refl refl)
  tagE = sealᴸ (tagᴿ (sealᴿ {β = zero}
    (clo (ι⊑★ {Φ = []} {ι = `ℕ}) [] refl refl)))

  w : World
  w = mkWorld 1 1 (λ { zero → tagE }) 1 pid Σ

  module _ {μ : Env∼ 1} {ν₁ ν₂ ν₃ ν₄ : Env∼ 1} (m : Seals μ zero)
      (g : ν₁ ⊢ ＇ zero ∼★) (m₁ : Seals ν₂ zero) (g₁ : ν₃ ⊢ ＇ zero ∼★)
      (gℕ : ν₄ ⊢ ℕ′ ∼★) where

    3! : Term 1
    3! = three ⟨ C._! ⦃ ‵ `ℕ ⦄ ⦃ gℕ ⦄ (C.id {μ = ν₄} (‵ `ℕ)) ⦃ nonstar-ι ⦄ ⟩

    p1-leaf : ∀ d n → ℰnt d n w leafE (three ⟨ zero ♯ ℕ′ at m ⟩) 3!
    p1-leaf ≺ zero = (refl , refl) , tt
    p1-leaf ≺ (suc n) = (refl , refl) , lift (refl , refl)
    p1-leaf ≻ zero = (refl , refl) , tt
    p1-leaf ≻ (suc n) = (refl , refl) , lift (refl , refl)

    p1-tag : ∀ d n → 𝒱 d n (★⊑★ {Φ = []}) w []
      (three ⟨ zero ♯ ℕ′ at m ⟩ ⟨ zero !at g ⟩)
      (3! ⟨ zero ♯ ★ at m₁ ⟩ ⟨ zero !at g₁ ⟩)
    p1-tag ≺ zero = (refl , refl) , refl , (refl , refl) , tt
    p1-tag ≺ (suc n) =
      (refl , refl) , refl , (refl , refl) , lift (refl , refl)
    p1-tag ≻ zero = tt
    p1-tag ≻ (suc n) =
      (refl , refl) , refl , (refl , refl) , lift (refl , refl)

------------------------------------------------------------------------
-- C1: a tag through two right names, β₁ (variable 1) and β₂ (variable 0)
------------------------------------------------------------------------

module C1 (Σ : TyStore 2) where

  tagE : Entry 1 2 zero ★
  tagE = sealᴸ
    (tagᴿ (sealᴿ {β = (suc zero)} (tagᴿ (sealᴿ {β = zero}
      (clo (ι⊑ι {Φ = []} {ι = `ℕ}) [] refl refl)))))

  w : World
  w = mkWorld 1 2 (λ { zero → tagE }) 2 pid Σ

  module _ {μ ν : Env∼ 1} {ν₁ ν₂ ν₃ ν₄ : Env∼ 2} (m : Seals μ zero)
      (g : ν ⊢ ＇ zero ∼★) (m₂ : Seals ν₁ zero) (g₂ : ν₂ ⊢ ＇ zero ∼★)
      (m₁ : Seals ν₃ (suc zero)) (g₁ : ν₄ ⊢ ＇ (suc zero) ∼★) where

    left : Term 1
    left = three ⟨ zero ♯ ℕ′ at m ⟩ ⟨ zero !at g ⟩

    inner : Term 2
    inner = three ⟨ zero ♯ ℕ′ at m₂ ⟩ ⟨ zero !at g₂ ⟩

    c1 : ∀ d n → 𝒱 d n (★⊑★ {Φ = []}) w [] left
      (inner ⟨ suc zero ♯ ★ at m₁ ⟩ ⟨ suc zero !at g₁ ⟩)
    c1 ≺ zero =
      (refl , refl) , refl , (refl , refl) , refl , (refl , refl) , tt
    c1 ≺ (suc zero) = (refl , refl) , refl , (refl , refl) , refl ,
      (refl , refl) , lift (κℕ 3 , refl , refl)
    c1 ≺ (suc (suc n)) = (refl , refl) , refl , (refl , refl) , refl ,
      (refl , refl) , lift (κℕ 3 , refl , refl)
    c1 ≻ zero = tt
    c1 ≻ (suc n) = (refl , refl) , refl , (refl , refl) , refl ,
      (refl , refl) , lift (κℕ 3 , refl , refl)

    -- the value that never passed through β₁
    c1-other : ∀ n → 𝒱 ≺ n (★⊑★ {Φ = []}) w [] left inner → ⊥
    c1-other n (_ , () , _)

------------------------------------------------------------------------
-- Stages at a type application's entry
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} where

  -- into the entry: no step on either side
  core-in : ∀ d k w {A B} (q : Φ ⊢ A ⊑ B)
      {δ : Env (ΔL w) (ΔR w) Φ} {V V′}
    → 𝒱 d k q w δ V V′ → 𝒟 d k w (clo q δ refl refl) V V′
  core-in ≺ zero w q r = tt
  core-in ≺ (suc k) w q r = 𝒱-down ≺ (n≤1+n k) q w r
  core-in ≻ zero w q r = tt
  core-in ≻ (suc k) w q {V = V} {V′} r =
    into q {V = V} {V′ = V′} r
    where
    into : ∀ {A B} (q : Φ ⊢ A ⊑ B) {δ : Env (ΔL w) (ΔR w) Φ} {V V′}
      → 𝒱 ≻ (suc k) q w δ V V′ → G (suc k) q w δ V V′
    into ★⊑★ r = r
    into ι⊑ι r = r
    into (X⊑Y x) {δ} r = 𝒱-down ≻ (n≤1+n k) (X⊑Y x) w {δ = δ} r
    into (⇒⊑⇒ p q) r = 𝒱-down ≻ (n≤1+n k) (⇒⊑⇒ p q) w r
    into (∀⊑∀ p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑∀ p) w r
    into ι⊑★ r = r
    into (X⊑★ x) r = r
    into (⇒⊑★ p q) r = r
    into (∀⊑★ p) r = r
    into (∀⊑ {B = ★} a z p) r = r
    into (∀⊑ {B = ＇ Y} a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ a z p) w r
    into (∀⊑ {B = ‵ ι} a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ a z p) w r
    into (∀⊑ {B = B ⇒ C} a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ a z p) w r
    into (∀⊑ {B = `∀ B} a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ a z p) w r
    into (∀⊑ᴸ y a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ᴸ y a z p) w r
    into bot-elim ()
    into bot⊑★ ()

  -- out of it into `★`, in `≻`: no step
  core-out★ : ∀ k w {A} (q : Φ ⊢ A ⊑ ★)
      {δ : Env (ΔL w) (ΔR w) Φ} {V V′}
    → 𝒟 ≻ (suc k) w (clo q δ refl refl) V V′ → 𝒱 ≻ (suc k) q w δ V V′
  core-out★ k w ★⊑★ r = r
  core-out★ k w ι⊑★ r = r
  core-out★ k w (X⊑★ x) r = r
  core-out★ k w (⇒⊑★ p q) r = r
  core-out★ k w (∀⊑★ p) r = r
  core-out★ k w (∀⊑ a z p) r = r
  core-out★ k w (∀⊑ᴸ y a z p) r = ⊥-elim (∀⊑ᴸ★⊥ z p)
  core-out★ k w bot⊑★ ()

  -- out of it: the counted side's unsealing step
  core-out : ∀ d k w {A B} (q : Φ ⊢ A ⊑ B)
      {δ : Env (ΔL w) (ΔR w) Φ} {V V′}
    → 𝒟 d (suc k) w (clo q δ refl refl) V V′ → 𝒱 d k q w δ V V′
  core-out ≺ k w q r = r
  core-out ≻ k w q {V = V} {V′} r =
    out q {V = V} {V′ = V′} r
    where
    out : ∀ {A B} (q : Φ ⊢ A ⊑ B) {δ : Env (ΔL w) (ΔR w) Φ} {V V′}
      → G (suc k) q w δ V V′ → 𝒱 ≻ k q w δ V V′
    out ★⊑★ r = 𝒱-down ≻ (n≤1+n k) ★⊑★ w r
    out ι⊑ι r = r
    out (X⊑Y x) r = r
    out (⇒⊑⇒ p q) r = r
    out (∀⊑∀ p) r = r
    out ι⊑★ r = 𝒱-down ≻ (n≤1+n k) ι⊑★ w r
    out (X⊑★ x) {δ} r = 𝒱-down ≻ (n≤1+n k) (X⊑★ x) w {δ = δ} r
    out (⇒⊑★ p q) r = 𝒱-down ≻ (n≤1+n k) (⇒⊑★ p q) w r
    out (∀⊑★ p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑★ p) w r
    out (∀⊑ {B = ★} a z p) r = 𝒱-down ≻ (n≤1+n k) (∀⊑ a z p) w r
    out (∀⊑ {B = ＇ Y} a z p) r = r
    out (∀⊑ {B = ‵ ι} a z p) r = r
    out (∀⊑ {B = B ⇒ C} a z p) r = r
    out (∀⊑ {B = `∀ B} a z p) r = r
    out (∀⊑ᴸ y a z p) r = r
    out bot-elim ()
    out bot⊑★ ()

------------------------------------------------------------------------
-- A linked name's seal (`Case6Var`), at one stage in both directions
------------------------------------------------------------------------

seal-in : ∀ d k w {α A B β} (D : RImp (ΔL w) (ΔR w) A B)
    {V V′} {ν : Env∼ (storeR w)}
    {A₀ B₀} {s : ν C.⊢ A₀ ⇝ B₀}
  → IsSealᴿ (ιʷ w) β B s → ℰnt d k w (sealᴸ {α = α} D) V V′
  → ℰnt d k w (sealᴸ {α = α} (sealᴿ {β = β} D)) V (V′ ⟨ s ⟩)
seal-in d k w D {V = V ⟨ c ⟩} i (is , r) = is , i , r
seal-in d k w D {V = CT.` x} i ()
seal-in d k w D {V = CT.ƛ M} i ()
seal-in d k w D {V = L CT.· M} i ()
seal-in d k w D {V = CT.Λ M} i ()
seal-in d k w D {V = CT.ν:= T ∙ L ⟨ c ⟩} i ()
seal-in d k w D {V = V CT.•} i ()
seal-in d k w D {V = $ κ} i ()
seal-in d k w D {V = L CT.⊕[ op ] M} i ()
seal-in d k w D {V = CT.blame} i ()

seal-out : ∀ d k w {α A B β} (D : RImp (ΔL w) (ΔR w) A B)
    {V V′} {ν : Env∼ (storeR w)}
    {A₀ B₀} {s : ν C.⊢ A₀ ⇝ B₀}
  → ℰnt d k w (sealᴸ {α = α} (sealᴿ {β = β} D)) V (V′ ⟨ s ⟩)
  → ℰnt d k w (sealᴸ {α = α} D) V V′
seal-out d k w D {V = V ⟨ c ⟩} (is , i , r) = is , r
seal-out d k w D {V = CT.` x} ()
seal-out d k w D {V = CT.ƛ M} ()
seal-out d k w D {V = L CT.· M} ()
seal-out d k w D {V = CT.Λ M} ()
seal-out d k w D {V = CT.ν:= T ∙ L ⟨ c ⟩} ()
seal-out d k w D {V = V CT.•} ()
seal-out d k w D {V = $ κ} ()
seal-out d k w D {V = L CT.⊕[ op ] M} ()
seal-out d k w D {V = CT.blame} ()

------------------------------------------------------------------------
-- Case 7
------------------------------------------------------------------------

-- w with the right name β only
midW : (w : World) → NewPair w → World
midW w np =
  mkWorld (ΔL w) (ΔRᴺ np)
    (λ X → atName (toRename-id-eq X) (renE id↪ᵗ (ρᴺ np) (tag w X)))
    (suc (storeR w)) (preᴺ np) (applyStore (bind (Ar np)) (ΣR w))

noH : ∀ {w} (np : NewPair w) → NewOnly (midW w np)
noH np = newOnly (Aᴺ np) (tagᴿ (sealᴿ {β = βᴺ np} (Dᴺ np)))

tagEq : ∀ w (np : NewPair w) t X
  → newTags (midW w np) id↪ᵗ t X ≡ newTags w (ρᴺ np) t X
tagEq w np t zero = refl
tagEq w np t (suc X) =
  H.≅-to-≡ (H.trans (atName-≅ _ (renE wk↪ᵗ id↪ᵗ (tag (midW w np) X)))
    (H.trans (renE-≅ wk↪ᵗ id↪ᵗ (sym (toRename-id-eq X))
        (atName-≅ (toRename-id-eq X) (renE id↪ᵗ (ρᴺ np) (tag w X))))
      (H.trans (renE-∘ wk↪ᵗ id↪ᵗ id↪ᵗ (ρᴺ np) (tag w X))
        (H.trans (ren-cong (∘↪-idʳ wk↪ᵗ) (∘↪-idˡ (ρᴺ np)))
          (H.sym (atName-≅ _ (renE wk↪ᵗ (ρᴺ np) (tag w X))))))))
  where
  ren-cong : ∀ {πL πL′} {πR πR′ : ΔR w ↪ᵗ ΔRᴺ np} → πL ≡ πL′ → πR ≡ πR′
    → renE πL πR (tag w X) ≅ renE πL′ πR′ (tag w X)
  ren-cong refl refl = refl

------------------------------------------------------------------------
-- The two correspondences of the cast lemma
------------------------------------------------------------------------

-- the source and the target interpret different correspondences, so that
-- they share their types is an equation, carried along
Shared : ∀ {Δ Δ′ ΘL ΘR} {Φs Φt : Corr Δ Δ′}
  → Env ΘL ΘR Φs → Env ΘL ΘR Φt → Set
Shared δs δt = (∀ X → δl δs X ≡ δl δt X) × (∀ Y → δr δs Y ≡ δr δt Y)

-- case 7's source: read at `gonly Φs`, with the target's right types, in
-- which the new right variable is ＇ β
case7-src : ∀ {Δ Δ′ ΘL ΘR} {Φs Φt : Corr Δ Δ′} {δs : Env ΘL ΘR Φs}
    {δt : Env ΘL ΘR Φt} {α β} (e : Entry ΘL ΘR α ★)
    (e′ : Entry ΘL ΘR α (＇ β))
  → Shared δs δt → Shared (gonly (＇ β) e δs) (pair e′ δt)
proj₁ (case7-src e e′ (hl , hr)) zero = refl
proj₁ (case7-src e e′ (hl , hr)) (suc X) = hl X
proj₂ (case7-src e e′ (hl , hr)) zero = refl
proj₂ (case7-src e e′ (hl , hr)) (suc Y) = hr Y
