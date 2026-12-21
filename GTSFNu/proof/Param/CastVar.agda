{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastVar (res : Resizing) where

-- File Charter:
--   * The hypotheses of the parametricity cast lemma
--     (notes/parametricity.md, Section 7), its statement (`CastLemma`)
--     and continuation form (`castCont`).
--   * A cast c over Δ, valid in the store S, is read at the stores by
--     renaming its variables to ρ's names (`σL ρ`, `σR ρ`).
--     `Reads w ρ S` says what the cases need of the world: every
--     variable is a name pair paired in w, and the relation of the pair
--     of a variable that S binds to R reads `𝒱⟦R⟧ρ` (`Agree`).  It does
--     not mention the cast's modes.
--   * `Reads` one stage down (`Reads-⌊⌋`), in a future world
--     (`Reads-wk`), and for the body of a binder: one new name pair, at
--     a lifted store (`∀ᶜ`, `ν`; any relation, `Reads-lift`) or bound to
--     A (the binder, `ν̅`; the relation `storeA ρ A`, `Reads-bind`).
--   * A renamed cast, renamed again into a future store, is the cast
--     renamed once (`castRen`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans; subst₂)

open import Types
open import TyStore
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (Cont)
open import proof.Param.Ren res using (mkPt)
open import proof.Param.Pairs res
open import proof.LR.Frame using (cast)
open import proof.TermRename using (_≈ᶜ_; cast-∘; castPacked;
  subst-left-≈; rename-subst-left-≈; rename⇝-∘; rename⇝-cong)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

-- every variable is a name pair of w, and S's representations are
-- read by the pairs' relations
record Reads (w : World k m n) (ρ : Interp Δ m n) (S : TyStore Δ)
    : Set₁ where
  constructor reads
  field
    pairs : ∀ X → Σ (Rel k) (PairIn w (σL ρ X) (σR ρ X))
    agree : ∀ {X R} → S ∋ X ⦂ R → ∀ {r}
      → PairIn w (σL ρ X) (σR ρ X) r → Agree k r ρ R

open Reads public

Reads-⌊⌋ : ∀ {w : World (suc k) m n} {ρ : Interp Δ m n} {S}
  → Reads w ρ S → Reads ⌊ w ⌋ ρ S
Reads-⌊⌋ {k = k} {w = w} {ρ} rd = reads pr ag
  where
  pr : ∀ X → Σ (Rel k) (PairIn ⌊ w ⌋ (σL ρ X) (σR ρ X))
  pr X = proj₁ (proj₁ (pairs rd X)) , PairIn-⌊⌋ {w = w} (proj₂ (pairs rd X))
  ag : ∀ {X R} → _ ∋ X ⦂ R → ∀ {r}
    → PairIn ⌊ w ⌋ (σL ρ X) (σR ρ X) r → Agree k r ρ R
  ag {X} x pin =
    substₚ (λ r → Agree k r ρ _) (pair-unique {w = ⌊ w ⌋} (proj₂ (pr X)) pin)
      (fst (agree rd x (proj₂ (pairs rd X))))

Reads-wk : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ρ : Interp Δ m n} {S} → Reads w ρ S → Reads w′ (ρ ↑ᴵ e) S
Reads-wk {k = k} {w′ = w′} e {ρ} rd = reads pr ag
  where
  pr : ∀ X → Σ (Rel k) (PairIn w′ (σL (ρ ↑ᴵ e) X) (σR (ρ ↑ᴵ e) X))
  pr X = proj₁ (pairs rd X)
    , subst₂ (λ a b → PairIn w′ a b (proj₁ (pairs rd X)))
        (sym (σL-wk (leL e) (leR e) ρ X)) (sym (σR-wk (leL e) (leR e) ρ X))
        (PairIn-wk e (proj₂ (pairs rd X)))
  ag : ∀ {X R} → _ ∋ X ⦂ R → ∀ {r}
    → PairIn w′ (σL (ρ ↑ᴵ e) X) (σR (ρ ↑ᴵ e) X) r
    → Agree k r (ρ ↑ᴵ e) R
  ag {X} x pin =
    substₚ (λ r → Agree k r (ρ ↑ᴵ e) _)
      (pair-unique {w = w′} (proj₂ (pr X)) pin)
      (Agree-wk k (leL e) (leR e) (agree rd x (proj₂ (pairs rd X))))

module _ {w : World k m n} {ρ : Interp Δ m n} {S : TyStore Δ}
    (rd : Reads w ρ S) (r : Rel k) where

  private
    rw = Reads-wk (newPair-⊒ ⊒-refl r) rd

  -- an older variable, under the binder
  agreeSuc : ∀ {Y R B} → B ≡ ⇑ᵗ R → S ∋ Y ⦂ R → ∀ {r′}
    → PairIn (newPair w r) (σL (extᴵ ρ) (suc Y)) (σR (extᴵ ρ) (suc Y)) r′
    → Agree k r′ (extᴵ ρ) B
  agreeSuc refl x pin =
    Agree-ren k suc (mkPt (λ X → refl)) (agree rw x pin)

  pairsNew : ∀ X → Σ (Rel k)
    (PairIn (newPair w r) (σL (extᴵ ρ) X) (σR (extᴵ ρ) X))
  pairsNew zero = r , here
  pairsNew (suc Y) = pairs rw Y

  Reads-lift : Reads (newPair w r) (extᴵ ρ) (store-lift S)
  Reads-lift = reads pairsNew ag
    where
    ag : ∀ {X R} → store-lift S ∋ X ⦂ R → ∀ {r′}
      → PairIn (newPair w r) (σL (extᴵ ρ) X) (σR (extᴵ ρ) X) r′
      → Agree k r′ (extᴵ ρ) R
    ag (S-lift∋ x eq) pin = agreeSuc eq x pin

Reads-bind : ∀ {w : World k m n} {ρ : Interp Δ m n} {S : TyStore Δ}
  → Reads w ρ S → (A : Ty Δ)
  → Reads (newPair w (storeA ρ A k)) (extᴵ ρ) (store-bind S A)
Reads-bind {k = k} {w = w} {ρ} {S} rd A = reads (pairsNew rd rA) ag
  where
  rA = storeA ρ A k
  ag : ∀ {X R} → store-bind S A ∋ X ⦂ R → ∀ {r′}
    → PairIn (newPair w rA) (σL (extᴵ ρ) X) (σR (extᴵ ρ) X) r′
    → Agree k r′ (extᴵ ρ) R
  ag (Z∋ refl) pin =
    substₚ (λ r → Agree k r (extᴵ ρ) _)
      (pair-unique {w = newPair w rA} {α = zero} {α′ = zero} here pin)
      (Agree-ren k suc (mkPt (λ X → refl))
        (Agree-wk k (≼-step ≼-refl) (≼-step ≼-refl) (Agree-RA k ρ A)))
  ag (S-bind∋ x eq) pin = agreeSuc rd rA eq x pin

------------------------------------------------------------------------
-- Renamed casts
------------------------------------------------------------------------

-- the modes μ₀ of a store read μ along π (a record, so that μ₀ is
-- inferred)
record EnvAt (π : Δ ⇒ʳ m) (μ₀ : Env∼ m) (μ : Env∼ Δ) : Set where
  constructor envAt
  field at‼ : ∀ X → μ₀ ‼ π X ≡ μ ‼ X

open EnvAt public

ren⇝ : ∀ {π : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ} {A B}
  → EnvAt π μ₀ μ → μ ⊢ A ⇝ B → μ₀ ⊢ renameᵗ π A ⇝ renameᵗ π B
ren⇝ {π = π} {μ₀} e c = rename⇝ {μ′ = μ₀} π (at‼ e) c

-- a renamed cast, renamed again along π₂, is renamed once
module _ {μ : Env∼ Δ} {π : Δ ⇒ʳ m} {π₂ : m ⇒ʳ m′} {π′ : Δ ⇒ʳ m′}
    {μ₀ : Env∼ m} {ν : Env∼ m′} (h : ∀ X → π₂ (π X) ≡ π′ X)
    (e₂ : ∀ X → ν ‼ π₂ X ≡ μ₀ ‼ X) (e : EnvAt π μ₀ μ) where

  envComp : EnvAt π′ ν μ
  envComp = envAt λ X →
    trans (cong (ν ‼_) (sym (h X))) (trans (e₂ (π X)) (at‼ e X))

  castComp : ∀ {A B} (V : Term m′) (c : μ ⊢ A ⇝ B)
    → V ⟨ rename⇝ {μ′ = ν} π₂ e₂ (ren⇝ e c) ⟩ ≡ V ⟨ ren⇝ envComp c ⟩
  castComp V c = cast-∘ π π₂ π′ (at‼ e) e₂ (at‼ envComp) refl refl h c

  -- with the source retyped after each renaming (the body of `νᶜ`)
  castCompˡ : ∀ {A A₁ A₂ B} (V : Term m′) (c : μ ⊢ A ⇝ B)
    (q₁ : renameᵗ π A ≡ A₁) (q₂ : renameᵗ π₂ A₁ ≡ A₂)
    → V ⟨ subst-left-⇝ q₂
          (rename⇝ {μ′ = ν} π₂ e₂ (subst-left-⇝ q₁ (ren⇝ e c))) ⟩
      ≡ V ⟨ ren⇝ envComp c ⟩
  castCompˡ V c q₁ q₂ = cong (castPacked {μ = ν} V)
    (trans (subst-left-≈ q₂ _)
      (trans (rename-subst-left-≈ π₂ e₂ q₁ _)
        (rename⇝-∘ π π₂ π′ (at‼ e) e₂ (at‼ envComp) h c)))

-- along a pointwise-equal renaming
envCong : ∀ {π π′ : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ}
  → (∀ X → π X ≡ π′ X) → EnvAt π μ₀ μ → EnvAt π′ μ₀ μ
envCong {μ₀ = μ₀} h e =
  envAt λ X → trans (cong (μ₀ ‼_) (sym (h X))) (at‼ e X)

castCong : ∀ {π π′ : Δ ⇒ʳ m} {μ₀ : Env∼ m} {μ : Env∼ Δ} {A B}
  (h : ∀ X → π X ≡ π′ X) (e : EnvAt π μ₀ μ) (c : μ ⊢ A ⇝ B)
  → ren⇝ e c ≈ᶜ ren⇝ (envCong h e) c
castCong {π = π} {π′} h e c =
  rename⇝-cong π π′ (at‼ e) (at‼ (envCong h e)) h c

-- along a store growth
module _ {μ : Env∼ Δ} (p : m ≼ m′) {π : Δ ⇒ʳ m} {π′ : Δ ⇒ʳ m′}
    (h : ∀ X → wkFin p (π X) ≡ π′ X) {μ₀ : Env∼ m}
    (e : EnvAt π μ₀ μ) where

  envRen : EnvAt π′ (renameEnv∼ (emb p) μ₀) μ
  envRen = envComp h (renameEnv∼-preserves (emb p) μ₀) e

  castRen : ∀ {A B} (V : Term m′) (c : μ ⊢ A ⇝ B)
    → V ⟨ renameᵐ⇝ (emb p) (ren⇝ e c) ⟩ ≡ V ⟨ ren⇝ envRen c ⟩
  castRen = castComp h (renameEnv∼-preserves (emb p) μ₀) e

-- the names of ρ, weakened
wkL : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  → ∀ X → wkFin p (σL ρ X) ≡ σL (wkᴵ p q ρ) X
wkL p q ρ X = sym (σL-wk p q ρ X)

wkR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  → ∀ X → wkFin q (σR ρ X) ≡ σR (wkᴵ p q ρ) X
wkR p q ρ X = sym (σR-wk p q ρ X)

-- the names of ρ, extended by the new pair
extσL : (ρ : Interp Δ m n) → ∀ X → extᵗ (σL ρ) X ≡ σL (extᴵ ρ) X
extσL ρ zero = refl
extσL ρ (suc X) =
  sym (trans (σL-wk (≼-step ≼-refl) (≼-step ≼-refl) ρ X)
    (cong suc (wkFin-refl _)))

extσR : (ρ : Interp Δ m n) → ∀ X → extᵗ (σR ρ) X ≡ σR (extᴵ ρ) X
extσR ρ zero = refl
extσR ρ (suc X) =
  sym (trans (σR-wk (≼-step ≼-refl) (≼-step ≼-refl) ρ X)
    (cong suc (wkFin-refl _)))

-- the names of ρ, weakened and extended by the new pair
extL : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  → ∀ X → extᵗ (wkFin p) (extᵗ (σL ρ) X) ≡ σL (extᴵ (wkᴵ p q ρ)) X
extL p q ρ zero = refl
extL p q ρ (suc X) =
  sym (trans (σL-wk (≼-step ≼-refl) (≼-step ≼-refl) (wkᴵ p q ρ) X)
    (cong suc (trans (wkFin-refl _) (σL-wk p q ρ X))))

extR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n)
  → ∀ X → extᵗ (wkFin q) (extᵗ (σR ρ) X) ≡ σR (extᴵ (wkᴵ p q ρ)) X
extR p q ρ zero = refl
extR p q ρ (suc X) =
  sym (trans (σR-wk (≼-step ≼-refl) (≼-step ≼-refl) (wkᴵ p q ρ) X)
    (cong suc (trans (wkFin-refl _) (σR-wk p q ρ X))))

------------------------------------------------------------------------
-- The statement, and its continuation form
------------------------------------------------------------------------

-- the cast lemma at one cast c, valid in S
CastLemma : ∀ {μ : Env∼ Δ} {A B : Ty Δ} → TyStore Δ → μ ⊢ A ⇝ B → Prop₁
CastLemma {Δ} {μ} {A} {B} S c =
  ∀ k {m n} (w : World k m n) (ρ : Interp Δ m n) → Reads w ρ S
  → ∀ {μL : Env∼ m} {μR : Env∼ n}
    (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
  → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
  → ℰ k w ρ B (V ⟨ ren⇝ eL c ⟩) (V′ ⟨ ren⇝ eR c ⟩)

castCont : ∀ {μ : Env∼ Δ} {A B : Ty Δ} {S : TyStore Δ} (c : μ ⊢ A ⇝ B)
  → CastLemma S c
  → ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} → Reads w ρ S
  → ∀ {μL : Env∼ m} {μR : Env∼ n}
    (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ)
  → Cont k w ρ A B (cast (ren⇝ eL c)) (cast (ren⇝ eR c))
castCont c ih zero rd eL eR = tt
castCont c ih (suc k) {ρ = ρ} rd eL eR =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
    ℰ-cong refl
      (sym (castRen (leL e) (wkL (leL e) (leR e) ρ) eL V c))
      (sym (castRen (leR e) (wkR (leL e) (leR e) ρ) eR V′ c))
      (ih (suc k) w₁ (ρ ↑ᴵ e) (Reads-wk e rd)
        (envRen (leL e) (wkL (leL e) (leR e) ρ) eL)
        (envRen (leR e) (wkR (leL e) (leR e) ρ) eR) v v′ h))
  , castCont c ih k (Reads-⌊⌋ rd) eL eR

------------------------------------------------------------------------
-- Steps on both sides
------------------------------------------------------------------------

stepBoth : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {M N : Term m} {M′ N′ : Term n}
  → M —→ N → M′ —→ N′ → ℰ k ⌊ w ⌋ ρ A N N′ → ℰ (suc k) w ρ A M M′
stepBoth k {ρ = ρ} s s′ h =
  ℰ-antiL k (pure-step s)
    (ℰ-antiR k ⊒-refl (↠-step (pure-step s′) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl h))

bothBlame : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {M : Term m} {M′ : Term n}
  → M —→ blame → M′ —→ blame → ℰ (suc k) w ρ A M M′
bothBlame k s s′ =
  ℰ-antiL k (pure-step s) (ℰ-blame k (↠-step (pure-step s′) ↠-refl))
