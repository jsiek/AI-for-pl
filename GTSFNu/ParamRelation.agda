{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module ParamRelation (res : Resizing) where

-- File Charter:
--   * The step-indexed Kripke logical relation for relational
--     parametricity (notes/parametricity.md, Section 4): the value
--     relation `𝒱 k w ρ A V V′` and the expression relation
--     `ℰ k w ρ A M M′`, both `Prop`-valued, at stage k, in world w
--     (`ParamWorld`), under an interpretation ρ of the type variables.
--   * An interpretation reads each type variable as a name pair: a name
--     of the left store and one of the right store.  A value at a
--     variable is a sealed value `U ⟨α ♯ T⟩`, and the payloads are
--     related, exactly, by the relation the world's pair carries
--     (`Sealed`).
--   * The `∀` clause applies the values to a new name pair (the newest
--     name on each side, `V •`), paired with an arbitrary relation
--     family; the quantifications over worlds and relations are in
--     `Prop₁` and are brought back to `Prop` by the resizing
--     hypothesis `res`.
--   * Stage 0 relates everything; stage k + 1 includes stage k at the
--     truncated world, so downward closure holds by definition.  `ℰ` is
--     guarded by the left program's steps.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Primitives using (Const; constTy)
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld

open Resizing.Resizing res

private
  variable
    Δ : TyCtx
    m n m′ n′ m₁ : TyCtx

------------------------------------------------------------------------
-- Interpretations
------------------------------------------------------------------------

-- each type variable is a name pair; a vector, not a function, so that
-- pointwise equal interpretations are equal (no function
-- extensionality)
Interp : TyCtx → TyCtx → TyCtx → Set
Interp Δ m n = Vec (Fin m × Fin n) Δ

∅ᴵ : Interp 0 m n
∅ᴵ = []

-- the left and right names of the variables
σL : Interp Δ m n → Δ ⇒ʳ m
σL ρ X = proj₁ (lookup ρ X)

σR : Interp Δ m n → Δ ⇒ʳ n
σR ρ X = proj₂ (lookup ρ X)

wkᴵ : m ≼ m′ → n ≼ n′ → Interp Δ m n → Interp Δ m′ n′
wkᴵ p q ρ = map (λ αs → wkFin p (proj₁ αs) , wkFin q (proj₂ αs)) ρ

-- along a world extension
infixl 6 _↑ᴵ_

_↑ᴵ_ : ∀ {E} {w′ : WorldOf E m′ n′} {w : WorldOf E m n}
  → Interp Δ m n → w′ ⊒ w → Interp Δ m′ n′
ρ ↑ᴵ e = wkᴵ (leL e) (leR e) ρ

-- one allocation on each side, and the new variable read as the new
-- names (variable 0 of each store)
extᴵ : Interp Δ m n → Interp (suc Δ) (suc m) (suc n)
extᴵ ρ = (zero , zero) ∷ wkᴵ (≼-step ≼-refl) (≼-step ≼-refl) ρ

------------------------------------------------------------------------
-- Shapes of values
------------------------------------------------------------------------

-- V is W injected into ★ at the ground G
record Inj {m} (V : Term m) : Set where
  constructor inj-view
  field
    {μ} : Env∼ m
    {G} : Ty m
    Gᵍ : Ground G
    g : μ ⊢ G ∼★
    a : NonStar G
    W : Term m
    eq : V ≡ W ⟨ _! ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = g ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Ans = a ⦄ ⟩

-- V is U sealed at the name α, with representation T
record SealAt {m} (α : Fin m) (V : Term m) : Set where
  constructor seal-view
  field
    {μ} : Env∼ m
    T : Ty m
    U : Term m
    md : μ ‼ α ≡ X♯
    eq : V ≡ U ⟨ _♯_ {μ = μ} α T ⦃ md ⦄ ⟩

open Inj public
open SealAt public

------------------------------------------------------------------------
-- The relation
------------------------------------------------------------------------

-- seals at a name pair, payloads related by the pair's relation, read
-- at the truncated world
Sealed : ∀ {k} → World (suc k) m n → Fin m → Fin n
  → Term m → Term n → Prop
Sealed {k = k} w α α′ V V′ = resize
  (∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
    ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
        it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′)))

-- the world of a `∀` clause: one allocation on each side, the new
-- names paired with r
newPair : ∀ {k} → World k m n → Rel k → World k (suc m) (suc n)
newPair w r = pairW (allocR (allocL w)) zero zero r (fresh-new w)

-- the world after one left step
stepW : ∀ {k} → StoreChange m m₁ → World k m n → World k m₁ n
stepW keep w = w
stepW (bind A) w = allocL w

stepᴵ : StoreChange m m₁ → Interp Δ m n → Interp Δ m₁ n
stepᴵ keep ρ = ρ
stepᴵ (bind A) ρ = wkᴵ (≼-step ≼-refl) ≼-refl ρ

mutual
  𝒱 : (k : ℕ) → World k m n → Interp Δ m n → Ty Δ
    → Term m → Term n → Prop
  𝒱 zero w ρ A V V′ = ⊤ₚ
  𝒱 (suc k) w ρ (‵ ι) V V′ =
    𝒱 k ⌊ w ⌋ ρ (‵ ι) V V′
    ∧ ∃ₚ[ κ ∈ Const ] (V ≐ $ κ ∧ V′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι)
  𝒱 (suc k) w ρ ★ V V′ =
    𝒱 k ⌊ w ⌋ ρ ★ V V′
    ∧ ∃ₚ[ i ∈ Inj V ] ∃ₚ[ i′ ∈ Inj V′ ]
        payload k w (Gᵍ i) (Gᵍ i′) (W i) (W i′)
  𝒱 (suc k) w ρ (＇ X) V V′ =
    𝒱 k ⌊ w ⌋ ρ (＇ X) V V′ ∧ Sealed w (σL ρ X) (σR ρ X) V V′
  𝒱 (suc k) w ρ (A ⇒ B) V V′ =
    𝒱 k ⌊ w ⌋ ρ (A ⇒ B) V V′
    ∧ resize (∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
        (W : Term m′) (W′ : Term n′) → Value W → Value W′
        → 𝒱 (suc k) w′ (ρ ↑ᴵ e) A W W′
        → ℰ (suc k) w′ (ρ ↑ᴵ e) B
            (wkTm (leL e) V · W) (wkTm (leR e) V′ · W′))
  𝒱 (suc k) w ρ (`∀ B) V V′ =
    𝒱 k ⌊ w ⌋ ρ (`∀ B) V V′
    ∧ resize (∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
        (r : Rel (suc k))
        → ℰ (suc k) (newPair w′ r) (extᴵ (ρ ↑ᴵ e)) B
            (wkTm (leL e) V •) (wkTm (leR e) V′ •))

  -- the payloads of two injections into ★ at stage k + 1
  payload : (k : ℕ) → World (suc k) m n
    → ∀ {G : Ty m} {G′ : Ty n} → Ground G → Ground G′
    → Term m → Term n → Prop
  payload k w (‵ ι) (‵ ι′) W W′ =
    ι ≐ ι′ ∧ ∃ₚ[ κ ∈ Const ] (W ≐ $ κ ∧ W′ ≐ $ κ ∧ constTy {0} κ ≐ ‵ ι)
  payload k w (‵ ι) ★⇒★ W W′ = ⊥ₚ
  payload k w (‵ ι) ∀★ W W′ = ⊥ₚ
  payload k w (‵ ι) (＇ α′) W W′ = ⊥ₚ
  payload k w ★⇒★ (‵ ι′) W W′ = ⊥ₚ
  payload k w ★⇒★ ★⇒★ W W′ = 𝒱 k ⌊ w ⌋ ∅ᴵ (★ ⇒ ★) W W′
  payload k w ★⇒★ ∀★ W W′ = ⊥ₚ
  payload k w ★⇒★ (＇ α′) W W′ = ⊥ₚ
  payload k w ∀★ (‵ ι′) W W′ = ⊥ₚ
  payload k w ∀★ ★⇒★ W W′ = ⊥ₚ
  payload k w ∀★ ∀★ W W′ = 𝒱 k ⌊ w ⌋ ∅ᴵ (`∀ ★) W W′
  payload k w ∀★ (＇ α′) W W′ = ⊥ₚ
  payload k w (＇ α) (‵ ι′) W W′ = ⊥ₚ
  payload k w (＇ α) ★⇒★ W W′ = ⊥ₚ
  payload k w (＇ α) ∀★ W W′ = ⊥ₚ
  payload k w (＇ α) (＇ α′) W W′ = Sealed w α α′ W W′

  ℰ : (k : ℕ) → World k m n → Interp Δ m n → Ty Δ
    → Term m → Term n → Prop
  ℰ zero w ρ A M M′ = ⊤ₚ
  ℰ {m = m} {n = n} (suc k) w ρ A M M′ =
    -- a value: the right program reaches a related value
    (Value M → resize
      (∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
       ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
        (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)))
    -- blame: the right program blames
    ∧ (M ≡ blame
       → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∥ M′ —↠[ χs ] blame ∥)
    -- a step: the rest, one stage down
    ∧ (∀ {m₁} (χ : StoreChange m m₁) (M₁ : Term m₁)
       → M —→[ χ ] M₁
       → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) A M₁ M′)
