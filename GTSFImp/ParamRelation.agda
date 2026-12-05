{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module ParamRelation (res : Resizing) where

-- File Charter:
--   * The step-indexed Kripke logical relation for relational
--     parametricity (notes/parametricity.md, Section 4): the value
--     relation `𝒱 k w ρ A V V′` and the expression relation
--     `ℰ k w ρ A M M′`, both `Prop`-valued, at stage k, in world w
--     (`ParamWorld`), under an interpretation ρ of the type variables.
--   * An interpretation reads a variable as a name pair of the world
--     (`name`: values are seals, related through the pair's relation)
--     or semantically (`sem T T′ R`: values related by R up to inert
--     identity wrappers, reflexive casts and seal-free conversions,
--     `Close`, Section 2 of the note).
--   * The `∀` clause quantifies over arbitrary Kripke relations; the
--     quantifications over worlds and relations are in `Prop₁` and are
--     brought back to `Prop` by the resizing hypothesis `res`.
--   * Stage 0 relates everything; stage k + 1 includes stage k at the
--     truncated world, so downward closure holds by definition.  `ℰ` is
--     guarded by the left program's steps.

open import Agda.Primitive using (lzero; lsuc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Primitives using (Const; constTy)
open import Consistency
open import Conversion using (Conv↑; Conv↓; seal; id↑; id↓;
  _↦↑_; _↦↓_; `∀↑_; `∀↓_)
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
-- Weakening along store growth
------------------------------------------------------------------------

wkFin : m ≤′ m′ → Fin m → Fin m′
wkFin ≤′-refl X = X
wkFin (≤′-step p) X = suc (wkFin p X)

wkTy : m ≤′ m′ → Ty m → Ty m′
wkTy ≤′-refl A = A
wkTy (≤′-step p) A = ⇑ᵗ (wkTy p A)

wkTm : m ≤′ m′ → Term m → Term m′
wkTm ≤′-refl M = M
wkTm (≤′-step p) M = ⇑ᵗᵐ (wkTm p M)

------------------------------------------------------------------------
-- Semantic relations and interpretations
------------------------------------------------------------------------

-- a relation at every stage and world, given the two current types
SemRel : Set₁
SemRel = (k : ℕ) → ∀ {m n} → World k m n → Ty m → Ty n
  → Term m → Term n → Prop

-- R is preserved by world extension
Kripke : SemRel → Prop₁
Kripke R = ∀ k {m n m′ n′} {w : World k m n} {w′ : World k m′ n′}
  (e : w′ ⊒ w) {T T′ V V′}
  → R k w T T′ V V′
  → R k w′ (wkTy (leL e) T) (wkTy (leR e) T′)
      (wkTm (leL e) V) (wkTm (leR e) V′)

data Entry (m n : TyCtx) : Set₁ where
  name : Fin m → Fin n → Entry m n
  sem : Ty m → Ty n → SemRel → Entry m n

-- a vector, not a function, so that pointwise equal interpretations
-- are equal (no function extensionality)
Interp : TyCtx → TyCtx → TyCtx → Set₁
Interp Δ m n = Vec (Entry m n) Δ

∅ᴵ : Interp 0 m n
∅ᴵ = []

infixl 5 _,ᴵ_

_,ᴵ_ : Interp Δ m n → Entry m n → Interp (suc Δ) m n
ρ ,ᴵ E = E ∷ ρ

entryL : Entry m n → Ty m
entryL (name α α′) = ＇ α
entryL (sem T T′ R) = T

entryR : Entry m n → Ty n
entryR (name α α′) = ＇ α′
entryR (sem T T′ R) = T′

-- the left and right types of the variables
σL : Interp Δ m n → Δ ⇒ˢ m
σL ρ X = entryL (lookup ρ X)

σR : Interp Δ m n → Δ ⇒ˢ n
σR ρ X = entryR (lookup ρ X)

wkEntry : m ≤′ m′ → n ≤′ n′ → Entry m n → Entry m′ n′
wkEntry p q (name α α′) = name (wkFin p α) (wkFin q α′)
wkEntry p q (sem T T′ R) = sem (wkTy p T) (wkTy q T′) R

wkᴵ : m ≤′ m′ → n ≤′ n′ → Interp Δ m n → Interp Δ m′ n′
wkᴵ p q ρ = map (wkEntry p q) ρ

-- along a world extension
infixl 6 _↑ᴵ_

_↑ᴵ_ : ∀ {E} {w′ : Hist E m′ n′} {w : Hist E m n}
  → Interp Δ m n → w′ ⊒ w → Interp Δ m′ n′
ρ ↑ᴵ e = wkᴵ (leL e) (leR e) ρ

------------------------------------------------------------------------
-- Identity wrappers and the closure of a relation under them
------------------------------------------------------------------------

-- casts built from id, ↦ and ∀ᶜ only: refl∼ T at their type T
data Refl : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set where
  refl-id : ∀ {Δ} {μ : Env∼ Δ} {A : Ty Δ} {a : Atom A}
    → Refl (id {μ = μ} a)
  refl-↦ : ∀ {Δ} {μ : Env∼ Δ} {A A′ B B′ : Ty Δ}
      {c : flipᵐ μ ⊢ A′ ∼ A} {d : μ ⊢ B ∼ B′}
    → Refl c → Refl d → Refl (c ↦ d)
  refl-∀ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty (suc Δ)} {c : extᵐ μ ⊢ A ∼ B}
    → Refl c → Refl (∀ᶜ c)

-- conversions with no seal or unseal leaf: what 〖 α , S ↑ T 〗 and
-- makeConceal α S T are when α does not occur in T
mutual
  data SealFree↑ : ∀ {Δ} {A B : Ty Δ} → Conv↑ Δ A B → Set where
    sf-id↑ : ∀ {Δ} {A : Ty Δ} → SealFree↑ (id↑ A)
    sf-↦↑ : ∀ {Δ} {A A′ B B′ : Ty Δ} {c : Conv↓ Δ A′ A}
        {d : Conv↑ Δ B B′}
      → SealFree↓ c → SealFree↑ d → SealFree↑ (c ↦↑ d)
    sf-∀↑ : ∀ {Δ} {A B : Ty (suc Δ)} {c : Conv↑ (suc Δ) A B}
      → SealFree↑ c → SealFree↑ (`∀↑ c)

  data SealFree↓ : ∀ {Δ} {A B : Ty Δ} → Conv↓ Δ A B → Set where
    sf-id↓ : ∀ {Δ} {A : Ty Δ} → SealFree↓ (id↓ A)
    sf-↦↓ : ∀ {Δ} {A A′ B B′ : Ty Δ} {c : Conv↑ Δ A′ A}
        {d : Conv↓ Δ B B′}
      → SealFree↑ c → SealFree↓ d → SealFree↓ (c ↦↓ d)
    sf-∀↓ : ∀ {Δ} {A B : Ty (suc Δ)} {c : Conv↓ (suc Δ) A B}
      → SealFree↓ c → SealFree↓ (`∀↓ c)

-- W is V under one inert identity wrapper whose source type is T
data IdStep {m} (T : Ty m) (V : Term m) : Term m → Set where
  id-cast : ∀ {μ : Env∼ m} {A B : Ty m} {c : μ ⊢ A ∼ B}
    → A ≡ T → Refl c → Inert c → IdStep T V (V ⟨ c ⟩)
  id-reveal : ∀ {A B : Ty m} {c : Conv↑ m A B}
    → A ≡ T → SealFree↑ c → RevealValue c → IdStep T V (V ↑ c)
  id-conceal : ∀ {A B : Ty m} {c : Conv↓ m A B}
    → A ≡ T → SealFree↓ c → ConcealValue c → IdStep T V (V ↓ c)

-- the closure of P under inert identity wrappers at T (left) and T′
-- (right), any number on either side
data Close {m n} (T : Ty m) (T′ : Ty n) (P : Term m → Term n → Prop)
    : Term m → Term n → Prop where
  base : ∀ {V V′} → P V V′ → Close T T′ P V V′
  wrapL : ∀ {V W V′}
    → IdStep T V W → Close T T′ P V V′ → Close T T′ P W V′
  wrapR : ∀ {V V′ W′}
    → IdStep T′ V′ W′ → Close T T′ P V V′ → Close T T′ P V W′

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
    eq : V ≡ W ⟨ _! ⦃ Gᵍ = Gᵍ ⦄ ⦃ G∼★ = g ⦄ (idᵍ Gᵍ) ⦃ Ans = a ⦄ ⟩

-- V is U sealed at the name α
record SealAt {m} (α : Fin m) (V : Term m) : Set where
  constructor seal-view
  field
    T : Ty m
    U : Term m
    eq : V ≡ U ↓ seal α T

open Inj public
open SealAt public

------------------------------------------------------------------------
-- The relation
------------------------------------------------------------------------

-- seals at a name pair, payloads related by the pair's relation
sealedRel : ∀ {k} → World k m n → Maybe (Rel (suc k)) → Fin m → Fin n
  → Term m → Term n → Prop
sealedRel w nothing α α′ V V′ = ⊥ₚ
sealedRel w (just (r , top)) α α′ V V′ =
  ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
    top w (T s) (T s′) (U s) (U s′)

Sealed : ∀ {k} → World (suc k) m n → Fin m → Fin n
  → Term m → Term n → Prop
Sealed w α α′ = sealedRel ⌊ w ⌋ (pairOf w α α′) α α′

-- the world after one left step
stepW : ∀ {k} → StoreChange m m₁ → World k m n → World k m₁ n
stepW keep w = w
stepW (bind A) w = allocL w

stepᴵ : StoreChange m m₁ → Interp Δ m n → Interp Δ m₁ n
stepᴵ keep ρ = ρ
stepᴵ (bind A) ρ = wkᴵ (≤′-step ≤′-refl) ≤′-refl ρ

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
    𝒱 k ⌊ w ⌋ ρ (＇ X) V V′ ∧ var k w (lookup ρ X) V V′
  𝒱 (suc k) w ρ (A ⇒ B) V V′ =
    𝒱 k ⌊ w ⌋ ρ (A ⇒ B) V V′
    ∧ resize (∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
        (W : Term m′) (W′ : Term n′)
        → 𝒱 (suc k) w′ (ρ ↑ᴵ e) A W W′
        → ℰ (suc k) w′ (ρ ↑ᴵ e) B
            (wkTm (leL e) V · W) (wkTm (leR e) V′ · W′))
  𝒱 (suc k) w ρ (`∀ B) V V′ =
    𝒱 k ⌊ w ⌋ ρ (`∀ B) V V′
    ∧ resize (∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
        (T : Ty m′) (T′ : Ty n′) (R : SemRel) → Kripke R
        → ℰ (suc k) w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R) B
            (wkTm (leL e) V
              ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ])
            (wkTm (leR e) V′
              ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ]))

  -- a variable at stage k + 1
  var : (k : ℕ) → World (suc k) m n → Entry m n
    → Term m → Term n → Prop
  var k w (name α α′) V V′ = Sealed w α α′ V V′
  var k w (sem T T′ R) V V′ = Close T T′ (R (suc k) w T T′) V V′

  -- the payloads of two injections into ★ at stage k + 1
  payload : (k : ℕ) → World (suc k) m n
    → ∀ {G : Ty m} {G′ : Ty n} → Ground G → Ground G′
    → Term m → Term n → Prop
  payload k w (‵ ι) (‵ ι′) W W′ =
    ι ≐ ι′ ∧ ∃ₚ[ κ ∈ Const ] (W ≐ $ κ ∧ W′ ≐ $ κ)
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
