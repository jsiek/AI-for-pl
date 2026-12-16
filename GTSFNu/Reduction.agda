module Reduction where

-- File Charter:
--   * Pure and store-changing call-by-value reduction for CastTerms.
--   * Implements the ground-type cast rules of Figure 4 of "Refined
--     Criteria for Gradual Typing" and c26's rules for `ν` (lines
--     2737-2762): the binder `να:=A. L α ⟨ c ⟩` is the only rule that
--     allocates; applying a value to the newest name (`V •`) does not
--     allocate and substitutes nothing.
--   * Eagerly blames casts that introduce the empty universal; eliminating
--     that type has no rule because no closed value can inhabit it.
--   * Provides intrinsically scoped traces and actions of store changes on
--     stores, types, coercions, and terms.
--   * Defines the observations of a run that the dynamic gradual
--     guarantee (`GradualGuarantee`) states: convergence, divergence,
--     "diverges or blames", and `ConstOrInj`, the less precise value
--     where the more precise one is a constant.

import Data.Nat as Nat
import Data.Fin as Fin
open import Data.Product using (Σ-syntax; ∃-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)

open import Types
open import TyStore
open import Consistency
open import Coercion
open import Primitives
open import CastTerms

------------------------------------------------------------------------
-- Store changes
------------------------------------------------------------------------

data StoreChange : TyCtx → TyCtx → Set where
  keep : ∀ {Δ} → StoreChange Δ Δ
  bind : ∀ {Δ} → Ty Δ → StoreChange Δ (Nat.suc Δ)

applyStore : ∀ {Δ Δ′}
  → StoreChange Δ Δ′
  → TyStore Δ
  → TyStore Δ′
applyStore keep Σ = Σ
applyStore (bind A) Σ = store-bind Σ A

-- A white triangle applies one store change; a black triangle below applies
-- a sequence. Superscripts identify the object being transported.
syntax applyStore χ Σ = χ ▷ˢ Σ

applyTy : ∀ {Δ Δ′} → StoreChange Δ Δ′ → Ty Δ → Ty Δ′
applyTy keep A = A
applyTy (bind B) A = ⇑ᵗ A

syntax applyTy χ A = χ ▷ᵗ A

applyBody : ∀ {Δ Δ′}
  → StoreChange Δ Δ′
  → Ty (Nat.suc Δ)
  → Ty (Nat.suc Δ′)
applyBody keep A = A
applyBody (bind B) A = renameᵗ (extᵗ Fin.suc) A

syntax applyBody χ A = χ ▷ᵇ A

applyTerm : ∀ {Δ Δ′} → StoreChange Δ Δ′ → Term Δ → Term Δ′
applyTerm keep M = M
applyTerm (bind A) M = ⇑ᵗᵐ M

syntax applyTerm χ M = χ ▷ᵀ M

applyEnv : ∀ {Δ Δ′}
  → StoreChange Δ Δ′
  → Env∼ Δ
  → Env∼ Δ′
applyEnv keep μ = μ
applyEnv (bind A) μ = extᵐ μ

syntax applyEnv χ μ = χ ▷ᵉ μ

applyCoercion : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (χ : StoreChange Δ Δ′)
  → μ ⊢ A ⇝ B
  → χ ▷ᵉ μ ⊢ χ ▷ᵗ A ⇝ χ ▷ᵗ B
applyCoercion keep c = c
applyCoercion (bind A) c = rename⇝ Fin.suc (λ X → refl) c

syntax applyCoercion χ c = χ ▷ᶜ c

-- a mode environment and a coercion under one more binder
applyEnvᵇ : ∀ {Δ Δ′}
  → StoreChange Δ Δ′
  → Env∼ (Nat.suc Δ)
  → Env∼ (Nat.suc Δ′)
applyEnvᵇ keep μ = μ
applyEnvᵇ (bind A) (v ∷ μ) = v ∷ extᵐ μ

applyEnvᵇ-eq : ∀ {Δ} (v : Var∼) (μ : Env∼ Δ) (X : TyVar (Nat.suc Δ))
  → (v ∷ extᵐ μ) ‼ extᵗ Fin.suc X ≡ (v ∷ μ) ‼ X
applyEnvᵇ-eq v μ Fin.zero = refl
applyEnvᵇ-eq v μ (Fin.suc X) = refl

applyCoercionᵇ : ∀ {Δ Δ′} {μ : Env∼ (Nat.suc Δ)}
    {A B : Ty (Nat.suc Δ)}
  → (χ : StoreChange Δ Δ′)
  → μ ⊢ A ⇝ B
  → applyEnvᵇ χ μ ⊢ χ ▷ᵇ A ⇝ χ ▷ᵇ B
applyCoercionᵇ keep c = c
applyCoercionᵇ {μ = v ∷ μ} (bind A) c =
  rename⇝ (extᵗ Fin.suc) (applyEnvᵇ-eq v μ) c

applyVar : ∀ {Δ Δ′}
  → StoreChange Δ Δ′
  → TyVar Δ
  → TyVar Δ′
applyVar keep X = X
applyVar (bind A) X = Fin.suc X

syntax applyVar χ X = χ ▷ᵛ X

data StoreChanges : TyCtx → TyCtx → Set where
  [] : ∀ {Δ} → StoreChanges Δ Δ
  _∷_ : ∀ {Δ Δ′ Δ″}
    → StoreChange Δ Δ′
    → StoreChanges Δ′ Δ″
    → StoreChanges Δ Δ″

infixr 5 _∷_

applyStores : ∀ {Δ Δ′}
  → StoreChanges Δ Δ′
  → TyStore Δ
  → TyStore Δ′
syntax applyStores χs Σ = χs ▶ˢ Σ

applyStores [] Σ = Σ
applyStores (χ ∷ χs) Σ = χs ▶ˢ (χ ▷ˢ Σ)

applyTys : ∀ {Δ Δ′} → StoreChanges Δ Δ′ → Ty Δ → Ty Δ′
syntax applyTys χs A = χs ▶ᵗ A

applyTys [] A = A
applyTys (χ ∷ χs) A = χs ▶ᵗ (χ ▷ᵗ A)

applyTerms : ∀ {Δ Δ′} → StoreChanges Δ Δ′ → Term Δ → Term Δ′
syntax applyTerms χs M = χs ▶ᵀ M

applyTerms [] M = M
applyTerms (χ ∷ χs) M = χs ▶ᵀ (χ ▷ᵀ M)

applyEnvs : ∀ {Δ Δ′}
  → StoreChanges Δ Δ′
  → Env∼ Δ
  → Env∼ Δ′
syntax applyEnvs χs μ = χs ▶ᵉ μ

applyEnvs [] μ = μ
applyEnvs (χ ∷ χs) μ = χs ▶ᵉ (χ ▷ᵉ μ)

applyCoercions : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (χs : StoreChanges Δ Δ′)
  → μ ⊢ A ⇝ B
  → χs ▶ᵉ μ ⊢ χs ▶ᵗ A ⇝ χs ▶ᵗ B
syntax applyCoercions χs c = χs ▶ᶜ c

applyCoercions [] c = c
applyCoercions (χ ∷ χs) c = χs ▶ᶜ (χ ▷ᶜ c)

------------------------------------------------------------------------
-- Pure one-step reduction
------------------------------------------------------------------------

infix 2 _—→_

private
  variable
    Δ : TyCtx

data _—→_ : ∀ {Δ : TyCtx} → Term Δ → Term Δ → Set where

  δ-⊕ : ∀ {op κ κ′ κ″}
    → δ op κ κ′ κ″
      ---------------------------------
    → $ {Δ} κ ⊕[ op ] $ κ′ —→ $ κ″

  β : ∀ {N V : Term Δ}
    → Value V
      --------------------
    → (ƛ N) · V —→ N [ V ]

  β-id : ∀ {V : Term Δ} {μ : Env∼ Δ} {A : Ty Δ} {a : Atom A}
    → Value V
      ------------------------
    → V ⟨ id {μ = μ} a ⟩ —→ V

  β-⇒ : ∀ {V W : Term Δ} {μ : Env∼ Δ}
      {A A′ B B′ : Ty Δ}
      {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Value V
    → Value W
      --------------------------------------------
    → (V ⟨ c ↦ d ⟩) · W —→ (V · (W ⟨ c ⟩)) ⟨ d ⟩

  ground : ∀ {V : Term Δ} {μ : Env∼ Δ} {A G : Ty Δ}
      ⦃ Gᵍ : Ground G ⦄ ⦃ G∼★ : μ ⊢ G ∼★ ⦄
      {c : μ ⊢ A ⇝ G}
      ⦃ Ans : NonStar A ⦄ ⦃ Gns : NonStar G ⦄
    → Value V
    → A ≢ G
      ------------------------------------------------
    → V ⟨ c ! ⟩ —→ V ⟨ c ⟩ ⟨ ⌈ idᵍ Gᵍ ⌉ ! ⟩

  expand : ∀ {V : Term Δ} {μ : Env∼ Δ} {G B : Ty Δ}
      ⦃ Gᵍ : Ground G ⦄ ⦃ ★∼G : μ ⊢★∼ G ⦄
      {c : μ ⊢ G ⇝ B}
      ⦃ Bns : NonStar B ⦄ ⦃ Gns : NonStar G ⦄
    → Value V
    → G ≢ B
      ------------------------------------
    → V ⟨ ？ c ⟩ —→ V ⟨ ？ ⌈ idᵍ Gᵍ ⌉ ⟩ ⟨ c ⟩

  tag-untag : ∀ {V : Term Δ} {μ ν : Env∼ Δ}
      {G : Ty Δ}
      ⦃ Gᵍ : Ground G ⦄
      ⦃ G∼★ : μ ⊢ G ∼★ ⦄ ⦃ ★∼G : ν ⊢★∼ G ⦄
      ⦃ Gns : NonStar G ⦄
    → Value V
      -----------------------------------
    → V ⟨ ⌈ idᵍ Gᵍ ⌉ ! ⟩ ⟨ ？ ⌈ idᵍ Gᵍ ⌉ ⟩ —→ V

  tag-untag-bad : ∀ {V : Term Δ} {μ ν : Env∼ Δ} {G H : Ty Δ}
      ⦃ Gᵍ : Ground G ⦄ ⦃ Hᵍ : Ground H ⦄
      ⦃ G∼★ : μ ⊢ G ∼★ ⦄ ⦃ ★∼H : ν ⊢★∼ H ⦄
      ⦃ Gns : NonStar G ⦄ ⦃ Hns : NonStar H ⦄
    → Value V
    → G ≢ H
      ------------------------------------------------------------
    → V ⟨ ⌈ idᵍ Gᵍ ⌉ ! ⟩ ⟨ ？ ⌈ idᵍ Hᵍ ⌉ ⟩ —→ blame

  blame-bot-intro : ∀ {V : Term Δ} {μ : Env∼ Δ}
    → Value V
      -------------------------
    → V ⟨ bot-intro {μ = μ} ⟩ —→ blame

  -- c26's `V⟨α♯⟩⟨α♭⟩ —→ V`
  seal-unseal : ∀ {V : Term Δ} {μ ν : Env∼ Δ} {X : TyVar Δ} {R : Ty Δ}
      ⦃ m : μ ‼ X ≡ X♯ ⦄ ⦃ m′ : ν ‼ X ≡ X♯ ⦄
    → Value V
      --------------------------------------------------
    → V ⟨ _♯_ {μ = μ} X R ⦃ m ⦄ ⟩ ⟨ _♭_ {μ = ν} X R ⦃ m′ ⦄ ⟩ —→ V

  blame-·₁ : ∀ {M : Term Δ}
      ------------------
    → blame · M —→ blame

  blame-·₂ : ∀ {V : Term Δ}
    → Value V
      ------------------
    → V · blame —→ blame

  blame-⟨⟩ : ∀ {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
      ---------------------
    → blame ⟨ c ⟩ —→ blame

  blame-⊕₁ : ∀ {M : Term Δ} {op : Prim}
      --------------------------
    → blame ⊕[ op ] M —→ blame

  blame-⊕₂ : ∀ {V : Term Δ} {op : Prim}
    → Value V
      -------------------------
    → V ⊕[ op ] blame —→ blame

  -- c26's `V⟨ν̅α.c⟩ —→ να:=★. V α ⟨ c ⟩`
  β-ν̅ : ∀ {V : Term Δ} {μ : Env∼ Δ}
      {A : Ty (Nat.suc Δ)} {B : Ty Δ}
      {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B}
      ⦃ Anv : NonVar A ⦄ ⦃ z∈A : 0 ∈ᵗ A ⦄
    → Value V
    → (B≢★ : B ≢ ★)
      ---------------------------------------------
    → V ⟨ (ν̅ᶜ c) B≢★ ⟩ —→ (ν:= ★ ∙ V ⟨ c ⟩)

  blame-ν : ∀ {A : Ty Δ} {μ : Env∼ (Nat.suc Δ)}
      {C B : Ty (Nat.suc Δ)} {c : μ ⊢ C ⇝ B}
      ----------------------------
    → (ν:= A ∙ blame ⟨ c ⟩) —→ blame

  -- c26's `(ΛX.V) α —→ V[α]`: V's variable 0 is α
  β-Λ• : ∀ {V : Term (Nat.suc Δ)}
      -------------
    → (Λ V) • —→ V

  -- c26's `(V⟨∀X.c⟩) α —→ V α ⟨c[α]⟩`: c's variable 0 is α
  β-∀• : ∀ {W : Term Δ} {μ : Env∼ Δ}
      {A B : Ty (Nat.suc Δ)} {c : extᵐ μ ⊢ A ⇝ B}
    → Value W
      ---------------------------------
    → (W ⟨ ∀ᶜ c ⟩) • —→ (W •) ⟨ c ⟩

  -- c26's `(V⟨να.c⟩) α —→ V⟨c[α]⟩`
  β-ν• : ∀ {W : Term Δ} {μ : Env∼ Δ}
      {A : Ty Δ} {B : Ty (Nat.suc Δ)}
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B}
      ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : 0 ∈ᵗ B ⦄
    → Value W
    → (A≢★ : A ≢ ★)
      ---------------------------------------
    → (W ⟨ (νᶜ c) A≢★ ⟩) • —→ ⇑ᵗᵐ W ⟨ c ⟩

------------------------------------------------------------------------
-- Pure multi-step reduction
------------------------------------------------------------------------

infix 2 _—↠_
infixr 2 _—→⟨_⟩_
infix 3 _∎

data _—↠_ {Δ : TyCtx} : Term Δ → Term Δ → Set where
  _∎ : (M : Term Δ) → M —↠ M
  _—→⟨_⟩_ : (L : Term Δ) {M N : Term Δ}
    → L —→ M
    → M —↠ N
    → L —↠ N

------------------------------------------------------------------------
-- Store-changing one-step reduction and evaluation contexts
------------------------------------------------------------------------

infix 2 _—→[_]_

data _—→[_]_ : ∀ {Δ Δ′}
    → Term Δ → StoreChange Δ Δ′ → Term Δ′ → Set where

  pure-step : ∀ {Δ} {M M′ : Term Δ}
    → M —→ M′
      -----------------
    → M —→[ keep ] M′

  ξ-·₁ : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {L M : Term Δ} {L′ M′ : Term Δ′}
    → L —→[ χ ] L′
    → M′ ≡ χ ▷ᵀ M
      ----------------------------------
    → L · M —→[ χ ] L′ · M′

  ξ-·₂ : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {V M : Term Δ} {V′ M′ : Term Δ′}
    → Value V
    → M —→[ χ ] M′
    → V′ ≡ χ ▷ᵀ V
      ----------------------------------
    → V · M —→[ χ ] V′ · M′

  ξ-⟨⟩ : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {M : Term Δ} {M′ : Term Δ′} {μ : Env∼ Δ}
      {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
      {c′ : χ ▷ᵉ μ ⊢ χ ▷ᵗ A ⇝ χ ▷ᵗ B}
    → M —→[ χ ] M′
    → c′ ≡ χ ▷ᶜ c
      --------------------------
    → M ⟨ c ⟩ —→[ χ ] M′ ⟨ c′ ⟩

  ξ-⊕₁ : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {L M : Term Δ} {L′ M′ : Term Δ′} {op : Prim}
    → L —→[ χ ] L′
    → M′ ≡ χ ▷ᵀ M
      ---------------------------------
    → L ⊕[ op ] M —→[ χ ] L′ ⊕[ op ] M′

  ξ-⊕₂ : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {V M : Term Δ} {V′ M′ : Term Δ′} {op : Prim}
    → Value V
    → M —→[ χ ] M′
    → V′ ≡ χ ▷ᵀ V
      ---------------------------------
    → V ⊕[ op ] M —→[ χ ] V′ ⊕[ op ] M′

  -- c26's `E[να:=A. V α ⟨c⟩] —→ E[V α ⟨c⟩]`, allocating α := A
  ν-step : ∀ {Δ} {A : Ty Δ} {V : Term Δ} {μ : Env∼ (Nat.suc Δ)}
      {C B : Ty (Nat.suc Δ)} {c : μ ⊢ C ⇝ B}
    → Value V
      ---------------------------------------------
    → (ν:= A ∙ V ⟨ c ⟩) —→[ bind A ] (V •) ⟨ c ⟩

  ξ-ν : ∀ {Δ Δ′} {χ : StoreChange Δ Δ′}
      {L : Term Δ} {L′ : Term Δ′} {A : Ty Δ} {A′ : Ty Δ′}
      {μ : Env∼ (Nat.suc Δ)} {C B : Ty (Nat.suc Δ)}
      {c : μ ⊢ C ⇝ B}
      {c′ : applyEnvᵇ χ μ ⊢ χ ▷ᵇ C ⇝ χ ▷ᵇ B}
    → L —→[ χ ] L′
    → A′ ≡ χ ▷ᵗ A
    → c′ ≡ applyCoercionᵇ χ c
      ------------------------------------------------
    → (ν:= A ∙ L ⟨ c ⟩) —→[ χ ] (ν:= A′ ∙ L′ ⟨ c′ ⟩)

------------------------------------------------------------------------
-- Store-changing multi-step reduction
------------------------------------------------------------------------

infix 2 _—↠[_]_

data _—↠[_]_ : ∀ {Δ Δ′}
    → Term Δ → StoreChanges Δ Δ′ → Term Δ′ → Set where

  ↠-refl : ∀ {Δ} {M : Term Δ}
      -------------
    → M —↠[ [] ] M

  ↠-step : ∀ {Δ Δ′ Δ″} {M : Term Δ} {N : Term Δ′}
      {P : Term Δ″} {χ : StoreChange Δ Δ′}
      {χs : StoreChanges Δ′ Δ″}
    → M —→[ χ ] N
    → N —↠[ χs ] P
      ---------------------
    → M —↠[ χ ∷ χs ] P

infix 3 _∎[]
pattern _∎[] M = ↠-refl {M = M}

infixr 2 _—→[_]⟨_⟩_
pattern _—→[_]⟨_⟩_ L χ L—→M M—↠N =
  ↠-step {M = L} {χ = χ} L—→M M—↠N

infixr 2 _—↠[_]⟨_⟩_
_—↠[_]⟨_⟩_ : ∀ {Δ Δ′} (M : Term Δ) {N : Term Δ′}
  → (χs : StoreChanges Δ Δ′)
  → M —↠[ χs ] N
  → N —↠[ [] ] N
  → M —↠[ χs ] N
M —↠[ χs ]⟨ M↠N ⟩ (_ ∎[]) = M↠N

------------------------------------------------------------------------
-- Observations of a run (the dynamic gradual guarantee)
------------------------------------------------------------------------

-- M reaches a value or blame
Convergesᶜ : ∀ {Δ} → Term Δ → Set
Convergesᶜ {Δ} M =
  ∃[ Δ′ ] ∃[ N ] Σ[ χs ∈ StoreChanges Δ Δ′ ]
    ((M —↠[ χs ] N) × (Value N ⊎ (N ≡ blame)))

Divergesᶜ : ∀ {Δ} → Term Δ → Set
Divergesᶜ M = ¬ Convergesᶜ M

-- every term M reaches is blame or steps
DivergeOrBlameᶜ : ∀ {Δ} → Term Δ → Set
DivergeOrBlameᶜ {Δ} M =
  ∀ {Δ′} (N : Term Δ′) {χs : StoreChanges Δ Δ′}
  → M —↠[ χs ] N
  → (N ≡ blame)
    ⊎ (∃[ Δ″ ] Σ[ χ ∈ StoreChange Δ′ Δ″ ] ∃[ N′ ] (N —→[ χ ] N′))

-- the less precise program's value where the more precise one has
-- the constant κ of base type ι: κ itself, or κ injected into ★ at ι
data ConstOrInj {Θ} (ι : Base) (κ : Const) : Term Θ → Set where
  same-const : ConstOrInj ι κ ($ κ)
  injected-const : ∀ {μ : Env∼ Θ} {A : Ty Θ} {g : μ ⊢ ‵ ι ∼★}
      {c : μ ⊢ A ⇝ ‵ ι} {a : NonStar A}
    → ConstOrInj ι κ
        ($ κ ⟨ _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = g ⦄ c ⦃ Ans = a ⦄ ⟩)
