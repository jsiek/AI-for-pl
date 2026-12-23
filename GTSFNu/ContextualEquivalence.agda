module ContextualEquivalence where

-- File Charter:
--   * Contextual equivalence, in two forms.  Programs are observed at base
--     types: the constant returned, blame, or divergence.
--   * `Q ≈ᶜᵗˣ Q′`: closed cast terms, in every context of the cast calculus
--     (`Cxt`), including ones with seals and arbitrary coercions.
--   * `Γ ⊢ M ≃ M′ ⦂ A`: terms of type A in Γ, in every compiled source
--     context (`SrcCxt`).  `M ≃ᶜ M′ ⦂ A`: closed programs, with the hole
--     under any binders.
--   * `Γ ⊢ M ≲ M′ ⦂ A`, `M ≲ᶜ M′ ⦂ A`: approximation up to blame, in the
--     same contexts.
--   * `Fits`: the body of each `Λ` above the hole is a value.

open import Data.Fin using (zero)
open import Data.List using ([]; _∷_)
open import Data.Nat using (suc)
open import Data.Product using (Σ-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Function using (_⇔_)

open import Types
open import TyStore using (store-empty)
open import TermCtx using (TermCtx; ⇑ᶜ)
open import Primitives using (Prim; primArgTy; primResultTy)
open import Consistency using (Env∼; _∼_; symᶜ; toRenameᵗ; ε↪ᵗ)
open import Coercion using (_⊢_⇝_; ⌈_⌉)
open import GradualTerms using (_∣_⊢_⦂_)
open import Elaborate using (compileᴱ; tyApp; dynamic-function-cast)
open import EagerCast using (eager)
open import CastTerms using (Term; Value; blame; $; ƛ_; Λ_; _·_; _⟨_⟩;
  _⊕[_]_; ν:=_∙_⟨_⟩; renameᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_)
open import Reduction using (StoreChanges; _—↠[_]_; Divergesᶜ)

private
  variable
    Δ Δ₀ : TyCtx

------------------------------------------------------------------------
-- All cast contexts
------------------------------------------------------------------------

infixl 7 _·ˡ_ _·ʳ_
infixl 6 _⊕ˡ[_]_ _⊕ʳ[_]_

data Cxt : TyCtx → Set where
  □ : ∀ {Δ} → Cxt Δ
  ƛ_ : ∀ {Δ} → Cxt Δ → Cxt Δ
  _·ˡ_ : ∀ {Δ} → Cxt Δ → Term Δ → Cxt Δ
  _·ʳ_ : ∀ {Δ} → Term Δ → Cxt Δ → Cxt Δ
  Λ_ : ∀ {Δ} → Cxt (suc Δ) → Cxt Δ
  ν:=_∙_⟨_⟩ : ∀ {Δ} (A : Ty Δ) → Cxt Δ → {μ : Env∼ (suc Δ)}
    {C B : Ty (suc Δ)} → μ ⊢ C ⇝ B → Cxt Δ
  _⊕ˡ[_]_ : ∀ {Δ} → Cxt Δ → Prim → Term Δ → Cxt Δ
  _⊕ʳ[_]_ : ∀ {Δ} → Term Δ → Prim → Cxt Δ → Cxt Δ
  _⟨_⟩ : ∀ {Δ} → Cxt Δ → {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Cxt Δ

infix 9 _⟪_⟫

-- C with the closed program Q in its hole
_⟪_⟫ : Cxt Δ → Term 0 → Term Δ
□ ⟪ Q ⟫ = renameᵗᵐ ε↪ᵗ Q
(ƛ C) ⟪ Q ⟫ = ƛ C ⟪ Q ⟫
(C ·ˡ M) ⟪ Q ⟫ = C ⟪ Q ⟫ · M
(L ·ʳ C) ⟪ Q ⟫ = L · C ⟪ Q ⟫
(Λ C) ⟪ Q ⟫ = Λ C ⟪ Q ⟫
(ν:= A ∙ C ⟨ c ⟩) ⟪ Q ⟫ = ν:= A ∙ C ⟪ Q ⟫ ⟨ c ⟩
(C ⊕ˡ[ op ] M) ⟪ Q ⟫ = C ⟪ Q ⟫ ⊕[ op ] M
(L ⊕ʳ[ op ] C) ⟪ Q ⟫ = L ⊕[ op ] C ⟪ Q ⟫
(C ⟨ c ⟩) ⟪ Q ⟫ = C ⟪ Q ⟫ ⟨ c ⟩

------------------------------------------------------------------------
-- Contextual equivalence, in every cast context
------------------------------------------------------------------------

infix 3 _⇓_

-- M ends in N
_⇓_ : Term 0 → (∀ {Δ} → Term Δ) → Set
M ⇓ N = Σ[ m ∈ TyCtx ] Σ[ χs ∈ StoreChanges 0 m ] (M —↠[ χs ] N {m})

infix 3 _≈ᶜᵗˣ_

_≈ᶜᵗˣ_ : Term 0 → Term 0 → Set
Q ≈ᶜᵗˣ Q′ = ∀ (C : Cxt 0) {ι}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ C ⟪ Q ⟫ ⦂ ‵ ι
  → ⟨ 0 , store-empty , [] ⟩ ⊢ C ⟪ Q′ ⟫ ⦂ ‵ ι
  → (∀ κ → (C ⟪ Q ⟫ ⇓ $ κ) ⇔ (C ⟪ Q′ ⟫ ⇓ $ κ))
    × ((C ⟪ Q ⟫ ⇓ blame) ⇔ (C ⟪ Q′ ⟫ ⇓ blame))

------------------------------------------------------------------------
-- Compiled source contexts
------------------------------------------------------------------------

infixl 7 _·ˡ⟨_⟩_ _·ʳ⟨_⟩_ _·★ˡ⟨_⟩_ _·★ʳ⟨_⟩_

-- a compiled source context of type B in Γ, whose hole has type A₀ in Γ₀
data SrcCxt {Δ₀} (Γ₀ : TermCtx Δ₀) (A₀ : Ty Δ₀) :
    ∀ {Δ} → TermCtx Δ → Ty Δ → Set where
  □ : SrcCxt Γ₀ A₀ Γ₀ A₀
  ƛ_ : ∀ {Δ} {Γ : TermCtx Δ} {A B}
    → SrcCxt Γ₀ A₀ (A ∷ Γ) B → SrcCxt Γ₀ A₀ Γ (A ⇒ B)
  _·ˡ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A A′ B M}
    → SrcCxt Γ₀ A₀ Γ (A ⇒ B) → A ∼ A′ → Δ ∣ Γ ⊢ M ⦂ A′ → SrcCxt Γ₀ A₀ Γ B
  _·ʳ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A A′ B L}
    → Δ ∣ Γ ⊢ L ⦂ A ⇒ B → A ∼ A′ → SrcCxt Γ₀ A₀ Γ A′ → SrcCxt Γ₀ A₀ Γ B
  _·★ˡ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A′ M}
    → SrcCxt Γ₀ A₀ Γ ★ → A′ ∼ ★ → Δ ∣ Γ ⊢ M ⦂ A′ → SrcCxt Γ₀ A₀ Γ ★
  _·★ʳ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A′ L}
    → Δ ∣ Γ ⊢ L ⦂ ★ → A′ ∼ ★ → SrcCxt Γ₀ A₀ Γ A′ → SrcCxt Γ₀ A₀ Γ ★
  Λ_ : ∀ {Δ} {Γ : TermCtx Δ} {A} {zero∈A : zero ∈ᵗ A}
    → SrcCxt Γ₀ A₀ (⇑ᶜ Γ) A → SrcCxt Γ₀ A₀ Γ (`∀ A)
  _•_ : ∀ {Δ} {Γ : TermCtx Δ} {B}
    → SrcCxt Γ₀ A₀ Γ (`∀ B) → (T : Ty Δ) → SrcCxt Γ₀ A₀ Γ (B [ T ]ᵗ)
  ⊕ˡ : ∀ {Δ} {Γ : TermCtx Δ} {A B M} (op : Prim)
    → SrcCxt Γ₀ A₀ Γ A → A ∼ primArgTy op → Δ ∣ Γ ⊢ M ⦂ B
    → B ∼ primArgTy op → SrcCxt Γ₀ A₀ Γ (primResultTy op)
  ⊕ʳ : ∀ {Δ} {Γ : TermCtx Δ} {A B L} (op : Prim)
    → Δ ∣ Γ ⊢ L ⦂ A → A ∼ primArgTy op → SrcCxt Γ₀ A₀ Γ B
    → B ∼ primArgTy op → SrcCxt Γ₀ A₀ Γ (primResultTy op)

module _ {Γ₀ : TermCtx Δ₀} {A₀ : Ty Δ₀} where

  infix 9 _⟦_⟧

  -- the context with M in its hole, compiled as `compileᴱ` does
  _⟦_⟧ : ∀ {Γ : TermCtx Δ} {B} → SrcCxt Γ₀ A₀ Γ B → Term Δ₀ → Term Δ
  □ ⟦ M ⟧ = M
  (ƛ C) ⟦ M ⟧ = ƛ C ⟦ M ⟧
  (C ·ˡ⟨ e ⟩ N⊢) ⟦ M ⟧ = C ⟦ M ⟧ · (compileᴱ N⊢ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  (L⊢ ·ʳ⟨ e ⟩ C) ⟦ M ⟧ = compileᴱ L⊢ · (C ⟦ M ⟧ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  (C ·★ˡ⟨ e ⟩ N⊢) ⟦ M ⟧ =
    (C ⟦ M ⟧ ⟨ ⌈ dynamic-function-cast ⌉ ⟩)
      · (compileᴱ N⊢ ⟨ ⌈ eager e ⌉ ⟩)
  (L⊢ ·★ʳ⟨ e ⟩ C) ⟦ M ⟧ =
    (compileᴱ L⊢ ⟨ ⌈ dynamic-function-cast ⌉ ⟩)
      · (C ⟦ M ⟧ ⟨ ⌈ eager e ⌉ ⟩)
  (Λ C) ⟦ M ⟧ = Λ C ⟦ M ⟧
  (_•_ {B = B} C T) ⟦ M ⟧ = tyApp (C ⟦ M ⟧) B T
  ⊕ˡ op C e N⊢ e′ ⟦ M ⟧ =
    (C ⟦ M ⟧ ⟨ ⌈ eager e ⌉ ⟩) ⊕[ op ] (compileᴱ N⊢ ⟨ ⌈ eager e′ ⌉ ⟩)
  ⊕ʳ op L⊢ e C e′ ⟦ M ⟧ =
    (compileᴱ L⊢ ⟨ ⌈ eager e ⌉ ⟩) ⊕[ op ] (C ⟦ M ⟧ ⟨ ⌈ eager e′ ⌉ ⟩)

  -- with M in the hole, the body of every Λ is a value
  Fits : ∀ {Γ : TermCtx Δ} {B} → SrcCxt Γ₀ A₀ Γ B → Term Δ₀ → Set
  Fits □ M = ⊤
  Fits (ƛ C) M = Fits C M
  Fits (C ·ˡ⟨ e ⟩ N⊢) M = Fits C M
  Fits (L⊢ ·ʳ⟨ e ⟩ C) M = Fits C M
  Fits (C ·★ˡ⟨ e ⟩ N⊢) M = Fits C M
  Fits (L⊢ ·★ʳ⟨ e ⟩ C) M = Fits C M
  Fits (Λ C) M = Value (C ⟦ M ⟧) × Fits C M
  Fits (C • T) M = Fits C M
  Fits (⊕ˡ op C e N⊢ e′) M = Fits C M
  Fits (⊕ʳ op L⊢ e C e′) M = Fits C M

------------------------------------------------------------------------
-- Approximation and equivalence, in every compiled source context
------------------------------------------------------------------------

-- what two closed programs show, when the first may blame more
record Obs≲ (P P′ : Term 0) : Set where
  constructor obs≲
  field
    const→ : ∀ κ → P ⇓ $ κ → P′ ⇓ $ κ
    const← : ∀ κ → P′ ⇓ $ κ → (P ⇓ $ κ) ⊎ (P ⇓ blame)
    blame← : P′ ⇓ blame → P ⇓ blame
    diverges→ : Divergesᶜ P → Divergesᶜ P′

-- what two closed programs show, when they show the same
record Obs≃ (P P′ : Term 0) : Set where
  constructor obs≃
  field
    const⇔ : ∀ κ → (P ⇓ $ κ) ⇔ (P′ ⇓ $ κ)
    blame⇔ : (P ⇓ blame) ⇔ (P′ ⇓ blame)
    diverges⇔ : Divergesᶜ P ⇔ Divergesᶜ P′

infix 4 _⊢_≲_⦂_ _⊢_≃_⦂_

_⊢_≲_⦂_ : TermCtx Δ → Term Δ → Term Δ → Ty Δ → Set
Γ ⊢ M ≲ M′ ⦂ A = ∀ {ι} (C : SrcCxt Γ A [] (‵ ι)) → Fits C M → Fits C M′
  → Obs≲ (C ⟦ M ⟧) (C ⟦ M′ ⟧)

_⊢_≃_⦂_ : TermCtx Δ → Term Δ → Term Δ → Ty Δ → Set
Γ ⊢ M ≃ M′ ⦂ A = ∀ {ι} (C : SrcCxt Γ A [] (‵ ι)) → Fits C M → Fits C M′
  → Obs≃ (C ⟦ M ⟧) (C ⟦ M′ ⟧)

-- closed programs, in every context: the hole may be under any binders
infix 4 _≲ᶜ_⦂_ _≃ᶜ_⦂_

_≲ᶜ_⦂_ : Term 0 → Term 0 → Ty 0 → Set
M ≲ᶜ M′ ⦂ A = ∀ {Δ} (Γ : TermCtx Δ)
  → Γ ⊢ renameᵗᵐ ε↪ᵗ M ≲ renameᵗᵐ ε↪ᵗ M′ ⦂ renameᵗ (toRenameᵗ ε↪ᵗ) A

_≃ᶜ_⦂_ : Term 0 → Term 0 → Ty 0 → Set
M ≃ᶜ M′ ⦂ A = ∀ {Δ} (Γ : TermCtx Δ)
  → Γ ⊢ renameᵗᵐ ε↪ᵗ M ≃ renameᵗᵐ ε↪ᵗ M′ ⦂ renameᵗ (toRenameᵗ ε↪ᵗ) A
