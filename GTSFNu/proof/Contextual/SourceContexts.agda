module proof.Contextual.SourceContexts where

-- File Charter:
--   * Every compiled source context is a context of the cast calculus
--     (`cxt`), so equivalence in all cast contexts gives equivalence in
--     all compiled source contexts, under any binders (`≈-≃`).
--   * `plug-typed`: a compiled context with a typed term in its hole is
--     typed.  Divergence, which `≈ᶜᵗˣ` does not mention, follows: a typed
--     program of base type that converges returns a constant or blames.
--   * `free-comp-≃`: the free theorem of ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y, in
--     every compiled source context.  `free-comp-base`: at a base type
--     the two programs return one constant.

import Data.Fin as Fin
open import Data.List using ([])
open import Data.Nat using (zero)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; subst; subst₂; sym)

open import Types
open import TyStore using (TyStore)
open import TermCtx using (TermCtx)
open import Primitives using (Const)
open import Consistency using (symᶜ; ε↪ᵗ)
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import Elaborate using (compileᴱ; tyApp; dynamic-function-cast)
open import EagerCast using (eager)
open import CastTerms using (Term; Value; $; blame; renameᵗᵐ; ⟨_,_,_⟩;
  _⊢_⦂_; ⊢ƛ; ⊢·; ⊢Λ; ⊢⊕; _·_; _⟨_⟩)
import CastTerms as CT
open import Reduction using (StoreChanges; _—↠[_]_; Divergesᶜ)
open import ContextualEquivalence
open import proof.CompileTyping using (compileᴱ-typing; ⊢cast; ⊢tyApp;
  dynamic-function-cast-eager)
open import proof.Coercion using (⌈⌉-valid)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeSafety.Preservation using (multi-preservation)
open import proof.TypeSafety.Progress using (canonical-ℕ; canonical-𝔹;
  nv-const; bv-const)
open import proof.LR.FreeTheorems using (∅⊢_⦂_)
open import proof.LR.FreeComp using (CBody; cApp₂)
open import proof.Contextual.Approximation using (∅⊢-weaken)
open import proof.Contextual.Equivalence using (base-stays)
open import proof.Contextual.FreeComp using (free-comp; instance-typed)

private
  variable
    Δ Δ₀ : TyCtx

------------------------------------------------------------------------
-- Compiled source contexts as cast contexts
------------------------------------------------------------------------

⊢fun : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ ★
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⟨ ⌈ dynamic-function-cast ⌉ ⟩ ⦂ (★ ⇒ ★)
⊢fun t = CT.⊢⟨⟩ t ⌈ dynamic-function-cast ⌉
  (⌈⌉-valid dynamic-function-cast dynamic-function-cast-eager)

module _ {Γ₀ : TermCtx Δ₀} {A₀ : Ty Δ₀} where

  cxt : ∀ {Γ : TermCtx Δ} {B} → SrcCxt Γ₀ A₀ Γ B → Cxt Δ
  cxt □ = □
  cxt (ƛ C) = ƛ cxt C
  cxt (C ·ˡ⟨ e ⟩ N⊢) = cxt C ·ˡ (compileᴱ N⊢ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  cxt (L⊢ ·ʳ⟨ e ⟩ C) = compileᴱ L⊢ ·ʳ (cxt C ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  cxt (C ·★ˡ⟨ e ⟩ N⊢) =
    (cxt C ⟨ ⌈ dynamic-function-cast ⌉ ⟩) ·ˡ (compileᴱ N⊢ ⟨ ⌈ eager e ⌉ ⟩)
  cxt (L⊢ ·★ʳ⟨ e ⟩ C) =
    (compileᴱ L⊢ ⟨ ⌈ dynamic-function-cast ⌉ ⟩) ·ʳ (cxt C ⟨ ⌈ eager e ⌉ ⟩)
  cxt (Λ C) = Λ cxt C
  cxt (_•_ {B = B} C T) = ν:= T ∙ cxt C ⟨ 〖 Fin.zero , ⇑ᵗ T ↑ B 〗♯ ⟩
  cxt (⊕ˡ op C e N⊢ e′) =
    (cxt C ⟨ ⌈ eager e ⌉ ⟩) ⊕ˡ[ op ] (compileᴱ N⊢ ⟨ ⌈ eager e′ ⌉ ⟩)
  cxt (⊕ʳ op L⊢ e C e′) =
    (compileᴱ L⊢ ⟨ ⌈ eager e ⌉ ⟩) ⊕ʳ[ op ] (cxt C ⟨ ⌈ eager e′ ⌉ ⟩)

  -- the two ways to fill the hole agree
  cxt-⟪⟫ : ∀ {Γ : TermCtx Δ} {B} (C : SrcCxt Γ₀ A₀ Γ B) {Q : Term 0}
    → C ⟦ renameᵗᵐ ε↪ᵗ Q ⟧ ≡ cxt C ⟪ Q ⟫
  cxt-⟪⟫ □ = refl
  cxt-⟪⟫ (ƛ C) = cong CT.ƛ_ (cxt-⟪⟫ C)
  cxt-⟪⟫ (C ·ˡ⟨ e ⟩ N⊢) = cong (_· _) (cxt-⟪⟫ C)
  cxt-⟪⟫ (L⊢ ·ʳ⟨ e ⟩ C) = cong (λ M → _ · (M ⟨ _ ⟩)) (cxt-⟪⟫ C)
  cxt-⟪⟫ (C ·★ˡ⟨ e ⟩ N⊢) = cong (λ M → (M ⟨ _ ⟩) · _) (cxt-⟪⟫ C)
  cxt-⟪⟫ (L⊢ ·★ʳ⟨ e ⟩ C) = cong (λ M → _ · (M ⟨ _ ⟩)) (cxt-⟪⟫ C)
  cxt-⟪⟫ (Λ C) = cong CT.Λ_ (cxt-⟪⟫ C)
  cxt-⟪⟫ (_•_ {B = B} C T) = cong (λ M → tyApp M B T) (cxt-⟪⟫ C)
  cxt-⟪⟫ (⊕ˡ op C e N⊢ e′) =
    cong (λ M → (M ⟨ _ ⟩) CT.⊕[ op ] _) (cxt-⟪⟫ C)
  cxt-⟪⟫ (⊕ʳ op L⊢ e C e′) =
    cong (λ M → _ CT.⊕[ op ] (M ⟨ _ ⟩)) (cxt-⟪⟫ C)

  plug-typed : ∀ {Γ : TermCtx Δ} {B} (C : SrcCxt Γ₀ A₀ Γ B) {M : Term Δ₀}
    → Fits C M → (∀ {Σ} → ⟨ Δ₀ , Σ , Γ₀ ⟩ ⊢ M ⦂ A₀)
    → ∀ {Σ} → ⟨ Δ , Σ , Γ ⟩ ⊢ C ⟦ M ⟧ ⦂ B
  plug-typed □ f t = t
  plug-typed (ƛ C) f t = ⊢ƛ (plug-typed C f t)
  plug-typed (C ·ˡ⟨ e ⟩ N⊢) f t =
    ⊢· (plug-typed C f t) (⊢cast (compileᴱ-typing N⊢) (symᶜ e))
  plug-typed (L⊢ ·ʳ⟨ e ⟩ C) f t =
    ⊢· (compileᴱ-typing L⊢) (⊢cast (plug-typed C f t) (symᶜ e))
  plug-typed (C ·★ˡ⟨ e ⟩ N⊢) f t =
    ⊢· (⊢fun (plug-typed C f t)) (⊢cast (compileᴱ-typing N⊢) e)
  plug-typed (L⊢ ·★ʳ⟨ e ⟩ C) f t =
    ⊢· (⊢fun (compileᴱ-typing L⊢)) (⊢cast (plug-typed C f t) e)
  plug-typed (Λ C) (v , f) t = ⊢Λ v (plug-typed C f t)
  plug-typed (C • T) f t = ⊢tyApp (plug-typed C f t)
  plug-typed (⊕ˡ op C e N⊢ e′) f t =
    ⊢⊕ op (⊢cast (plug-typed C f t) e) (⊢cast (compileᴱ-typing N⊢) e′)
  plug-typed (⊕ʳ op L⊢ e C e′) f t =
    ⊢⊕ op (⊢cast (compileᴱ-typing L⊢) e) (⊢cast (plug-typed C f t) e′)

------------------------------------------------------------------------
-- Divergence
------------------------------------------------------------------------

-- a value of a base type is a constant
const-value : ∀ {ι} {Σ : TyStore Δ} {V : Term Δ}
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ ‵ ι → Value V → Σ[ κ ∈ Const ] V ≡ $ κ
const-value {ι = `ℕ} t v with canonical-ℕ v t
const-value {ι = `ℕ} t v | nv-const e = _ , e
const-value {ι = `𝔹} t v with canonical-𝔹 v t
const-value {ι = `𝔹} t v | bv-const e = _ , e

diverges-too : ∀ {ι} {P P′ : Term 0} → ∅⊢ P′ ⦂ ‵ ι
  → (∀ κ → P′ ⇓ $ κ → P ⇓ $ κ) → (P′ ⇓ blame → P ⇓ blame)
  → Divergesᶜ P → Divergesᶜ P′
diverges-too t c b div (_ , _ , χs , r , inj₂ refl) with b (_ , _ , r)
diverges-too t c b div (_ , _ , χs , r , inj₂ refl) | _ , χs′ , r′ =
  div (_ , _ , χs′ , r′ , inj₂ refl)
diverges-too t c b div (_ , _ , χs , r , inj₁ v)
    with const-value (subst (λ T → ⟨ _ , _ , [] ⟩ ⊢ _ ⦂ T) (base-stays χs)
           (multi-preservation t r)) v
diverges-too t c b div (_ , _ , χs , r , inj₁ v) | κ , refl
    with c κ (_ , _ , r)
diverges-too t c b div (_ , _ , χs , r , inj₁ v) | κ , refl | _ , χs′ , r′ =
  div (_ , _ , χs′ , r′ , inj₁ ($ κ))

------------------------------------------------------------------------
-- All cast contexts include the compiled ones
------------------------------------------------------------------------

≈-≃ : ∀ {Q Q′ : Term 0} {A} → ∅⊢ Q ⦂ A → ∅⊢ Q′ ⦂ A → Q ≈ᶜᵗˣ Q′
  → Q ≃ᶜ Q′ ⦂ A
≈-≃ {Q} {Q′} t t′ h Γ C f f′ =
  subst₂ Obs≃ (sym (cxt-⟪⟫ C)) (sym (cxt-⟪⟫ C))
    (obs≃ cs bs (mk⇔
      (diverges-too p′ (λ κ → from (cs κ)) (from bs))
      (diverges-too p (λ κ → to (cs κ)) (to bs))))
  where
  open Equivalence
  p = subst (∅⊢_⦂ _) (cxt-⟪⟫ C) (plug-typed C f (∅⊢-weaken Γ t))
  p′ = subst (∅⊢_⦂ _) (cxt-⟪⟫ C) (plug-typed C f′ (∅⊢-weaken Γ t′))
  cs = proj₁ (h (cxt C) p p′)
  bs = proj₂ (h (cxt C) p p′)

free-comp-≃ : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    {A B : Ty 0} {f a : Term 0} {m} {χs : StoreChanges 0 m} {W : Term m}
  → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
  → cApp₂ (compileᴱ M⊢) A B · f · a —↠[ χs ] W → Value W
  → cApp₂ (compileᴱ M⊢) A B · f · a ≃ᶜ f · a ⦂ B
free-comp-≃ M⊢ {A} {B} vf va tf ta r w =
  ≈-≃ (⊢· (⊢· (instance-typed M⊢ A B) tf) ta) (⊢· tf ta)
    (free-comp M⊢ vf va tf ta r w)

-- at a base type, both programs return one constant
free-comp-base : ∀ {M : G.GTerm zero}
    (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    {A : Ty 0} {ι} {f a : Term 0} {m} {χs : StoreChanges 0 m} {W : Term m}
  → Value f → Value a → ∅⊢ f ⦂ (A ⇒ ‵ ι) → ∅⊢ a ⦂ A
  → cApp₂ (compileᴱ M⊢) A (‵ ι) · f · a —↠[ χs ] W → Value W
  → Σ[ κ ∈ Const ] (W ≡ $ κ) × (f · a ⇓ $ κ)
free-comp-base M⊢ {A} {ι} {f} {a} {χs = χs} vf va tf ta r w
    with const-value (subst (λ T → ⟨ _ , _ , [] ⟩ ⊢ _ ⦂ T) (base-stays χs)
           (multi-preservation tP r)) w
  where
  tP = ⊢· (⊢· (instance-typed M⊢ A (‵ ι)) tf) ta
free-comp-base M⊢ {A} {ι} {f} {a} {χs = χs} vf va tf ta r w | κ , refl =
  κ , refl , subst (_⇓ $ κ) (renameᵗᵐ-id (f · a))
    (Equivalence.to (proj₁ (free-comp M⊢ vf va tf ta r w □
      (at (⊢· (⊢· (instance-typed M⊢ A (‵ ι)) tf) ta)) (at (⊢· tf ta))) κ)
      (_ , χs , subst (λ N → N —↠[ χs ] $ κ) (sym (renameᵗᵐ-id _)) r))
  where
  at : ∀ {N B} → ∅⊢ N ⦂ B → ∅⊢ renameᵗᵐ ε↪ᵗ N ⦂ B
  at {N} {B} = subst (∅⊢_⦂ B) (sym (renameᵗᵐ-id N))
