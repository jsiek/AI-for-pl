module FreeTheorems where

-- File Charter:
--   * Free theorems of closed compiled source programs F, each a thin
--     wrapper around a proof from the relation of the dynamic gradual
--     guarantee (notes/one-relation.md).  No hypothesis is needed.
--   * A type application is the elaborator's binder
--     `tyApp F B A = να:=A. F α ⟨c⟩`.  Every theorem holds at every type A
--     and assumes that the instance returns a value (or blames, where it
--     says so).  Arguments are any values of the cast calculus.
--   * Three definitions are in `proof/`: `∅⊢ M ⦂ A` (M is typed, closed, in
--     the empty store) and `IsTm a W` (W is the closed term a, renamed into
--     the store of the run) in `proof.LR.FreeTheorems`; `Proxied A a W` (W
--     is a under zero or more reflexive proxies of type A ⇝ A) in
--     `proof.LR.FreeK`.
--   * `free-id`, `free-id-blames`, `free-id-⊑` (`∀X. X ⇒ X`), `free-const`
--     (`∀X. X ⇒ ι`), `free-choice` (`∀X. X ⇒ X ⇒ X`), `free-empty` (`∀X. X`),
--     `free-iter-id` (`∀X. (X ⇒ X) ⇒ X ⇒ X`), `free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`):
--     what an instance returns, and what the instance at any other type
--     then returns.
--   * `free-id-≃`, `free-const-≃`, `free-choice-≃`: the instance is
--     contextually equivalent to its argument, a constant, or one of its
--     arguments, in every compiled context, under any binders.
--   * `free-comp` (`∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`): F [A] [B] f a is contextually
--     equivalent to f a, in every compiled context, under any binders.
--     `free-comp-cast`: in every context of the cast calculus.
--     `free-comp-base`: at a base type both return one constant.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types using (Ty; Base; ★; ＇_; ‵_; _⇒_; `∀; ⇑ᵗ)
open import Primitives using (Const)
open import GradualTerms as G using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
import Imprecision as I
open import CastTerms using (Term; Value; blame; _·_; ƛ_; `_; $)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Elaborate using (compileᴱ; tyApp)
open import ContextualEquivalence using (_⇓_; _≈ᶜᵗˣ_; _≃ᶜ_⦂_)
import proof.LR.FreeTheorems as Free
open Free using (∅⊢_⦂_; IsTm)
import proof.LR.FreeIter as Iter
import proof.LR.FreeK as K
open K using (Proxied)
import proof.Contextual.Running as Run
import proof.Contextual.FreeComp as Comp
import proof.Contextual.SourceContexts as Source

free-id : ∀ {F : GTerm 0} {A A′ : Ty 0} {a a′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → Value a → Value a′ → ∅⊢ a′ ⦂ A′
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · a —↠[ χs ] W → Value W
  → IsTm a W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A′ · a′ —↠[ χs′ ] W′)
          × Value W′ × IsTm a′ W′)
free-id = Free.ident

free-id-blames : ∀ {F : GTerm 0} {A A′ : Ty 0} {a a′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → Value a → Value a′ → ∅⊢ a′ ⦂ A′
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A′ · a′ —↠[ χs ] blame
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · a ⇓ blame
free-id-blames = Free.ident-blames

-- against a less precise program of type ★ ⇒ ★
free-id-⊑ : ∀ {μ : I.ImpEnv 0} {F F′ : GTerm 0}
    {i : μ I.⊢ `∀ (＇ zero ⇒ ＇ zero) ⊑ ★ ⇒ ★}
  → μ ∣ [] ⊢ᴳ F ⊑ F′ ⦂ `∀ (＇ zero ⇒ ＇ zero) ⊑ ★ ⇒ ★ ∶ i
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)) (F′⊢ : 0 ∣ [] ⊢ F′ ⦂ ★ ⇒ ★)
  → ∀ {A : Ty 0} {a v : Term 0} {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
  → Value a → Value v → ∅⊢ v ⦂ ★
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · a —↠[ χs ] W → Value W
  → IsTm a W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((compileᴱ F′⊢ · v —↠[ χs′ ] W′) × Value W′ × IsTm v W′)
free-id-⊑ = Free.ident-⊑

free-const : ∀ {F : GTerm 0} {ι : Base} {A A′ : Ty 0} {a a′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ‵ ι))
  → Value a → Value a′ → ∅⊢ a′ ⦂ A′
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ‵ ι) A · a —↠[ χs ] W → Value W
  → Σ[ κ ∈ Const ] (W ≡ $ κ)
      × (tyApp (compileᴱ F⊢) (＇ zero ⇒ ‵ ι) A′ · a′ ⇓ $ κ)
free-const = Free.const

free-choice : ∀ {F : GTerm 0} {A A′ : Ty 0} {a a′ b b′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero ⇒ ＇ zero))
  → Value a → Value b → Value a′ → Value b′ → ∅⊢ a′ ⦂ A′ → ∅⊢ b′ ⦂ A′
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A · a · b —↠[ χs ] W
  → Value W
  → Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
      ((tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A′ · a′ · b′
          —↠[ χs′ ] W′)
        × Value W′ × ((IsTm a W × IsTm a′ W′) ⊎ (IsTm b W × IsTm b′ W′)))
free-choice = Free.choice

free-empty : ∀ {F : GTerm 0} {A : Ty 0} {m : ℕ} {χs : StoreChanges 0 m}
    {W : Term m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero))
  → tyApp (compileᴱ F⊢) (＇ zero) A —↠[ χs ] W → Value W → ⊥
free-empty = Free.empty-∀

free-iter-id : ∀ {F : GTerm 0}
    (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero))
    {A A′ : Ty 0} {z z′ : Term 0} {m : ℕ} {χs : StoreChanges 0 m}
    {W : Term m}
  → Value z → Value z′ → ∅⊢ z′ ⦂ A′
  → tyApp (compileᴱ F⊢) ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero) A
      · (ƛ (` 0)) · z —↠[ χs ] W
  → Value W
  → IsTm z W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((tyApp (compileᴱ F⊢) ((＇ zero ⇒ ＇ zero) ⇒ ＇ zero ⇒ ＇ zero) A′
            · (ƛ (` 0)) · z′ —↠[ χs′ ] W′)
          × Value W′ × IsTm z′ W′)
free-iter-id = Iter.iter-id

-- F [ A ] [ B ] for F of type ∀X. ∀Y. X ⇒ Y ⇒ X
kInst : Term 0 → Ty 0 → Ty 0 → Term 0
kInst F A B = tyApp (tyApp F (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero)) A)
  (⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A) B

free-k : ∀ {F : GTerm 0}
    (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero)))
    {A A′ B B′ : Ty 0} {a a′ b b′ : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value a → Value b
  → Value a′ → Value b′ → ∅⊢ a′ ⦂ A′ → ∅⊢ b′ ⦂ B′
  → kInst (compileᴱ F⊢) A B · a · b —↠[ χs ] W → Value W
  → Proxied A a W
    × Σ[ n ∈ ℕ ] Σ[ χs′ ∈ StoreChanges 0 n ] Σ[ W′ ∈ Term n ]
        ((kInst (compileᴱ F⊢) A′ B′ · a′ · b′ —↠[ χs′ ] W′)
          × Value W′ × Proxied A′ a′ W′)
free-k = K.k

------------------------------------------------------------------------
-- As contextual equivalences
------------------------------------------------------------------------

free-id-≃ : ∀ {F a : GTerm 0} {A : Ty 0} (a⊢ : 0 ∣ [] ⊢ a ⦂ A) → G.Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero))
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · compileᴱ a⊢ —↠[ χs ] W
  → Value W
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) A · compileᴱ a⊢
      ≃ᶜ compileᴱ a⊢ ⦂ A
free-id-≃ = Run.free-id-≃

free-const-≃ : ∀ {F a : GTerm 0} {A : Ty 0} (a⊢ : 0 ∣ [] ⊢ a ⦂ A)
  → G.Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m} {ι : Base}
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ‵ ι))
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ‵ ι) A · compileᴱ a⊢ —↠[ χs ] W
  → Value W
  → Σ[ κ ∈ Const ]
      (tyApp (compileᴱ F⊢) (＇ zero ⇒ ‵ ι) A · compileᴱ a⊢ ≃ᶜ $ κ ⦂ ‵ ι)
free-const-≃ = Run.free-const-≃

free-choice-≃ : ∀ {F a b : GTerm 0} {A : Ty 0} (a⊢ : 0 ∣ [] ⊢ a ⦂ A)
  → G.Value a
  → ∀ {m} {χs : StoreChanges 0 m} {W : Term m}
  → (b⊢ : 0 ∣ [] ⊢ b ⦂ A) → G.Value b
  → (F⊢ : 0 ∣ [] ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero ⇒ ＇ zero))
  → tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A
      · compileᴱ a⊢ · compileᴱ b⊢ —↠[ χs ] W
  → Value W
  → (tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A
       · compileᴱ a⊢ · compileᴱ b⊢ ≃ᶜ compileᴱ a⊢ ⦂ A)
    ⊎ (tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero ⇒ ＇ zero) A
         · compileᴱ a⊢ · compileᴱ b⊢ ≃ᶜ compileᴱ b⊢ ⦂ A)
free-choice-≃ a⊢ va b⊢ = Run.free-choice-≃ a⊢ va b⊢

-- F [ A ] [ B ] for F of type ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y
compInst : Term 0 → Ty 0 → Ty 0 → Term 0
compInst F A B =
  tyApp (tyApp F (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero)) A)
    ((⇑ᵗ A ⇒ ＇ zero) ⇒ ⇑ᵗ A ⇒ ＇ zero) B

module _ {F : GTerm 0} (F⊢ : 0 ∣ [] ⊢ F
    ⦂ `∀ (`∀ ((＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero))) where

  free-comp : ∀ {A B : Ty 0} {f a : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
    → compInst (compileᴱ F⊢) A B · f · a —↠[ χs ] W → Value W
    → compInst (compileᴱ F⊢) A B · f · a ≃ᶜ f · a ⦂ B
  free-comp = Source.free-comp-≃ F⊢

  free-comp-cast : ∀ {A B : Ty 0} {f a : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
    → compInst (compileᴱ F⊢) A B · f · a —↠[ χs ] W → Value W
    → compInst (compileᴱ F⊢) A B · f · a ≈ᶜᵗˣ f · a
  free-comp-cast = Comp.free-comp F⊢

  free-comp-base : ∀ {A : Ty 0} {ι : Base} {f a : Term 0} {m : ℕ}
      {χs : StoreChanges 0 m} {W : Term m}
    → Value f → Value a → ∅⊢ f ⦂ (A ⇒ ‵ ι) → ∅⊢ a ⦂ A
    → compInst (compileᴱ F⊢) A (‵ ι) · f · a —↠[ χs ] W → Value W
    → Σ[ κ ∈ Const ] (W ≡ $ κ) × (f · a ⇓ $ κ)
  free-comp-base = Source.free-comp-base F⊢
