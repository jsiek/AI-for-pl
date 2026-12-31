module experimental.RuntimeImprecision.Extrinsic.FreeEquivalence where

-- File Charter:
--   * The free theorems as contextual equivalences, over runtime
--     imprecision: `free-id-≃`, `free-const-≃` and `free-choice-≃` (as in
--     `proof.Contextual.Running`) and `free-comp` (as in
--     `proof.Contextual.FreeComp`, whose simulation is imported).

open import Data.List using ([])
open import Data.Product using (Σ-syntax; _,_)
open import Data.Nat using (ℕ; zero)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Types
open import CastTerms using (Term; Value; _·_; $; ⟨_,_,_⟩; _⊢_⦂_; ⊢·; ⊢$)
open import Primitives using (Const; κℕ; κ𝔹; constTy)
open import TyStore using (TyStore)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import Elaborate using (compileᴱ; tyApp)
open import Reduction using (StoreChanges; _—↠[_]_)
open import ContextualEquivalence
open import proof.CompileTyping using (⊢tyApp; compileᴱ-value)
open import proof.TypeSafety.Preservation using (multi-preservation)
open import proof.LR.FreeTheorems using (∅⊢_⦂_; X)
open import proof.LR.FreeComp using (CBody; cApp₂)
open import proof.Contextual.Equivalence using (base-stays; twins; twins-≈)
open import proof.Contextual.Running using (_⇝_; IsTm-⇝; compiled⊢)
open import proof.Contextual.FreeComp using (answer-twin; app-returns;
  instance-typed)
open import experimental.RuntimeImprecision.Extrinsic.FreeTheorems using (
  ident; const; choice)
open import experimental.RuntimeImprecision.Extrinsic.FreeComp using (comp)
open import experimental.RuntimeImprecision.Extrinsic.Running using (⇝-≃)

------------------------------------------------------------------------
-- Free theorems as contextual equivalences
------------------------------------------------------------------------

module _ {F : G.GTerm 0} {T : Ty 0} {a : G.GTerm 0}
    (a⊢ : 0 ∣ᴳ [] ⊢ a ⦂ T) (va : G.Value a) {m} {χs : StoreChanges 0 m}
    {W : Term m} where

  private
    A = compileᴱ a⊢
    vA = compileᴱ-value va a⊢
    tA = compiled⊢ a⊢

  free-id-≃ : (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ X))
    → tyApp (compileᴱ F⊢) (X ⇒ X) T · A —↠[ χs ] W → Value W
    → tyApp (compileᴱ F⊢) (X ⇒ X) T · A ≃ᶜ A ⦂ T
  free-id-≃ F⊢ r w with ident F⊢ vA vA tA r w
  free-id-≃ F⊢ r w | i , _ =
    ⇝-≃ a⊢ (⊢· (⊢tyApp (compiled⊢ F⊢)) tA) (IsTm-⇝ r i)

  free-const-≃ : ∀ {ι} (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ ‵ ι))
    → tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A —↠[ χs ] W → Value W
    → Σ[ κ ∈ Const ]
        (tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A ≃ᶜ $ κ ⦂ ‵ ι)
  free-const-≃ {ι} F⊢ r w with const F⊢ vA vA tA r w
  free-const-≃ {ι} F⊢ r w | κ , refl , _ =
    κ , at κ (const-ty κ (subst (λ B → ⟨ _ , _ , [] ⟩ ⊢ $ κ ⦂ B)
      (base-stays χs) (multi-preservation tP r))) tP (_ , _ , r)
    where
    tP : ∅⊢ tyApp (compileᴱ F⊢) (X ⇒ ‵ ι) T · A ⦂ ‵ ι
    tP = ⊢· (⊢tyApp (compiled⊢ F⊢)) tA

    const-ty : ∀ {Δ} {Σ : TyStore Δ} κ
      → ⟨ Δ , Σ , [] ⟩ ⊢ $ κ ⦂ ‵ ι → constTy κ ≡ ‵ ι
    const-ty (κℕ n) (⊢$ _) = refl
    const-ty (κ𝔹 b) (⊢$ _) = refl

    at : ∀ {P B} κ → constTy κ ≡ B → ∅⊢ P ⦂ B → P ⇝ $ κ
      → P ≃ᶜ $ κ ⦂ B
    at κ refl t r = ⇝-≃ (G.⊢$ κ) t r

  free-choice-≃ : ∀ {b : G.GTerm 0} (b⊢ : 0 ∣ᴳ [] ⊢ b ⦂ T) → G.Value b
    → (F⊢ : 0 ∣ᴳ [] ⊢ F ⦂ `∀ (X ⇒ X ⇒ X))
    → tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢ —↠[ χs ] W
    → Value W
    → (tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢ ≃ᶜ A ⦂ T)
      ⊎ (tyApp (compileᴱ F⊢) (X ⇒ X ⇒ X) T · A · compileᴱ b⊢
           ≃ᶜ compileᴱ b⊢ ⦂ T)
  free-choice-≃ b⊢ vb F⊢ r w
      with choice F⊢ vA (compileᴱ-value vb b⊢) vA (compileᴱ-value vb b⊢) tA
             (compiled⊢ b⊢) r w
  free-choice-≃ b⊢ vb F⊢ r w | _ , _ , _ , _ , _ , inj₁ (i , _) =
    inj₁ (⇝-≃ a⊢ (⊢· (⊢· (⊢tyApp (compiled⊢ F⊢)) tA)
      (compiled⊢ b⊢)) (IsTm-⇝ r i))
  free-choice-≃ b⊢ vb F⊢ r w | _ , _ , _ , _ , _ , inj₂ (i , _) =
    inj₂ (⇝-≃ b⊢ (⊢· (⊢· (⊢tyApp (compiled⊢ F⊢)) tA)
      (compiled⊢ b⊢)) (IsTm-⇝ r i))

------------------------------------------------------------------------
-- ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y
------------------------------------------------------------------------

-- an instance that returns is equivalent to applying f to a
free-comp : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    {A B : Ty 0} {f a : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
  → cApp₂ (compileᴱ M⊢) A B · f · a —↠[ χs ] W → Value W
  → cApp₂ (compileᴱ M⊢) A B · f · a ≈ᶜᵗˣ f · a
free-comp M⊢ vf va tf ta r w with answer-twin tf ta (comp M⊢ vf va tf ta r w)
free-comp M⊢ vf va tf ta r w | _ , _ , _ , r′ , w′ , _ , e =
  twins-≈ (twins (⊢· (⊢· (instance-typed M⊢ _ _) tf) ta) (⊢· tf ta)
    (app-returns r w) (app-returns r′ w′) e)
