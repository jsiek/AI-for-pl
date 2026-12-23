module notes.OneRelationRuns where

-- File Charter:
--   * Checked runs for `notes/one-relation.md`: `ident-⊑`
--     (`proof.LR.FreeTheorems`) at F = ΛX. λx:X. x and G = λx:★. x.
--   * `F-run`: F at ℕ, applied to 3, returns 3.
--   * `G-returns`: so, by the theorem alone, G returns `true` injected
--     into ★, unchanged.

open import Data.Bool using (true)
open import Data.List using ([])
open import Data.Fin using (zero)
open import Data.Product using (Σ-syntax; _×_; proj₂)
open import Data.Nat using (ℕ)

open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import Primitives using (κℕ; κ𝔹)
open import Consistency using (idᶜ; Env∼)
open import Coercion using (id; _!)
open import CastTerms
open import Reduction
open import Elaborate using (compileᴱ; tyApp)
import GradualTerms as G
import Imprecision as I
import TermCtx as TC
open import GradualTermImprecision
open import proof.LR.FreeTheorems

F⁰ G⁰ : G.GTerm 0
F⁰ = G.Λ (G.ƛ (＇ zero) ⇒ (G.` 0))
G⁰ = G.ƛ ★ ⇒ (G.` 0)

F⊢ : 0 G.∣ [] ⊢ F⁰ ⦂ `∀ (＇ zero ⇒ ＇ zero)
F⊢ = G.⊢Λ {zero∈A = ∈-fun-left var-∈} (G.ƛ _ ⇒ _) (G.⊢ƛ (G.⊢` TC.Z))

G⊢ : 0 G.∣ [] ⊢ G⁰ ⦂ ★ ⇒ ★
G⊢ = G.⊢ƛ (G.⊢` TC.Z)

F⊑G : I.idᵐ ∣ [] ⊢ᴳ F⁰ ⊑ G⁰ ⦂ `∀ (＇ zero ⇒ ＇ zero) ⊑ ★ ⇒ ★ ∶ _
F⊑G = Λ⊑ᴳ nonvar-fun (∈-fun-left var-∈) lift-[] (G.ƛ _ ⇒ _) G⊢
  (ƛ⊑ƛᴳ {pA = I.X⊑★ refl} (x⊑xᴳ Zⁱ))

three : Term 0
three = $ (κℕ 3)

-- `true` injected into ★
true★ : Term 0
true★ = $ (κ𝔹 true) ⟨ id {μ = idᶜ} (‵ `𝔹) ! ⟩


F-run : tyApp (compileᴱ F⊢) (＇ zero ⇒ ＇ zero) (‵ `ℕ) · three
  —↠[ _ ] $ (κℕ 3)
F-run =
  ↠-step (ξ-·₁ (ν-step (Λ (ƛ _))) refl)
    (↠-step (ξ-·₁ (ξ-⟨⟩ (pure-step β-Λ•) refl) refl)
      (↠-step (pure-step (β-⇒ (ƛ _) ($ _)))
        (↠-step (ξ-⟨⟩ (pure-step (β ($ _ 《 seal 》))) refl)
          (↠-step (pure-step (seal-unseal ($ _))) ↠-refl))))


G-returns : Σ[ n ∈ ℕ ] Σ[ χs ∈ StoreChanges 0 n ] Σ[ W ∈ Term n ]
  ((compileᴱ G⊢ · true★ —↠[ χs ] W) × Value W × IsTm true★ W)
G-returns = proj₂ (ident-⊑ F⊑G F⊢ G⊢ ($ (κℕ 3)) ($ _ 《 inj 》)
  (⊢⟨⟩ (⊢$ _) _ (Coercion.♯-! Coercion.♯-id)) F-run ($ (κℕ 3)))
