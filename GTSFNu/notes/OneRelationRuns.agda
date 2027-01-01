module notes.OneRelationRuns where

-- File Charter:
--   * Checked runs for `notes/one-relation.md`: `ident-⊑`
--     (`proof.LR.FreeTheorems`) at F = ΛX. λx:X. x and G = λx:★. x.
--   * `F-run`: F at ℕ, applied to 3, returns 3.
--   * `G-returns`: so, by the theorem alone, G returns `true` injected
--     into ★, unchanged.
--   * `church3-*`: the numeral ΛX. λs. λz. s (s (s z)) returns 3 when it
--     iterates +1 from 0, and 6 when it iterates +2 (`iter-double`,
--     `proof.LR.FreeIter`).
--   * `K-*`: ΛX. ΛY. λx. λy. x at ℕ and at 𝔹 returns its first argument;
--     at ℕ ⇒ ℕ it returns it under two proxies `id ↦ id`, which is why
--     `k` (`proof.LR.FreeK`) concludes `Proxied`.

open import Data.Bool using (true)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; map)
open import Data.Fin using (zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₂)
open import Data.Nat using (ℕ)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ; κ𝔹; addℕ)
open import Consistency using (idᶜ; Env∼)
open import Coercion using (_⊢_⇝_; id; _↦_; _!)
open import CastTerms
open import Reduction
open import Eval
open import Elaborate using (compileᴱ; tyApp)
import GradualTerms as G
import Imprecision as I
import TermCtx as TC
open import GradualTermImprecision
open import proof.LR.FreeTheorems using (IsTm; ident-⊑)
open import proof.LR.FreeIter using (IterTy)
open import proof.LR.FreeK using (kApp₂)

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

------------------------------------------------------------------------
-- Iteration and K, by evaluation
------------------------------------------------------------------------

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

church3 : Term 0
church3 = Λ (ƛ (ƛ (` 1 · (` 1 · (` 1 · ` 0)))))

plus : ℕ → Term 0
plus i = ƛ (` 0 ⊕[ addℕ ] $ (κℕ i))

church3-one : outcome (eval 100
    (tyApp church3 IterTy (‵ `ℕ) · plus 1 · $ (κℕ 0))) ≡ just (1 , $ (κℕ 3))
church3-one = refl

church3-two : outcome (eval 100
    (tyApp church3 IterTy (‵ `ℕ) · plus 2 · $ (κℕ 0))) ≡ just (1 , $ (κℕ 6))
church3-two = refl

K : Term 0
K = Λ (Λ (ƛ (ƛ (` 1))))

K-ℕ : outcome (eval 100
    (kApp₂ K (‵ `ℕ) (‵ `𝔹) · three · $ (κ𝔹 true))) ≡ just (2 , $ (κℕ 3))
K-ℕ = refl

K-𝔹 : outcome (eval 100
    (kApp₂ K (‵ `𝔹) (‵ `ℕ) · $ (κ𝔹 true) · three))
  ≡ just (2 , $ (κ𝔹 true))
K-𝔹 = refl

proxyℕ : ∀ {Δ} {μ : Env∼ Δ} → μ ⊢ ‵ `ℕ ⇒ ‵ `ℕ ⇝ ‵ `ℕ ⇒ ‵ `ℕ
proxyℕ = id (‵ `ℕ) ↦ id (‵ `ℕ)

K-ℕ⇒ℕ : outcome (eval 100
    (kApp₂ K (‵ `ℕ ⇒ ‵ `ℕ) (‵ `𝔹) · (ƛ (` 0)) · $ (κ𝔹 true)))
  ≡ just (2 , (ƛ (` 0)) ⟨ proxyℕ ⟩ ⟨ proxyℕ ⟩)
K-ℕ⇒ℕ = refl
