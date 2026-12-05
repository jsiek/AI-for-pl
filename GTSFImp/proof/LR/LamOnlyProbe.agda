module proof.LR.LamOnlyProbe where

-- File Charter:
--   * Probe (notes/logrel-dgg.md, Section 7, "Compatibility lemmas"):
--     the left-only `Λ⊑` against a right term that is not a value, and a
--     compiled program pair that reaches `Λ⊑`.
--   * Example 1 (the notes'):
--       left   Λ X. (ƛ x. x) ⟨ id X ↦ X! ⟩
--       right  ((ƛ y. y) ⟨ (id ★ ↦ id ★)! ⟩) ⟨ ？(id ★ ↦ id ★) ⟩
--     at `∀X. X → ★ ⊑ ★ → ★`, by `Λ⊑` over `⊑⟨⟩` over `⟨⟩⊑⟨⟩` over
--     `ƛ⊑ƛ`.  The right steps (`tag-untag`) to `ƛ y. y`; the fundamental
--     lemma relates the two (through `compat-Λ⊑`).
--   * Example 2: the source programs `Λ X. λx:X. x` and `λx:★. x`,
--     related by `Λ⊑ᴳ`, compiled by `compileᴱ`; elaboration preserves
--     precision, every derivation relating the compiled terms is `Λ⊑`
--     (`Λ⊑-inv`), and the fundamental lemma relates them.

open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Nat using (suc)
open import Data.Product using (Σ-syntax; _,_; proj₂)
open import Data.Vec using () renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Consistency
open import CastTerms
open import Reduction using (_—→_; tag-untag)
open import LR.Precision
open import LR.EagerCast
open import LR.CastPrecision
open import LR.Semantic
open import proof.DGG.Elab using (dynamic-function-cast)
open import proof.LR.Fundamental using (fundamental)
import GradualTerms as G
import GradualTypeCheck as GC
import GradualTermImprecision as GI
import Imprecision as I
open import LR.Elaborate using (compileᴱ)
open import LR.Meta using (elaboration-preserves-precision)

------------------------------------------------------------------------
-- Example 1
------------------------------------------------------------------------

X : Ty 1
X = ＇ zero

-- id X ↦ X!, with X of mode X∼★
c₁ : (X∼★ ∷ᵛ []ᵛ) ⊢ X ⇒ X ∼ X ⇒ ★
c₁ = id (＇ zero) ↦ (_! ⦃ ＇ zero ⦄ ⦃ X∼★ᵍ refl ⦄ (id (＇ zero))
       ⦃ nonstar-X ⦄)

-- (id ★ ↦ id ★)!
c₁′ : []ᵛ ⊢ ★ ⇒ ★ ∼ ★
c₁′ = _! ⦃ ★⇒★ ⦄ ⦃ ⇒∼★ ⦄ (id ★ ↦ id ★) ⦃ nonstar-⇒ ⦄

left₁ : Term 0
left₁ = Λ ((ƛ (` 0)) ⟨ c₁ ⟩)

right₁ : Term 0
right₁ = ((ƛ (` 0)) ⟨ c₁′ ⟩) ⟨ dynamic-function-cast ⟩

-- the right is not a value: it untags in one step
right₁-step : right₁ —→ ƛ (` 0)
right₁-step = tag-untag (ƛ (` 0))

pX★ : only [] ⊢ X ⇒ ★ ⊑ ★ ⇒ ★
pX★ = ⇒⊑⇒ (X⊑★ only-here) ★⊑★

prec₁ : [] ∣ [] ⊢ left₁ ⊑ right₁ ⦂ `∀ (X ⇒ ★) ⊑ ★ ⇒ ★
  ∶ ∀⊑ nonvar-fun (∈-fun-left var-∈) pX★
prec₁ =
  Λ⊑ nonvar-fun (∈-fun-left var-∈) lo-[] ((ƛ (` 0)) 《 fun 》)
    (⊑⟨⟩
      (⟨⟩⊑⟨⟩ (ƛ⊑ƛ {pA = X⊑★ only-here} (x⊑x Zᵖ)) c₁ c₁′ (e-↦ e-id (e-! e-id))
        (e-! (e-↦ e-id e-id)) (⇒⊑★ (X⊑★ only-here) ★⊑★))
      pX★)

sem₁ : [] ∣ [] ⊨ left₁ ⊑ right₁ ⦂ `∀ (X ⇒ ★) ⊑ ★ ⇒ ★
  ∶ ∀⊑ nonvar-fun (∈-fun-left var-∈) pX★
sem₁ = fundamental prec₁

------------------------------------------------------------------------
-- Example 2: a compiled program pair
------------------------------------------------------------------------

M₂ M₂′ : G.GTerm 0
M₂ = G.Λ (G.ƛ X ⇒ G.` 0)
M₂′ = G.ƛ ★ ⇒ G.` 0

M₂-⊢ : 0 G.∣ [] ⊢ M₂ ⦂ `∀ (X ⇒ X)
M₂-⊢ = GC.fromJust (GC.type-check-expect 0 [] M₂ (`∀ (X ⇒ X))) GC.is-just

M₂′-⊢ : 0 G.∣ [] ⊢ M₂′ ⦂ ★ ⇒ ★
M₂′-⊢ = GC.fromJust (GC.type-check-expect 0 [] M₂′ (★ ⇒ ★)) GC.is-just

prec₂ᴳ : I.idᵐ GI.∣ [] ⊢ᴳ M₂ ⊑ M₂′ ⦂ `∀ (X ⇒ X) ⊑ ★ ⇒ ★
  ∶ I.∀⊑ nonvar-fun (∈-fun-left var-∈) (I.⇒⊑⇒ (I.X⊑★ refl) (I.X⊑★ refl))
prec₂ᴳ =
  GI.Λ⊑ᴳ nonvar-fun (∈-fun-left var-∈) GI.lift-[] (G.ƛ X ⇒ G.` 0) M₂′-⊢
    (GI.ƛ⊑ƛᴳ (GI.x⊑xᴳ GI.Zⁱ))

-- the compiled terms
comp₂ : compileᴱ M₂-⊢ ≡ Λ (ƛ (` 0))
comp₂ = refl

comp₂′ : compileᴱ M₂′-⊢ ≡ ƛ (` 0)
comp₂′ = refl

prec₂ : Σ[ q ∈ [] ⊢ `∀ (X ⇒ X) ⊑ ★ ⇒ ★ ]
  [] ∣ [] ⊢ compileᴱ M₂-⊢ ⊑ compileᴱ M₂′-⊢ ⦂ `∀ (X ⇒ X) ⊑ ★ ⇒ ★ ∶ q
prec₂ = elaboration-preserves-precision prec₂ᴳ M₂-⊢ M₂′-⊢

-- a derivation between a `Λ` and a `ƛ` is `Λ⊑`
Λ⊑-inv : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {V N A B p}
  → Φ ∣ γ ⊢ Λ V ⊑ ƛ N ⦂ A ⊑ B ∶ p
  → Σ[ A₀ ∈ Ty (suc Δ) ] Σ[ p₀ ∈ only Φ ⊢ A₀ ⊑ B ]
      Σ[ γ′ ∈ PrecCtx (only Φ) ] (only Φ ∣ γ′ ⊢ V ⊑ ƛ N ⦂ A₀ ⊑ B ∶ p₀)
Λ⊑-inv (Λ⊑ Anv z lo v d) = _ , _ , _ , d

reaches₂ : Σ[ A₀ ∈ Ty 1 ] Σ[ p₀ ∈ only [] ⊢ A₀ ⊑ ★ ⇒ ★ ]
  Σ[ γ′ ∈ PrecCtx (only []) ]
    (only [] ∣ γ′ ⊢ ƛ (` 0) ⊑ ƛ (` 0) ⦂ A₀ ⊑ ★ ⇒ ★ ∶ p₀)
reaches₂ = Λ⊑-inv (proj₂ prec₂)

sem₂ : [] ∣ [] ⊨ compileᴱ M₂-⊢ ⊑ compileᴱ M₂′-⊢ ⦂ `∀ (X ⇒ X) ⊑ ★ ⇒ ★
  ∶ _
sem₂ = fundamental (proj₂ prec₂)
