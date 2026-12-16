module proof.DGG.Examples2 where

-- File Charter:
--   * The running DGG version-2 imprecision example: Cambridge26
--     Example 12 (`ExampleTerms`), whose type applications are the
--     binders `Elaborate.tyApp` produces.
--   * Relates the two programs at the start of their runs and their
--     final values under the version-2 cast-term imprecision relation.
--     The relation has no rule for a run-time application `V •`, so the
--     states between the first allocation and the instantiation are not
--     related here.

open import Data.List using ([])
import Data.Fin as Fin
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import TyStore using (TyStore; store-empty; store-bind)
open import Consistency using (empty; keep; skip; id↪ᵗ)
open import Coercion using (⌈_⌉)
open import Imprecision using (ImpEnv; X⊑X; X⊑★; ι⊑ι; ⇒⊑⇒; ∀⊑∀; ∀⊑)
open import Primitives using (κℕ)
open import CastTerms
open import Reduction
import proof.DGG.ExampleTerms as Ex
import proof.DGG.CtxImp as CTX
open CTX using (World; world; _⊑ᵂ⟨_⟩_; Zʷ; lift-[]; liftWorldBoth)
open import proof.DGG.CastTermImprecision
  using (_∣_⊢²_⊑_∶_; x⊑x²; ƛ⊑ƛ²; ·⊑·²; Λ⊑Λ²; •⊑•²; κ⊑κ²; ⊑cast²)

------------------------------------------------------------------------
-- The reflexive world
------------------------------------------------------------------------

reflWorld : ∀ {Δ} → TyStore Δ → World Δ Δ Δ
reflWorld Σ = world id↪ᵗ id↪ᵗ Imprecision.idᵐ Σ Σ

------------------------------------------------------------------------
-- Cambridge26 Example 12
------------------------------------------------------------------------

example12-more-precise-reduction :
  Ex.example12-left —↠[ Ex.left-changes ] Ex.left-final
example12-more-precise-reduction = Ex.example12-left-reduction

example12-more-imprecise-reduction :
  Ex.example12-right —↠[ Ex.right-changes ] Ex.right-final
example12-more-imprecise-reduction = Ex.example12-right-reduction

example12-∀⊑⇒★ :
  `∀ Ex.X⇒X ⊑ᵂ⟨ reflWorld store-empty ⟩ (★ ⇒ ★)
example12-∀⊑⇒★ =
  ∀⊑ nonvar-fun (∈-fun-left var-∈)
    (⇒⊑⇒ (X⊑★ refl) (X⊑★ refl))

example12-∀⊑∀ :
  `∀ Ex.X⇒X ⊑ᵂ⟨ reflWorld store-empty ⟩ `∀ Ex.X⇒X
example12-∀⊑∀ = ∀⊑∀ (⇒⊑⇒ X⊑X X⊑X)

polyId-body⊑ :
  Ex.X⇒X ⊑ᵂ⟨ liftWorldBoth X⊑X (reflWorld store-empty) ⟩ Ex.X⇒X
polyId-body⊑ = ⇒⊑⇒ X⊑X X⊑X

polyId-refl² :
  reflWorld store-empty ∣ [] ⊢² Ex.polyId ⊑ Ex.polyId ∶
    example12-∀⊑∀
polyId-refl² =
  Λ⊑Λ² lift-[] (ƛ (` 0)) (ƛ (` 0))
    (ƛ⊑ƛ² {pA = X⊑X} {pB = X⊑X} (x⊑x² Zʷ)) example12-∀⊑∀

example12-ℕ⊑ℕ₀ :
  (‵ `ℕ) ⊑ᵂ⟨ reflWorld store-empty ⟩ (‵ `ℕ)
example12-ℕ⊑ℕ₀ = ι⊑ι

example12-initial-poly :
  reflWorld store-empty ∣ [] ⊢² Ex.polyId
    ⊑ ((Ex.polyId ⟨ ⌈ Ex.ν̅α-α♯→α♭ ⌉ ⟩) ⟨ ⌈ Ex.να-α!→α? ⌉ ⟩)
    ∶ example12-∀⊑∀
example12-initial-poly =
  ⊑cast² Ex.να-α!→α?
    (⊑cast² Ex.ν̅α-α♯→α♭ polyId-refl² example12-∀⊑⇒★)
    example12-∀⊑∀

-- both sides instantiate (`•⊑•²`)
example12-checkpoint₀ :
  reflWorld store-empty ∣ [] ⊢² Ex.left₀ ⊑ Ex.right₀ ∶ example12-ℕ⊑ℕ₀
example12-checkpoint₀ =
  ·⊑·²
    (•⊑•² example12-∀⊑∀ example12-initial-poly example12-ℕ⊑ℕ₀
      (⇒⊑⇒ ι⊑ι ι⊑ι))
    (κ⊑κ² (κℕ 7) example12-ℕ⊑ℕ₀)

-- The final stores: the left run allocated α := ℕ; the right run
-- allocated α := ★ (its ν̅ cast) and then β := ℕ, paired with α.
example12-final-world : World 1 2 2
example12-final-world =
  world (keep (skip empty)) (keep (keep empty)) env
    (store-bind store-empty (‵ `ℕ))
    (store-bind (store-bind store-empty ★) (‵ `ℕ))
  where
  env : ImpEnv 2
  env Fin.zero = X⊑X
  env (Fin.suc Fin.zero) = X⊑★

example12-checkpoint-final :
  example12-final-world ∣ [] ⊢² Ex.left-final ⊑ Ex.right-final ∶ ι⊑ι
example12-checkpoint-final = κ⊑κ² (κℕ 7) ι⊑ι
