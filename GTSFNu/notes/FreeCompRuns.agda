module notes.FreeCompRuns where

-- File Charter:
--   * A checked instance of `free-comp` (`FreeTheorems`), for
--     notes/one-relation.md: F = ΛX. ΛY. λf. λa. f a, f = λh. λx. h x and
--     a = λy. y, at ℕ ⇒ ℕ and ℕ ⇒ ℕ.
--   * `F-result`, `f-result`: the two runs return different terms.
--     F's result calls a under proxies, and its store has two names.
--   * `F≈f`: the two programs are contextually equivalent, from the
--     theorem.
--   * `F≃f`: the same in every compiled source context.
--   * `0≉1`: contextual equivalence tells 0 from 1.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Maybe using (just; from-just)
open import Data.Product using (_,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Primitives using (κℕ)
import Consistency
open import CastTerms
open import Reduction
open import Eval
open import Elaborate using (compileᴱ)
import GradualTerms as G
import TermCtx as TC
open import proof.LR.FreeTheorems using (∅⊢_⦂_)
open import proof.LR.FreeComp using (CBody; cApp₂)
open import ContextualEquivalence
open import FreeTheorems using (free-comp; free-comp-cast)
open import notes.OneRelationRuns using (outcome; proxyℕ)

F⊢ : 0 G.∣ [] ⊢ G.Λ (G.Λ (G.ƛ (＇ suc zero ⇒ ＇ zero) ⇒
       (G.ƛ (＇ suc zero) ⇒ ((G.` 1) G.·[ 0 ] (G.` 0))))) ⦂ `∀ (`∀ CBody)
F⊢ = G.⊢Λ {zero∈A = ∈-all (∈-fun-left (∈-fun-left var-∈))} (G.Λ (G.ƛ _ ⇒ _))
  (G.⊢Λ {zero∈A = ∈-fun-left (∈-fun-right (∉-var fin-zero≢suc) var-∈)}
    (G.ƛ _ ⇒ _)
    (G.⊢ƛ (G.⊢ƛ (G.⊢· (G.⊢` (TC.S TC.Z)) (G.⊢` TC.Z)
      (Consistency.id (＇ suc zero))))))

N⇒N : Ty 0
N⇒N = ‵ `ℕ ⇒ ‵ `ℕ

f a : Term 0
f = ƛ (ƛ (` 1 · ` 0))
a = ƛ (` 0)

f⊢ : ∅⊢ f ⦂ (N⇒N ⇒ N⇒N)
f⊢ = ⊢ƛ (⊢ƛ (⊢· (⊢` (TC.S TC.Z)) (⊢` TC.Z)))

a⊢ : ∅⊢ a ⦂ N⇒N
a⊢ = ⊢ƛ (⊢` TC.Z)

f-result : outcome (eval 100 (f · a)) ≡ just (0 , ƛ (a · ` 0))
f-result = refl

F-result : outcome (eval 100 (cApp₂ (compileᴱ F⊢) N⇒N N⇒N · f · a))
  ≡ just (2 , ƛ (((ƛ (` 0)) ⟨ proxyℕ ⟩ ⟨ proxyℕ ⟩) · ` 0))
F-result = refl

-- F's run returns, so the theorem applies
F≈f : cApp₂ (compileᴱ F⊢) N⇒N N⇒N · f · a ≈ᶜᵗˣ f · a
F≈f = go (from-just (eval 100 P)) tt
  where
  P = cApp₂ (compileᴱ F⊢) N⇒N N⇒N · f · a

  Returned : EvalOutcome P → Set
  Returned (returned r) = ⊤
  Returned (blamed χs r) = ⊥

  go : (o : EvalOutcome P) → Returned o → P ≈ᶜᵗˣ f · a
  go (returned (result _ _ _ r v)) tt =
    free-comp-cast F⊢ (ƛ _) (ƛ _) f⊢ a⊢ r v

-- in compiled source contexts, with the hole under any binders
F≃f : cApp₂ (compileᴱ F⊢) N⇒N N⇒N · f · a ≃ᶜ f · a ⦂ N⇒N
F≃f = go (from-just (eval 100 P)) tt
  where
  P = cApp₂ (compileᴱ F⊢) N⇒N N⇒N · f · a

  Returned : EvalOutcome P → Set
  Returned (returned r) = ⊤
  Returned (blamed χs r) = ⊥

  go : (o : EvalOutcome P) → Returned o → P ≃ᶜ f · a ⦂ N⇒N
  go (returned (result _ _ _ r v)) tt =
    free-comp F⊢ (ƛ _) (ƛ _) f⊢ a⊢ r v

-- the equivalence is not trivial
0≉1 : $ (κℕ 0) ≈ᶜᵗˣ $ (κℕ 1) → ⊥
0≉1 e with Equivalence.to (proj₁ (e □ (⊢$ _) (⊢$ _)) (κℕ 0)) (0 , [] , ↠-refl)
0≉1 e | _ , _ , ↠-step (pure-step ()) _
