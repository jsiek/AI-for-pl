{-# OPTIONS --prop #-}

module notes.IdWrapRuns where

-- File Charter:
--   * Checked runs for notes/idwrap-paper-check.md (the paper check of
--     the lemma "values under reflexive proxies are related by 𝒱 to the
--     unwrapped values"), each by evaluation and `refl`, as
--     notes/ParamNuRuns.agda.
--   * Composition `F = ΛX. ΛY. λf. λa. f a : ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`
--     at A = ℕ ⇒ ℕ: `f` is called on `a ⟨ p ⟩ ⟨ p ⟩`, `p = id_ℕ → id_ℕ`.
--     With `f = λh. h` the result is `g ⟨ p ⟩ ⟨ p ⟩`; with
--     `f = λh. λx. h x` it is `λx. (g ⟨ p ⟩ ⟨ p ⟩) x`, where `f g`
--     returns `λx. g x`: the proxies sit inside the result, not around
--     it.  Applied to 5, both return 5.
--   * Composition at A = ∀X. X ⇒ X: the proxy is
--     `q = ∀X. (id_X → id_X)`, and the result is `I ⟨ q ⟩ ⟨ q ⟩` for
--     `I = ΛX. λx. x`.  Instantiated at ℕ and applied to 5 it returns 5;
--     each `q` is taken apart by `β-∀•` and then `β-⇒`, and its leaves
--     `id_α` step away by `β-id`.
--   * A wrapped value whose proxy has the wrong type: `$ 3 ⟨ p ⟩` is a
--     value and not related to `$ 3` at ℕ, the counterexample to the
--     lemma without a typing premise.  The typed `IdWrap` puts it at
--     ℕ ⇒ ℕ, not ℕ.

open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; map)
open import Data.Nat using (ℕ)
open import Data.Fin using (zero; suc)
open import Data.Product using (Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Vec as Vec
open import Resizing using (Resizing; ⊥ₚ; _,_)

open import Types
open import TyStore using (store-empty)
open import Consistency
import Coercion as C
open import Primitives using (κℕ)
open import CastTerms
open import Reduction
open import Eval
open import Elaborate using (tyApp)
open import proof.CompileTyping using (⊢tyApp)
import TermCtx

∅ : Ctx
∅ = ⟨ 0 , store-empty , [] ⟩

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M)
  → Maybe (Σ[ Δ ∈ TyCtx ] Term Δ)
outcome = map (λ r → outcomeCtx r , finalTerm r)

ℕ⇒ℕ : ∀ {Δ} → Ty Δ
ℕ⇒ℕ = ‵ `ℕ ⇒ ‵ `ℕ

g : ∀ {Δ} → Term Δ
g = ƛ (` 0)

g-⊢ : ∅ ⊢ g ⦂ ℕ⇒ℕ
g-⊢ = ⊢ƛ (⊢` TermCtx.Z)

five : ∀ {Δ} → Term Δ
five = $ (κℕ 5)

------------------------------------------------------------------------
-- Composition
------------------------------------------------------------------------

-- (X ⇒ Y) ⇒ X ⇒ Y with X = 1, Y = 0
body : Ty 2
body = (＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero

F : Term 0
F = Λ (Λ (ƛ (ƛ (` 1 · ` 0))))

F-⊢ : ∅ ⊢ F ⦂ `∀ (`∀ body)
F-⊢ = ⊢Λ (Λ (ƛ (ƛ (` 1 · ` 0))))
  (⊢Λ (ƛ (ƛ (` 1 · ` 0)))
    (⊢ƛ (⊢ƛ (⊢· (⊢` (TermCtx.S TermCtx.Z)) (⊢` TermCtx.Z)))))

-- F [A] [B], compiled as the source type applications are
FAB : Ty 0 → Ty 0 → Term 0
FAB A B =
  tyApp (tyApp F (`∀ body) A) ((⇑ᵗ A ⇒ ＇ zero) ⇒ ⇑ᵗ A ⇒ ＇ zero) B

-- the proxy the second binder's reveal leaves at ℕ ⇒ ℕ
p : ∀ {Δ} {μ : Env∼ Δ} → μ C.⊢ ℕ⇒ℕ ⇝ ℕ⇒ℕ
p = C.id (‵ `ℕ) C.↦ C.id (‵ `ℕ)

------------------------------------------------------------------------
-- At A = ℕ ⇒ ℕ, f = λh. h
------------------------------------------------------------------------

fid : ∀ {Δ} → Term Δ
fid = ƛ (` 0)

comp1 : Term 0
comp1 = FAB ℕ⇒ℕ ℕ⇒ℕ · fid · g

comp1-⊢ : ∅ ⊢ comp1 ⦂ ℕ⇒ℕ
comp1-⊢ = ⊢· (⊢· (⊢tyApp (⊢tyApp F-⊢)) (⊢ƛ (⊢` TermCtx.Z))) g-⊢

-- two allocations; f is called on g ⟨ p ⟩ ⟨ p ⟩ and returns it
comp1-result : outcome (eval 100 comp1) ≡ just (2 , g ⟨ p ⟩ ⟨ p ⟩)
comp1-result = refl

comp1-rules : evalRules 100 comp1 ≡ just
  (ν-step ∷ β-Λ• ∷ ν-step ∷ β-∀• ∷ β-Λ• ∷ β-⇒ ∷ β-⇒ ∷ β ∷ β-⇒ ∷ β-⇒
    ∷ β ∷ β-⇒ ∷ seal-unseal ∷ β-⇒ ∷ β ∷ β-id ∷ β-id ∷ seal-unseal ∷ [])
comp1-rules = refl

------------------------------------------------------------------------
-- At A = ℕ ⇒ ℕ, f = λh. λx. h x: the proxies end up inside the result
------------------------------------------------------------------------

feta : ∀ {Δ} → Term Δ
feta = ƛ (ƛ (` 1 · ` 0))

comp2 : Term 0
comp2 = FAB ℕ⇒ℕ ℕ⇒ℕ · feta · g

comp2-result : outcome (eval 100 comp2)
  ≡ just (2 , ƛ ((g ⟨ p ⟩ ⟨ p ⟩) · ` 0))
comp2-result = refl

-- f a, directly
direct2-result : outcome (eval 100 (feta · g)) ≡ just (0 , ƛ (g · ` 0))
direct2-result = refl

-- both behave the same on 5
comp2-five : outcome (eval 100 (comp2 · five)) ≡ just (2 , five)
comp2-five = refl

direct2-five : outcome (eval 100 (feta · g · five)) ≡ just (0 , five)
direct2-five = refl

------------------------------------------------------------------------
-- At A = ∀X. X ⇒ X, f = λh. h
------------------------------------------------------------------------

X⇒X : ∀ {Δ} → Ty (Data.Nat.suc Δ)
X⇒X = ＇ zero ⇒ ＇ zero

idTy : ∀ {Δ} → Ty Δ
idTy = `∀ X⇒X

I : ∀ {Δ} → Term Δ
I = Λ (ƛ (` 0))

-- the proxy the second binder's reveal leaves at ∀X. X ⇒ X
q : ∀ {Δ} {μ : Env∼ Δ} → μ C.⊢ idTy ⇝ idTy
q = C.∀ᶜ (C.id (＇ zero) C.↦ C.id (＇ zero))

comp3 : Term 0
comp3 = FAB idTy idTy · fid · I

comp3-⊢ : ∅ ⊢ comp3 ⦂ idTy
comp3-⊢ = ⊢· (⊢· (⊢tyApp (⊢tyApp F-⊢)) (⊢ƛ (⊢` TermCtx.Z)))
  (⊢Λ (ƛ (` 0)) (⊢ƛ (⊢` TermCtx.Z)))

comp3-result : outcome (eval 100 comp3) ≡ just (2 , I ⟨ q ⟩ ⟨ q ⟩)
comp3-result = refl

-- the wrapped value (in the empty store), instantiated at ℕ and
-- applied to 5
W3 : Term 0
W3 = I ⟨ q {μ = Vec.[]} ⟩ ⟨ q {μ = Vec.[]} ⟩

use3 : Term 0
use3 = tyApp W3 X⇒X (‵ `ℕ) · five

use3-result : outcome (eval 100 use3) ≡ just (1 , five)
use3-result = refl

use3-rules : evalRules 100 use3 ≡ just
  (ν-step ∷ β-∀• ∷ β-∀• ∷ β-Λ• ∷ β-⇒ ∷ β-⇒ ∷ β-id ∷ β-⇒ ∷ β-id ∷ β
    ∷ β-id ∷ β-id ∷ seal-unseal ∷ [])
use3-rules = refl

-- I itself, for comparison
direct3-result : outcome (eval 100 (tyApp I X⇒X (‵ `ℕ) · five))
  ≡ just (1 , five)
direct3-result = refl

------------------------------------------------------------------------
-- The counterexample to the untyped statement
------------------------------------------------------------------------

three : Term 0
three = $ (κℕ 3)

-- a value: the proxy is inert (a function coercion) on a constant
bad-value : Value (three ⟨ p {μ = Vec.[]} ⟩)
bad-value = ($ (κℕ 3)) 《 fun 》

module Counterexample (res : Resizing) where
  open import ParamWorld using (World)
  open import ParamRelation res using (𝒱)
  open import proof.Param.FreeKit res
    using (IdWrap; unwrapped; wrapped; r-id; r-↦)

  -- 3 under the reflexive proxy p is an IdWrap at ℕ ⇒ ℕ, the type of p;
  -- the lemma (proof.Param.ReflProxy.idWrapL𝒱) needs an IdWrap at the
  -- relation's type, here ℕ, so it says nothing about this pair
  bad-wrap : IdWrap ℕ⇒ℕ three (three ⟨ p {μ = Vec.[]} ⟩)
  bad-wrap = wrapped unwrapped (r-↦ r-id r-id) refl refl

  -- but 3 ⟨ p ⟩ is not related to 3 at ℕ, at any stage above 0
  bad-unrelated : ∀ {k} {w : World (Data.Nat.suc k) 0 0}
    → 𝒱 (Data.Nat.suc k) w Vec.[] (‵ `ℕ) (three ⟨ p {μ = Vec.[]} ⟩) three
    → ⊥ₚ
  bad-unrelated (_ , (κ , (() , _)))
