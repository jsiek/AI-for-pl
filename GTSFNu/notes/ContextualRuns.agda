module notes.ContextualRuns where

-- File Charter:
--   * Checked examples for `notes/one-relation.md`, "Related terms are
--     contextually equivalent".
--   * M = λx:★. (λz:★. z) ((λy:ℕ. y) x) and M′, the same with y:★, both
--     of type ★ ⇒ ★.  `M≲M′`: M approximates M′ up to blame.
--   * `M-*`, `M′-*`: at 3 both return 3; at `true` M blames and M′
--     returns `true`.  `M′≴M`: so M′ does not approximate M.
--   * `app≃3`: (λx:ℕ. x) 3 is contextually equivalent to 3.
--   * `F≃I`: (ΛX. λx:X. x) [ℕ ⇒ ℕ] (λy:ℕ. y) is contextually equivalent
--     to λy:ℕ. y, by its type and its run.

open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.Maybe using (just; from-just)
open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import TermCtx using (Z)
open import Primitives using (κℕ; κ𝔹)
open import Consistency using (id; _!; ？_)
open import CastTerms using (blame; $; _·_)
open import Eval
open import Elaborate using (compileᴱ; tyApp)
import GradualTerms as G
import Imprecision as I
open import GradualTermImprecision
open import proof.LR.FreeTheorems using (X)
open import proof.LR.Guarantee using (valBlame; ↠→^)
open import ContextualEquivalence
open import proof.Contextual.Approximation using (⊑ᴳ-≲)
open import proof.Contextual.Running using (compiled⊢; ⇝-≃; free-id-≃)
open import notes.OneRelationRuns using (outcome)

------------------------------------------------------------------------
-- A more precise annotation, at one type
------------------------------------------------------------------------

inner : Ty 0 → G.GTerm 0
inner T = G.ƛ ★ ⇒ ((G.ƛ ★ ⇒ (G.` 0)) G.·[ 0 ]
  ((G.ƛ T ⇒ (G.` 0)) G.·[ 1 ] (G.` 0)))

M⊢ : 0 G.∣ [] ⊢ inner (‵ `ℕ) ⦂ ★ ⇒ ★
M⊢ = G.⊢ƛ (G.⊢· (G.⊢ƛ (G.⊢` Z))
  (G.⊢· (G.⊢ƛ (G.⊢` Z)) (G.⊢` Z) (id (‵ `ℕ) !)) (？ id (‵ `ℕ)))

M′⊢ : 0 G.∣ [] ⊢ inner ★ ⦂ ★ ⇒ ★
M′⊢ = G.⊢ƛ (G.⊢· (G.⊢ƛ (G.⊢` Z))
  (G.⊢· (G.⊢ƛ (G.⊢` Z)) (G.⊢` Z) (id ★)) (id ★))

M⊑M′ : I.idᵐ ∣ [] ⊢ᴳ inner (‵ `ℕ) ⊑ inner ★ ⦂ ★ ⇒ ★ ⊑ ★ ⇒ ★ ∶ _
M⊑M′ = ƛ⊑ƛᴳ {pA = I.★⊑★} (·⊑·ᴳ (ƛ⊑ƛᴳ {pA = I.★⊑★} (x⊑xᴳ Zⁱ))
  (·⊑·ᴳ (ƛ⊑ƛᴳ {pA = I.ι⊑★} (x⊑xᴳ Zⁱ)) (x⊑xᴳ Zⁱ) (id (‵ `ℕ) !) (id ★))
  (？ id (‵ `ℕ)) (id ★))

M≲M′ : compileᴱ M⊢ ≲ᶜ compileᴱ M′⊢ ⦂ ★ ⇒ ★
M≲M′ = ⊑ᴳ-≲ M⊑M′ M⊢ M′⊢

-- (λn:ℕ. n) (□ 3) and (λb:𝔹. b) (□ true)
at3 : SrcCxt {0} [] (★ ⇒ ★) {0} [] (‵ `ℕ)
at3 = G.⊢ƛ (G.⊢` Z) ·ʳ⟨ id (‵ `ℕ) ! ⟩ (□ ·ˡ⟨ ？ id (‵ `ℕ) ⟩ G.⊢$ (κℕ 3))

atTrue : SrcCxt {0} [] (★ ⇒ ★) {0} [] (‵ `𝔹)
atTrue =
  G.⊢ƛ (G.⊢` Z) ·ʳ⟨ id (‵ `𝔹) ! ⟩ (□ ·ˡ⟨ ？ id (‵ `𝔹) ⟩ G.⊢$ (κ𝔹 true))

M-3 : outcome (eval 100 (at3 ⟦ compileᴱ M⊢ ⟧)) ≡ just (0 , $ (κℕ 3))
M-3 = refl

M′-3 : outcome (eval 100 (at3 ⟦ compileᴱ M′⊢ ⟧)) ≡ just (0 , $ (κℕ 3))
M′-3 = refl

M-true : outcome (eval 100 (atTrue ⟦ compileᴱ M⊢ ⟧)) ≡ just (0 , blame)
M-true = refl

M′-true : outcome (eval 100 (atTrue ⟦ compileᴱ M′⊢ ⟧))
  ≡ just (0 , $ (κ𝔹 true))
M′-true = refl

M′≴M : [] ⊢ compileᴱ M′⊢ ≲ compileᴱ M⊢ ⦂ ★ ⇒ ★ → ⊥
M′≴M h with Obs≲.const→ (h atTrue tt tt) (κ𝔹 true)
  (_ , _ , outcomeTrace (from-just (eval 100 (atTrue ⟦ compileᴱ M′⊢ ⟧))))
M′≴M h | _ , _ , r with ↠→^ r
  | ↠→^ (outcomeTrace (from-just (eval 100 (atTrue ⟦ compileᴱ M⊢ ⟧))))
M′≴M h | _ , _ , r | _ , r₁ | _ , b = valBlame r₁ ($ _) b

------------------------------------------------------------------------
-- Equivalences
------------------------------------------------------------------------

app⊢ : 0 G.∣ [] ⊢ (G.ƛ ‵ `ℕ ⇒ (G.` 0)) G.·[ 0 ] G.$ (κℕ 3) ⦂ ‵ `ℕ
app⊢ = G.⊢· (G.⊢ƛ (G.⊢` Z)) (G.⊢$ (κℕ 3)) (id (‵ `ℕ))

app≃3 : compileᴱ app⊢ ≃ᶜ $ (κℕ 3) ⦂ ‵ `ℕ
app≃3 = ⇝-≃ (G.⊢$ (κℕ 3)) (compiled⊢ app⊢)
  (_ , _ , outcomeTrace (from-just (eval 100 (compileᴱ app⊢))))

F⊢ : 0 G.∣ [] ⊢ G.Λ (G.ƛ X ⇒ (G.` 0)) ⦂ `∀ (X ⇒ X)
F⊢ = G.⊢Λ {zero∈A = ∈-fun-left var-∈} (G.ƛ _ ⇒ _) (G.⊢ƛ (G.⊢` Z))

I⊢ : 0 G.∣ [] ⊢ G.ƛ ‵ `ℕ ⇒ (G.` 0) ⦂ ‵ `ℕ ⇒ ‵ `ℕ
I⊢ = G.⊢ƛ (G.⊢` Z)

F≃I : tyApp (compileᴱ F⊢) (X ⇒ X) (‵ `ℕ ⇒ ‵ `ℕ) · compileᴱ I⊢
  ≃ᶜ compileᴱ I⊢ ⦂ ‵ `ℕ ⇒ ‵ `ℕ
F≃I = go (from-just (eval 100 P)) tt
  where
  P = tyApp (compileᴱ F⊢) (X ⇒ X) (‵ `ℕ ⇒ ‵ `ℕ) · compileᴱ I⊢

  Returned : EvalOutcome P → Set
  Returned (returned r) = ⊤
  Returned (blamed χs r) = ⊥

  go : (o : EvalOutcome P) → Returned o
    → P ≃ᶜ compileᴱ I⊢ ⦂ ‵ `ℕ ⇒ ‵ `ℕ
  go (returned (result _ _ _ r v)) tt = free-id-≃ I⊢ (G.ƛ _ ⇒ _) F⊢ r v
