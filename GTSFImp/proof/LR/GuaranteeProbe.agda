module proof.LR.GuaranteeProbe where

-- File Charter:
--   * Probe (notes/logrel-dgg.md, Section 7, "The guarantee"): the
--     dynamic gradual guarantee (`LR.Guarantee`) at compiled program
--     pairs.
--   * p3 (`proof.LR.ReachProbe`): both programs return.  Part 1, at the
--     left's run, gives the right's value related at every stage; by
--     determinism it is the value `eval` finds.
--   * b: left `(λx:ℕ. x) ((λy:★. y) true)` blames (the argument cast
--     `★ ⇒ ℕ` fails); right `(λx:★. x) ((λy:★. y) true)` returns.  Part 3,
--     at the right's run, says the left reaches a related value or
--     blames; the left blames, so it is the second.

open import Data.Bool using (true)
open import Data.Empty using (⊥-elim)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (zero)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁;
  proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import GradualTerms
open import GradualTypeCheck
open import Imprecision
open import GradualTermImprecision
open import Primitives
open import CastTerms using (Term; Value) renaming (blame to blameᵀ)
open import Reduction using (StoreChanges; _—↠[_]_)
open import Eval using (eval; EvalOutcome; EvalResult; returned; blamed;
  term; changes; trace; value)
open import LR.Elaborate using (compileᴱ)
import LR.Precision as LP
open import LR.Semantic using (Guarantee; Related)
open import LR.Relation using (≺)
open import LR.Guarantee using (dynamic-gradual-guarantee)
open import proof.Reduction.Determinism using (det-value-↠)
open import proof.LR.Guarantee using (↠→^; valBlame)
open import proof.LR.ReachProbe using (p3L; p3R; p3L-⊢; p3R-⊢; p3-prec;
  p3L-runs; p3R-runs; gas; outcome; ret; blm; cons; ℕᵗ; 𝔹ᵗ)

-- the result of a run that returned
resultOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ ret → EvalResult M
resultOf (just (returned r)) refl = r
resultOf (just (blamed χs ss)) ()
resultOf nothing ()

------------------------------------------------------------------------
-- p3: both return
------------------------------------------------------------------------

L₃ R₃ : Term zero
L₃ = compileᴱ p3L-⊢
R₃ = compileᴱ p3R-⊢

l₃ : EvalResult L₃
l₃ = resultOf (eval gas L₃) p3L-runs

r₃ : EvalResult R₃
r₃ = resultOf (eval gas R₃) p3R-runs

-- part 1 at the left's run gives a related right value, and it is the
-- value `eval` finds for the right
p3-same : ∀ {A B} {q : LP.[] LP.⊢ A ⊑ B} → Guarantee q L₃ R₃
  → ∃[ Δ ] Σ[ χs′ ∈ StoreChanges zero Δ ] ∃[ V′ ]
      (Related ≺ q χs′ (term l₃) V′
       × _≡_ {A = Σ[ Δ′ ∈ _ ] (StoreChanges zero Δ′ × Term Δ′)}
           (Δ , χs′ , V′) (_ , changes r₃ , term r₃))
p3-same g with proj₁ g (term l₃) (changes l₃) (trace l₃) (value l₃)
p3-same g | Δ , χs′ , V′ , sr , vr , rel =
  Δ , χs′ , V′ , rel ,
  det-value-↠ (proj₂ (↠→^ sr)) vr (trace r₃) (value r₃)

p3-checked : ∃[ Δ ] Σ[ χs′ ∈ StoreChanges zero Δ ] ∃[ V′ ]
  Σ[ q ∈ LP.[] LP.⊢ ★ ⊑ ★ ]
    (Related ≺ q χs′ (term l₃) V′
     × _≡_ {A = Σ[ Δ′ ∈ _ ] (StoreChanges zero Δ′ × Term Δ′)}
         (Δ , χs′ , V′) (_ , changes r₃ , term r₃))
p3-checked with dynamic-gradual-guarantee p3-prec p3L-⊢ p3R-⊢
p3-checked | q , g with p3-same g
p3-checked | q , g | Δ , χs′ , V′ , rel , eq = Δ , χs′ , V′ , q , rel , eq

------------------------------------------------------------------------
-- b: the more precise side blames
------------------------------------------------------------------------

innerB : GTerm zero
innerB = (ƛ ★ ⇒ ` 0) ·[ 1 ] $ (κ𝔹 true)

bL bR : GTerm zero
bL = (ƛ ℕᵗ ⇒ ` 0) ·[ 0 ] innerB
bR = (ƛ ★ ⇒ ` 0) ·[ 0 ] innerB

bL-⊢ : zero ∣ [] ⊢ bL ⦂ ℕᵗ
bL-⊢ = fromJust (type-check-expect 0 [] bL ℕᵗ) is-just

bR-⊢ : zero ∣ [] ⊢ bR ⦂ ★
bR-⊢ = fromJust (type-check-expect 0 [] bR ★) is-just

b-prec : idᵐ ∣ [] ⊢ᴳ bL ⊑ bR ⦂ ℕᵗ ⊑ ★ ∶ ι⊑★
b-prec =
  ·⊑·ᴳ {pA = ι⊑★} (ƛ⊑ƛᴳ (x⊑xᴳ Zⁱ))
    (·⊑·ᴳ {pA = ★⊑★} (ƛ⊑ƛᴳ (x⊑xᴳ Zⁱ)) (κ⊑κᴳ (κ𝔹 true))
      (cons ★ 𝔹ᵗ is-just) (cons ★ 𝔹ᵗ is-just))
    (cons ℕᵗ ★ is-just) (cons ★ ★ is-just)

Lb Rb : Term zero
Lb = compileᴱ bL-⊢
Rb = compileᴱ bR-⊢

bL-runs : outcome (eval gas Lb) ≡ blm
bL-runs = refl

bR-runs : outcome (eval gas Rb) ≡ ret
bR-runs = refl

-- the left's run to blame
blameOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ blm → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (M —↠[ χs ] blameᵀ)
blameOf (just (returned r)) ()
blameOf (just (blamed χs ss)) refl = _ , χs , ss
blameOf nothing ()

rb : EvalResult Rb
rb = resultOf (eval gas Rb) bR-runs

-- part 3 at the right's run: the left reaches no value, so it blames
b-part3′ : ∀ {A B} {q : LP.[] LP.⊢ A ⊑ B} → Guarantee q Lb Rb
  → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (Lb —↠[ χs ] blameᵀ)
b-part3′ g
    with proj₁ (proj₂ (proj₂ g)) (term rb) (changes rb) (trace rb)
           (value rb)
b-part3′ g | inj₁ (Δ , χs , V , sl , vl , rel) =
  ⊥-elim (valBlame (proj₂ (↠→^ sl)) vl
    (proj₂ (↠→^ (proj₂ (proj₂ (blameOf (eval gas Lb) bL-runs))))))
b-part3′ g | inj₂ b = b

b-part3 : ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (Lb —↠[ χs ] blameᵀ)
b-part3 with dynamic-gradual-guarantee b-prec bL-⊢ bR-⊢
b-part3 | q , g = b-part3′ g
