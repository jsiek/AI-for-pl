module proof.LR.GuaranteeProbe where

-- File Charter:
--   * Probe (notes/logrel-dgg.md, Section 7, "The guarantee"): the
--     dynamic gradual guarantee (`GradualGuarantee`) at compiled program
--     pairs.
--   * p3 (`proof.LR.ReachProbe`): both programs return.  Part 1, at the
--     left's run, gives the right's value related at every stage; by
--     determinism it is the value `eval` finds.
--   * b: left `(λx:ℕ. x) ((λy:★. y) true)` blames (the argument cast
--     `★ ⇒ ℕ` fails); right `(λx:★. x) ((λy:★. y) true)` returns.  Part 3,
--     at the right's run, says the left reaches a related value or
--     blames; the left blames, so it is the second.
--   * Memory: the lemmas are generic in the programs, and each instance
--     is one application.  The `eval` results are `abstract`.  A `with`
--     over a concrete instance makes Agda evaluate the compiled programs
--     during unification (over 28 GB of heap).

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
open import GradualGuarantee using (dynamic-gradual-guarantee)
open import proof.Reduction.Determinism using (det-value-↠)
open import proof.LR.Guarantee using (↠→^; valBlame)
open import proof.LR.ReachProbe using (p3L-⊢; p3R-⊢; p3-prec;
  p3L-runs; p3R-runs; gas; outcome; ret; blm; cons; ℕᵗ; 𝔹ᵗ)

-- the result of a run that returned
resultOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ ret → EvalResult M
resultOf (just (returned r)) refl = r
resultOf (just (blamed χs ss)) ()
resultOf nothing ()

-- the run of a program that blamed
blameOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ blm → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (M —↠[ χs ] blameᵀ)
blameOf (just (returned r)) ()
blameOf (just (blamed χs ss)) refl = _ , χs , ss
blameOf nothing ()

------------------------------------------------------------------------
-- Generic readings of the guarantee
------------------------------------------------------------------------

-- part 1 at a returning left run: the right's value is related, and it
-- is the value of any returning right run
Same : ∀ {A B} {L R : Term zero} → LP.[] LP.⊢ A ⊑ B
  → EvalResult L → EvalResult R → Set₁
Same q l r = ∃[ Δ ] Σ[ χs′ ∈ StoreChanges zero Δ ] ∃[ V′ ]
  (Related ≺ q χs′ (term l) V′
   × _≡_ {A = Σ[ Δ′ ∈ _ ] (StoreChanges zero Δ′ × Term Δ′)}
       (Δ , χs′ , V′) (_ , changes r , term r))

same : ∀ {A B} {L R : Term zero} {q : LP.[] LP.⊢ A ⊑ B}
  → Guarantee q L R → (l : EvalResult L) (r : EvalResult R) → Same q l r
same g l r with proj₁ g (term l) (changes l) (trace l) (value l)
same g l r | Δ , χs′ , V′ , sr , vr , rel =
  Δ , χs′ , V′ , rel ,
  det-value-↠ (proj₂ (↠→^ sr)) vr (trace r) (value r)

-- part 3 at a returning right run, when the left blames: the left
-- reaches no value, so part 3 takes its blame branch
Blames : Term zero → Set
Blames L = ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (L —↠[ χs ] blameᵀ)

blames : ∀ {A B} {L R : Term zero} {q : LP.[] LP.⊢ A ⊑ B}
  → Guarantee q L R → EvalResult R → Blames L → Blames L
blames g r lb
    with proj₁ (proj₂ (proj₂ g)) (term r) (changes r) (trace r) (value r)
blames g r lb | inj₁ (Δ , χs , V , sl , vl , rel) =
  ⊥-elim (valBlame (proj₂ (↠→^ sl)) vl (proj₂ (↠→^ (proj₂ (proj₂ lb)))))
blames g r lb | inj₂ b = b

------------------------------------------------------------------------
-- p3: both return
------------------------------------------------------------------------

abstract
  l₃ : EvalResult (compileᴱ p3L-⊢)
  l₃ = resultOf (eval gas (compileᴱ p3L-⊢)) p3L-runs

  r₃ : EvalResult (compileᴱ p3R-⊢)
  r₃ = resultOf (eval gas (compileᴱ p3R-⊢)) p3R-runs

g₃ = dynamic-gradual-guarantee p3-prec p3L-⊢ p3R-⊢

p3-checked : Σ[ q ∈ LP.[] LP.⊢ ★ ⊑ ★ ] Same q l₃ r₃
p3-checked = proj₁ g₃ , same {q = proj₁ g₃} (proj₂ g₃) l₃ r₃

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

bL-runs : outcome (eval gas (compileᴱ bL-⊢)) ≡ blm
bL-runs = refl

bR-runs : outcome (eval gas (compileᴱ bR-⊢)) ≡ ret
bR-runs = refl

abstract
  lb : Blames (compileᴱ bL-⊢)
  lb = blameOf (eval gas (compileᴱ bL-⊢)) bL-runs

  rb : EvalResult (compileᴱ bR-⊢)
  rb = resultOf (eval gas (compileᴱ bR-⊢)) bR-runs

gb = dynamic-gradual-guarantee b-prec bL-⊢ bR-⊢

b-part3 : Blames (compileᴱ bL-⊢)
b-part3 = blames {q = proj₁ gb} (proj₂ gb) rb lb
