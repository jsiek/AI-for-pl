module GradualGuaranteeExamples where

-- File Charter:
--   * The dynamic gradual guarantee (`GradualGuarantee`) at compiled
--     program pairs, run by `Eval.eval`.  Part 1 is the field
--     `left-value` of observational precision (`ObservationalPrecision`),
--     part 3 the field `right-value`.
--   * idℕ: left `(λx:ℕ. x) 3 : ℕ`, right `(λx:★. x) 3 : ★`.  Part 1, at
--     the left's run to 3, says the right returns 3 itself or 3
--     injected into ★ (`ConstOrInj`); the right's run returns 3 under
--     a cast, so it is the injection.
--   * add: left `(λx:ℕ. x) 3 + 1`, right `(λx:★. x) 3 + 1`, both at ℕ.
--     Part 3, at the right's run, says the left returns the same
--     constant (it does not blame): both return 4.
--   * b: left `(λx:ℕ. x) ((λy:★. y) true)` blames (the argument cast
--     `★ ⇒ ℕ` fails); right `(λx:★. x) ((λy:★. y) true)` returns.  Part
--     3, at the right's run, takes its blame branch.
--   * Memory: the lemmas are generic in the programs, and each instance
--     is one application with its implicit arguments given.  The `eval`
--     results are `abstract`.  A `with` over a concrete compiled-program
--     instance, or unifying an unfolded statement, makes Agda evaluate
--     the compiled programs during unification (over 28 GB of heap).

open import Data.Bool using (true)
open import Data.Empty using (⊥-elim)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Consistency using (_∼_; Env∼; _⊢_∼_)
open import GradualTerms
open import GradualTypeCheck using (type-check-expect; consistent?;
  IsJust; is-just; fromJust)
open import Imprecision
open import GradualTermImprecision
open import Primitives
open import CastTerms using (Term; $; _⟨_⟩) renaming (blame to blameᵀ)
open import Reduction using (StoreChanges; _—↠[_]_; ConstOrInj)
open import Eval using (eval; EvalOutcome; EvalResult; returned; blamed;
  term; changes; trace; value)
open import Elaborate using (compileᴱ)
open import Determinism using (det-↠-value; ↠-value-blame)
open import ObservationalPrecision using (module _⊑ᵒᵇˢ_⦂_⊑_)
open _⊑ᵒᵇˢ_⦂_⊑_ using (left-value; right-value)
open import GradualGuarantee using (dynamic-gradual-guarantee)

------------------------------------------------------------------------
-- Running compiled programs
------------------------------------------------------------------------

gas : ℕ
gas = 300

data Out : Set where
  ret blm noGas : Out

outcome : ∀ {M : Term zero} → Maybe (EvalOutcome M) → Out
outcome (just (returned r)) = ret
outcome (just (blamed χs ss)) = blm
outcome nothing = noGas

-- the result of a run that returned
resultOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ ret → EvalResult M
resultOf (just (returned r)) refl = r
resultOf (just (blamed χs ss)) ()
resultOf nothing ()

-- the run of a program that blamed
blameOf : ∀ {M : Term zero} (o : Maybe (EvalOutcome M))
  → outcome o ≡ blm
  → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ] (M —↠[ χs ] blameᵀ)
blameOf (just (returned r)) ()
blameOf (just (blamed χs ss)) refl = _ , χs , ss
blameOf nothing ()

cons : ∀ {Δ} (A B : Ty Δ) → IsJust (consistent? A B) → A ∼ B
cons A B ok = fromJust (consistent? A B) ok

ℕᵗ : ∀ {Δ} → Ty Δ
ℕᵗ = ‵ `ℕ

------------------------------------------------------------------------
-- Generic readings of the guarantee
------------------------------------------------------------------------

module _ {μ : ImpEnv zero} {M M′ : GTerm zero} {A B : Ty zero}
    {p : μ ⊢ A ⊑ B} (M⊑ : μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ B) where

  -- part 1 at a returning left run, read at the right's returning run
  part1-at : (l : EvalResult (compileᴱ M⊢))
    (r : EvalResult (compileᴱ M′⊢))
    → ∀ {ι} → A ≡ ‵ ι
    → ∃[ κ ] (term l ≡ $ κ × ConstOrInj ι κ (term r))
  part1-at l r eq
      with left-value (dynamic-gradual-guarantee M⊑ M⊢ M′⊢)
             (term l) (changes l) (trace l) (value l)
  part1-at l r eq | Δ , χs′ , V′ , sr , vr , obs
      with det-↠-value sr vr (trace r) (value r)
  part1-at l r eq | Δ , χs′ , V′ , sr , vr , obs | refl = obs eq

  -- part 3 at a returning right run, read at the left's returning run
  part3-at : (r : EvalResult (compileᴱ M′⊢))
    (l : EvalResult (compileᴱ M⊢))
    → ∀ {ι} → B ≡ ‵ ι
    → ∃[ κ ] (term l ≡ $ κ × term r ≡ $ κ)
  part3-at r l eq
      with right-value (dynamic-gradual-guarantee M⊑ M⊢ M′⊢)
             (term r) (changes r) (trace r) (value r)
  part3-at r l eq | inj₂ (Δ , χs , b) =
    ⊥-elim (↠-value-blame (trace l) (value l) b)
  part3-at r l eq | inj₁ (Δ , χs , V , sl , vl , obs)
      with det-↠-value sl vl (trace l) (value l)
  part3-at r l eq | inj₁ (Δ , χs , V , sl , vl , obs) | refl = obs eq

  -- part 3 at a returning right run, when the left blames: the left
  -- reaches no value, so part 3 gives the left's blame
  blames-at : EvalResult (compileᴱ M′⊢)
    → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ]
        (compileᴱ M⊢ —↠[ χs ] blameᵀ)
    → ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ]
        (compileᴱ M⊢ —↠[ χs ] blameᵀ)
  blames-at r lb
      with right-value (dynamic-gradual-guarantee M⊑ M⊢ M′⊢)
             (term r) (changes r) (trace r) (value r)
  blames-at r lb | inj₁ (Δ , χs , V , sl , vl , obs) =
    ⊥-elim (↠-value-blame sl vl (proj₂ (proj₂ lb)))
  blames-at r lb | inj₂ b = b

------------------------------------------------------------------------
-- idℕ: a constant against its injection
------------------------------------------------------------------------

idL idR : GTerm zero
idL = (ƛ ℕᵗ ⇒ ` 0) ·[ 0 ] $ (κℕ 3)
idR = (ƛ ★ ⇒ ` 0) ·[ 0 ] $ (κℕ 3)

idL-⊢ : zero ∣ [] ⊢ idL ⦂ ℕᵗ
idL-⊢ = fromJust (type-check-expect 0 [] idL ℕᵗ) is-just

idR-⊢ : zero ∣ [] ⊢ idR ⦂ ★
idR-⊢ = fromJust (type-check-expect 0 [] idR ★) is-just

id-prec : idᵐ ∣ [] ⊢ᴳ idL ⊑ idR ⦂ ℕᵗ ⊑ ★ ∶ ι⊑★
id-prec = ·⊑·ᴳ {pA = ι⊑★} (ƛ⊑ƛᴳ (x⊑xᴳ Zⁱ)) (κ⊑κᴳ (κℕ 3))
  (cons ℕᵗ ℕᵗ is-just) (cons ★ ℕᵗ is-just)

idL-runs : outcome (eval gas (compileᴱ idL-⊢)) ≡ ret
idL-runs = refl

idR-runs : outcome (eval gas (compileᴱ idR-⊢)) ≡ ret
idR-runs = refl

abstract
  l₁ : EvalResult (compileᴱ idL-⊢)
  l₁ = resultOf (eval gas (compileᴱ idL-⊢)) idL-runs

  r₁ : EvalResult (compileᴱ idR-⊢)
  r₁ = resultOf (eval gas (compileᴱ idR-⊢)) idR-runs

  -- the left returns 3
  l₁-three : term l₁ ≡ $ (κℕ 3)
  l₁-three = refl

  -- the right returns 3 under a cast
  r₁-cast : ∃[ μ ] ∃[ c ] (term r₁ ≡ _⟨_⟩ ($ (κℕ 3)) {μ} {ℕᵗ} {★} c)
  r₁-cast = _ , _ , refl

-- part 1: the left returns a constant κ, and the right κ itself or κ
-- injected
id-part1 : ∃[ κ ] (term l₁ ≡ $ κ × ConstOrInj `ℕ κ (term r₁))
id-part1 =
  part1-at {μ = idᵐ} {A = ℕᵗ} {B = ★} {p = ι⊑★} id-prec idL-⊢ idR-⊢
    l₁ r₁ refl

-- the observation at a known left constant
at-const : ∀ {Θ Θ′ ι κ} {V : Term Θ} {V′ : Term Θ′} → V ≡ $ κ
  → ∃[ κ′ ] (V ≡ $ κ′ × ConstOrInj ι κ′ V′) → ConstOrInj ι κ V′
at-const refl (κ′ , refl , o) = o

-- so the right returns 3 itself or 3 injected; with `r₁-cast`, it is 3
-- under an injection
id-three : ConstOrInj `ℕ (κℕ 3) (term r₁)
id-three = at-const l₁-three id-part1

------------------------------------------------------------------------
-- add: the same constant on both sides
------------------------------------------------------------------------

addL addR : GTerm zero
addL = idL ⊕[ addℕ at 1 ] $ (κℕ 1)
addR = idR ⊕[ addℕ at 1 ] $ (κℕ 1)

addL-⊢ : zero ∣ [] ⊢ addL ⦂ ℕᵗ
addL-⊢ = fromJust (type-check-expect 0 [] addL ℕᵗ) is-just

addR-⊢ : zero ∣ [] ⊢ addR ⦂ ℕᵗ
addR-⊢ = fromJust (type-check-expect 0 [] addR ℕᵗ) is-just

add-prec : idᵐ ∣ [] ⊢ᴳ addL ⊑ addR ⦂ ℕᵗ ⊑ ℕᵗ ∶ ι⊑ι
add-prec = ⊕⊑⊕ᴳ addℕ id-prec (cons ℕᵗ ℕᵗ is-just) (cons ★ ℕᵗ is-just)
  (κ⊑κᴳ (κℕ 1)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just)

addL-runs : outcome (eval gas (compileᴱ addL-⊢)) ≡ ret
addL-runs = refl

addR-runs : outcome (eval gas (compileᴱ addR-⊢)) ≡ ret
addR-runs = refl

abstract
  l₂ : EvalResult (compileᴱ addL-⊢)
  l₂ = resultOf (eval gas (compileᴱ addL-⊢)) addL-runs

  r₂ : EvalResult (compileᴱ addR-⊢)
  r₂ = resultOf (eval gas (compileᴱ addR-⊢)) addR-runs

  -- the right returns 4
  r₂-four : term r₂ ≡ $ (κℕ 4)
  r₂-four = refl

-- part 3: the left returns the right's constant
add-part3 : ∃[ κ ] (term l₂ ≡ $ κ × term r₂ ≡ $ κ)
add-part3 =
  part3-at {μ = idᵐ} {A = ℕᵗ} {B = ℕᵗ} {p = ι⊑ι} add-prec addL-⊢ addR-⊢
    r₂ l₂ refl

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
      (cons ★ (‵ `𝔹) is-just) (cons ★ (‵ `𝔹) is-just))
    (cons ℕᵗ ★ is-just) (cons ★ ★ is-just)

bL-runs : outcome (eval gas (compileᴱ bL-⊢)) ≡ blm
bL-runs = refl

bR-runs : outcome (eval gas (compileᴱ bR-⊢)) ≡ ret
bR-runs = refl

abstract
  lb : ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ]
         (compileᴱ bL-⊢ —↠[ χs ] blameᵀ)
  lb = blameOf (eval gas (compileᴱ bL-⊢)) bL-runs

  rb : EvalResult (compileᴱ bR-⊢)
  rb = resultOf (eval gas (compileᴱ bR-⊢)) bR-runs

-- part 3: the left blames
b-part3 : ∃[ Δ ] Σ[ χs ∈ StoreChanges zero Δ ]
  (compileᴱ bL-⊢ —↠[ χs ] blameᵀ)
b-part3 =
  blames-at {μ = idᵐ} {A = ℕᵗ} {B = ★} {p = ι⊑★} b-prec bL-⊢ bR-⊢ rb lb
