module proof.LR.ReachProbe where

-- File Charter:
--   * Probe (notes/cast-reachability.md): the open rows `∀instOnly` and
--     `genInstPair` of the cast lemma are reached by compiled programs.
--   * Each row's two source programs are related by source term
--     precision, checked by `GradualTypeCheck`, compiled by `compileᴱ`;
--     the argument casts are read off the compiled terms (their shape
--     and endpoint types), and the programs are run.
--   * p1, p2: the casts of the notes' examples.  Their argument types
--     (∀X.∀W.X→W, ∀Y.★→Y) have no value that returns, so every run
--     blames.  p3, p4: the same rows on inhabited types (one more
--     argument W), where all four programs return.
--   * Not part of `All.agda`.

import Data.Fin as Fin
open import Data.Bool using (true)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import GradualTerms
open import GradualTypeCheck
open import Imprecision
open import Consistency using (_∼_; Env∼; _⊢_∼_; id; _↦_; ∀ᶜ_; _!; ？_;
  inst_; gen_; bot-elim; bot-intro)
open import GradualTermImprecision
open import Primitives
open import Eval using (eval; EvalOutcome; returned; blamed)
open import LR.Elaborate using (compileᴱ)
open import CastTerms using (Term; _·_; _⟨_⟩)

------------------------------------------------------------------------
-- Reading casts
------------------------------------------------------------------------

data Sh : Set where
  sidX : ℕ → Sh
  sidι sid★ sbotE sbotI : Sh
  s↦ : Sh → Sh → Sh
  s∀ s! s？ sinst sgen : Sh → Sh

sh : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Sh
sh (id (＇ X)) = sidX (Fin.toℕ X)
sh (id (‵ ι)) = sidι
sh (id ★) = sid★
sh (c ↦ d) = s↦ (sh c) (sh d)
sh (∀ᶜ c) = s∀ (sh c)
sh (c !) = s! (sh c)
sh (？ c) = s？ (sh c)
sh ((inst c) _) = sinst (sh c)
sh ((gen c) _) = sgen (sh c)
sh bot-elim = sbotE
sh bot-intro = sbotI

-- the cast on the argument of a top-level application
argCast : Term 0 → Maybe Sh
argCast (L · (M ⟨ c ⟩)) = just (sh c)
argCast _ = nothing

argTys : Term 0 → Maybe (Ty 0 × Ty 0)
argTys (L · (_⟨_⟩ M {A = A} {B = B} c)) = just (A , B)
argTys _ = nothing

data Out : Set where
  ret blm noGas : Out

outcome : ∀ {M : Term 0} → Maybe (EvalOutcome M) → Out
outcome (just (returned r)) = ret
outcome (just (blamed χs ss)) = blm
outcome nothing = noGas

gas : ℕ
gas = 300

cons : ∀ {Δ} (A B : Ty Δ) → IsJust (consistent? A B) → A ∼ B
cons A B ok = fromJust (consistent? A B) ok

ℕᵗ : ∀ {Δ} → Ty Δ
ℕᵗ = ‵ `ℕ

v0 : ∀ {Δ} → Ty (Data.Nat.suc Δ)
v0 = ＇ Fin.zero

v1 : ∀ {Δ} → Ty (Data.Nat.suc (Data.Nat.suc Δ))
v1 = ＇ Fin.suc Fin.zero

------------------------------------------------------------------------
-- Values of polymorphic type
------------------------------------------------------------------------

-- A type variable is not consistent with ★ in the source (only with an
-- instantiated one), so `Λ` alone cannot build ∀X.∀W.X→W; passing
-- `λy:★. y` at that type does (the argument is a `gen` proxy).
g : Ty 0 → GTerm 0
g T = (ƛ T ⇒ ` 0) ·[ 0 ] (ƛ ★ ⇒ ` 0)

g⊑g : ∀ {T T′} (p : idᵐ ⊢ T ⊑ T′)
  → IsJust (consistent? T (★ ⇒ ★)) → IsJust (consistent? T′ (★ ⇒ ★))
  → idᵐ ∣ [] ⊢ᴳ g T ⊑ g T′ ⦂ T ⊑ T′ ∶ p
g⊑g {T} {T′} p ok ok′ =
  ·⊑·ᴳ {pA = p} (ƛ⊑ƛᴳ (x⊑xᴳ Zⁱ)) (ƛ⊑ƛᴳ {pA = ★⊑★} (x⊑xᴳ Zⁱ))
    (cons T (★ ⇒ ★) ok) (cons T′ (★ ⇒ ★) ok′)

∀XW : Ty 0          -- ∀X.∀W.X→W
∀XW = `∀ (`∀ (v1 ⇒ v0))

∀★Y : Ty 0          -- ∀Y.★→Y
∀★Y = `∀ (★ ⇒ v0)

∀Z★ : Ty 0          -- ∀Z.Z→★
∀Z★ = `∀ (v0 ⇒ ★)

-- ∀X.∀W.X→W ⊑ ∀Y.★→Y: X left-only, W paired with Y
pXW : idᵐ ⊢ ∀XW ⊑ ∀★Y
pXW = ∀⊑ nonvar-all (∈-all (∈-fun-left var-∈))
        (∀⊑∀ (⇒⊑⇒ (X⊑★ refl) X⊑X))

-- ∀X.∀W.X→W ⊑ ∀Z.Z→★: X paired with Z, W left-only
pXZ : idᵐ ⊢ ∀XW ⊑ ∀Z★
pXZ = ∀⊑∀ (∀⊑ nonvar-fun (∈-fun-right (∉-var fin-zero≢suc) var-∈)
             (⇒⊑⇒ X⊑X (X⊑★ refl)))

------------------------------------------------------------------------
-- Row 1: `∀instOnly` into `∀⊑∀`
------------------------------------------------------------------------

-- the parameter ∀X.X→★ on both sides
f1 : GTerm 0
f1 = ƛ ∀Z★ ⇒ ((` 0 `[ ℕᵗ ]) ·[ 1 ] $ (κℕ 3))

p1L p1R : GTerm 0
p1L = f1 ·[ 2 ] g ∀XW
p1R = f1 ·[ 2 ] g ∀★Y

p1L-⊢ : 0 ∣ [] ⊢ p1L ⦂ ★
p1L-⊢ = fromJust (type-check-expect 0 [] p1L ★) is-just

p1R-⊢ : 0 ∣ [] ⊢ p1R ⦂ ★
p1R-⊢ = fromJust (type-check-expect 0 [] p1R ★) is-just

-- left: ∀ᶜ (inst (id X ↦ W!)) : ∀X.∀W.X→W ∼ ∀X.X→★
p1L-cast : argCast (compileᴱ p1L-⊢)
  ≡ just (s∀ (sinst (s↦ (sidX 1) (s! (sidX 0)))))
p1L-cast = refl

p1L-tys : argTys (compileᴱ p1L-⊢) ≡ just (∀XW , ∀Z★)
p1L-tys = refl

-- right: inst (gen ((Z!) ↦ (Y!))) : ∀Y.★→Y ∼ ∀Z.Z→★
p1R-cast : argCast (compileᴱ p1R-⊢)
  ≡ just (sinst (sgen (s↦ (s! (sidX 0)) (s! (sidX 1)))))
p1R-cast = refl

p1R-tys : argTys (compileᴱ p1R-⊢) ≡ just (∀★Y , ∀Z★)
p1R-tys = refl

p1L-runs : outcome (eval gas (compileᴱ p1L-⊢)) ≡ blm
p1L-runs = refl

p1R-runs : outcome (eval gas (compileᴱ p1R-⊢)) ≡ blm
p1R-runs = refl

-- source precision: the arguments at `∀⊑` (X left-only), the
-- parameter at `∀⊑∀`
p1-prec : idᵐ ∣ [] ⊢ᴳ p1L ⊑ p1R ⦂ ★ ⊑ ★ ∶ ★⊑★
p1-prec =
  ·⊑·ᴳ {pA = ∀⊑∀ (⇒⊑⇒ X⊑X ★⊑★)}
    (ƛ⊑ƛᴳ
      (·⊑·ᴳ {pA = ι⊑ι}
        ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι (⇒⊑⇒ ι⊑ι ★⊑★))
        (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just)))
    (g⊑g pXW is-just is-just)
    (cons ∀Z★ ∀XW is-just) (cons ∀Z★ ∀★Y is-just)

------------------------------------------------------------------------
-- Row 2: `genInstPair`
------------------------------------------------------------------------

-- the parameter: ∀X.∀W.X→W on the left, ∀Z.Z→★ on the right
f2L f2R : GTerm 0
f2L = ƛ ∀XW ⇒ (((` 0 `[ ℕᵗ ]) `[ ℕᵗ ]) ·[ 1 ] $ (κℕ 3))
f2R = ƛ ∀Z★ ⇒ ((` 0 `[ ℕᵗ ]) ·[ 1 ] $ (κℕ 3))

-- the argument ∀W.★→W on both sides
p2L p2R : GTerm 0
p2L = f2L ·[ 2 ] g ∀★Y
p2R = f2R ·[ 2 ] g ∀★Y

p2L-⊢ : 0 ∣ [] ⊢ p2L ⦂ ℕᵗ
p2L-⊢ = fromJust (type-check-expect 0 [] p2L ℕᵗ) is-just

p2R-⊢ : 0 ∣ [] ⊢ p2R ⦂ ★
p2R-⊢ = fromJust (type-check-expect 0 [] p2R ★) is-just

-- left: gen (∀ᶜ ((X!) ↦ id W)) : ∀W.★→W ∼ ∀X.∀W.X→W
p2L-cast : argCast (compileᴱ p2L-⊢)
  ≡ just (sgen (s∀ (s↦ (s! (sidX 1)) (sidX 0))))
p2L-cast = refl

p2L-tys : argTys (compileᴱ p2L-⊢) ≡ just (∀★Y , ∀XW)
p2L-tys = refl

-- right: the same cast as row 1's right
p2R-cast : argCast (compileᴱ p2R-⊢)
  ≡ just (sinst (sgen (s↦ (s! (sidX 0)) (s! (sidX 1)))))
p2R-cast = refl

p2L-runs : outcome (eval gas (compileᴱ p2L-⊢)) ≡ blm
p2L-runs = refl

p2R-runs : outcome (eval gas (compileᴱ p2R-⊢)) ≡ blm
p2R-runs = refl

-- source precision: the arguments at `∀⊑∀`, the parameter at
-- `∀⊑∀ (∀⊑ …)` (X paired with Z, W left-only)
p2-prec : idᵐ ∣ [] ⊢ᴳ p2L ⊑ p2R ⦂ ℕᵗ ⊑ ★ ∶ ι⊑★
p2-prec =
  ·⊑·ᴳ {pA = pXZ}
    (ƛ⊑ƛᴳ
      (·⊑·ᴳ {pA = ι⊑ι}
        ([]⊑ᴳ
          ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι
            (∀⊑ nonvar-fun (∈-fun-right ∉-base var-∈)
              (⇒⊑⇒ ι⊑ι (X⊑★ refl))))
          ι⊑★ (⇒⊑⇒ ι⊑ι ι⊑★))
        (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just)))
    (g⊑g (∀⊑∀ (⇒⊑⇒ ★⊑★ X⊑X)) is-just is-just)
    (cons ∀XW ∀★Y is-just) (cons ∀Z★ ∀★Y is-just)

------------------------------------------------------------------------
-- The same rows on inhabited types: both programs return
------------------------------------------------------------------------

-- ∀X.∀W.X→W→W, ∀Y.★→Y→Y, ∀Z.Z→★→★, from `λy:★. λw:★. w`
h : Ty 0 → GTerm 0
h T = (ƛ T ⇒ ` 0) ·[ 0 ] (ƛ ★ ⇒ (ƛ ★ ⇒ ` 0))

h⊑h : ∀ {T T′} (p : idᵐ ⊢ T ⊑ T′)
  → IsJust (consistent? T (★ ⇒ ★ ⇒ ★))
  → IsJust (consistent? T′ (★ ⇒ ★ ⇒ ★))
  → idᵐ ∣ [] ⊢ᴳ h T ⊑ h T′ ⦂ T ⊑ T′ ∶ p
h⊑h {T} {T′} p ok ok′ =
  ·⊑·ᴳ {pA = p} (ƛ⊑ƛᴳ (x⊑xᴳ Zⁱ))
    (ƛ⊑ƛᴳ {pA = ★⊑★} (ƛ⊑ƛᴳ {pA = ★⊑★} (x⊑xᴳ Zⁱ)))
    (cons T (★ ⇒ ★ ⇒ ★) ok) (cons T′ (★ ⇒ ★ ⇒ ★) ok′)

𝔹ᵗ : ∀ {Δ} → Ty Δ
𝔹ᵗ = ‵ `𝔹

∀XWW ∀★YY ∀Z★★ : Ty 0
∀XWW = `∀ (`∀ (v1 ⇒ v0 ⇒ v0))
∀★YY = `∀ (★ ⇒ v0 ⇒ v0)
∀Z★★ = `∀ (v0 ⇒ ★ ⇒ ★)

-- row 1: arguments `∀⊑` (X left-only), parameters `∀⊑∀`
f3 : GTerm 0
f3 = ƛ ∀Z★★ ⇒ (((` 0 `[ ℕᵗ ]) ·[ 1 ] $ (κℕ 3)) ·[ 1 ] $ (κ𝔹 true))

p3L p3R : GTerm 0
p3L = f3 ·[ 2 ] h ∀XWW
p3R = f3 ·[ 2 ] h ∀★YY

p3L-⊢ : 0 ∣ [] ⊢ p3L ⦂ ★
p3L-⊢ = fromJust (type-check-expect 0 [] p3L ★) is-just

p3R-⊢ : 0 ∣ [] ⊢ p3R ⦂ ★
p3R-⊢ = fromJust (type-check-expect 0 [] p3R ★) is-just

-- left: ∀ᶜ (inst (id X ↦ (？W ↦ W!)))
p3L-cast : argCast (compileᴱ p3L-⊢)
  ≡ just (s∀ (sinst (s↦ (sidX 1) (s↦ (s？ (sidX 0)) (s! (sidX 0))))))
p3L-cast = refl

-- right: inst (gen ((Z!) ↦ (？Y ↦ Y!)))
p3R-cast : argCast (compileᴱ p3R-⊢)
  ≡ just (sinst (sgen (s↦ (s! (sidX 0)) (s↦ (s？ (sidX 1)) (s! (sidX 1))))))
p3R-cast = refl

p3L-runs : outcome (eval gas (compileᴱ p3L-⊢)) ≡ ret
p3L-runs = refl

p3R-runs : outcome (eval gas (compileᴱ p3R-⊢)) ≡ ret
p3R-runs = refl

p3-prec : idᵐ ∣ [] ⊢ᴳ p3L ⊑ p3R ⦂ ★ ⊑ ★ ∶ ★⊑★
p3-prec =
  ·⊑·ᴳ {pA = ∀⊑∀ (⇒⊑⇒ X⊑X (⇒⊑⇒ ★⊑★ ★⊑★))}
    (ƛ⊑ƛᴳ
      (·⊑·ᴳ {pA = ★⊑★}
        (·⊑·ᴳ {pA = ι⊑ι}
          ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι (⇒⊑⇒ ι⊑ι (⇒⊑⇒ ★⊑★ ★⊑★)))
          (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just))
        (κ⊑κᴳ (κ𝔹 true)) (cons ★ 𝔹ᵗ is-just) (cons ★ 𝔹ᵗ is-just)))
    (h⊑h (∀⊑ nonvar-all (∈-all (∈-fun-left var-∈))
           (∀⊑∀ (⇒⊑⇒ (X⊑★ refl) (⇒⊑⇒ X⊑X X⊑X))))
      is-just is-just)
    (cons ∀Z★★ ∀XWW is-just) (cons ∀Z★★ ∀★YY is-just)

-- row 2: arguments `∀⊑∀`, parameters `∀⊑∀ (∀⊑ …)`
f4L f4R : GTerm 0
f4L = ƛ ∀XWW ⇒
        ((((` 0 `[ ℕᵗ ]) `[ 𝔹ᵗ ]) ·[ 1 ] $ (κℕ 3)) ·[ 1 ] $ (κ𝔹 true))
f4R = ƛ ∀Z★★ ⇒ (((` 0 `[ ℕᵗ ]) ·[ 1 ] $ (κℕ 3)) ·[ 1 ] $ (κ𝔹 true))

p4L p4R : GTerm 0
p4L = f4L ·[ 2 ] h ∀★YY
p4R = f4R ·[ 2 ] h ∀★YY

p4L-⊢ : 0 ∣ [] ⊢ p4L ⦂ 𝔹ᵗ
p4L-⊢ = fromJust (type-check-expect 0 [] p4L 𝔹ᵗ) is-just

p4R-⊢ : 0 ∣ [] ⊢ p4R ⦂ ★
p4R-⊢ = fromJust (type-check-expect 0 [] p4R ★) is-just

-- left: gen (∀ᶜ ((X!) ↦ (id W ↦ id W)))
p4L-cast : argCast (compileᴱ p4L-⊢)
  ≡ just (sgen (s∀ (s↦ (s! (sidX 1)) (s↦ (sidX 0) (sidX 0)))))
p4L-cast = refl

p4L-runs : outcome (eval gas (compileᴱ p4L-⊢)) ≡ ret
p4L-runs = refl

p4R-runs : outcome (eval gas (compileᴱ p4R-⊢)) ≡ ret
p4R-runs = refl

p4-prec : idᵐ ∣ [] ⊢ᴳ p4L ⊑ p4R ⦂ 𝔹ᵗ ⊑ ★ ∶ ι⊑★
p4-prec =
  ·⊑·ᴳ {pA = ∀⊑∀ (∀⊑ nonvar-fun (∈-fun-right (∉-var fin-zero≢suc)
                    (∈-fun-left var-∈))
                  (⇒⊑⇒ X⊑X (⇒⊑⇒ (X⊑★ refl) (X⊑★ refl))))}
    (ƛ⊑ƛᴳ
      (·⊑·ᴳ {pA = ι⊑★}
        (·⊑·ᴳ {pA = ι⊑ι}
          ([]⊑ᴳ
            ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι
              (∀⊑ nonvar-fun (∈-fun-right ∉-base (∈-fun-left var-∈))
                (⇒⊑⇒ ι⊑ι (⇒⊑⇒ (X⊑★ refl) (X⊑★ refl)))))
            ι⊑★ (⇒⊑⇒ ι⊑ι (⇒⊑⇒ ι⊑★ ι⊑★)))
          (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just))
        (κ⊑κᴳ (κ𝔹 true)) (cons 𝔹ᵗ 𝔹ᵗ is-just) (cons ★ 𝔹ᵗ is-just)))
    (h⊑h (∀⊑∀ (⇒⊑⇒ ★⊑★ (⇒⊑⇒ X⊑X X⊑X))) is-just is-just)
    (cons ∀XWW ∀★YY is-just) (cons ∀Z★★ ∀★YY is-just)
