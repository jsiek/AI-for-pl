module proof.LR.CaseBAllPairProbe where

-- File Charter:
--   * Probe: an instance of the row `∀instOnly` of
--     `proof.LR.CastInduction` (left `∀ᶜ`, right `inst`, from `∀⊑` to
--     `∀⊑∀`) whose left body cast is a `∀ᶜ`, not an `inst`:
--       left   ∀ᶜ (∀ᶜ (id X ↦ id W))   : ∀X.∀W.X→W ∼ ∀X.∀W.X→W
--       right  inst (gen ((Z!) ↦ (Y!))) : ∀Y.★→Y   ∼ ∀Z.Z→★
--       source ∀⊑ (∀⊑∀ (⇒⊑⇒ X⊑★ W⊑Y))    X left-only, W paired with Y
--       target ∀⊑∀ (∀⊑ (⇒⊑⇒ X⊑Z W⊑★))    X paired with Z, W left-only
--   * The left keeps W, so W is instantiated only by the target's inner
--     left-only clause, after the right's cast-time run.
--   * `Programs`: compiled programs reach it (p4's parameter and body
--     with p3's left argument; the casts on `∀X.∀W.X→W→W`); both return.
--     p6: a right chain `inst (inst (gen …))`; p7: a left-only binder
--     before the paired one in the source (notes/outer-replay.md).

open import Data.Fin using (zero; suc)
open import Data.Unit using (tt)
import Data.Vec as V
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Types
open import Consistency
open import LR.Precision
open import LR.EagerCast

-- the left's body cast: ∀W.X→W ∼ ∀W.X→W, X and W in mode X∼X
c₁ : extᵐ V.[] ⊢ `∀ (＇ suc zero ⇒ ＇ zero) ∼ `∀ (＇ suc zero ⇒ ＇ zero)
c₁ = ∀ᶜ (id (＇ suc zero) ↦ id (＇ zero))

e₁ : Eager c₁
e₁ = e-∀ (e-↦ e-id e-id)

-- the right's `inst` body: ★→Y ∼ ∀Z.Z→★ (Y mode X∼★, Z mode ★∼X)
c₁′ : instᵐ V.[] ⊢ ★ ⇒ ＇ zero ∼ ⇑ᵗ (`∀ (＇ zero ⇒ ★))
c₁′ = (gen_ ⦃ nonvar-fun ⦄ ⦃ ∈-fun-left var-∈ ⦄
  ((id (＇ zero) !) ↦ (id (＇ suc zero) !))) (λ ())

e₁′ : Eager c₁′
e₁′ = e-gen ⦃ nonvar-fun ⦄ ⦃ ∈-fun-left var-∈ ⦄
  (e-↦ (e-! e-id) (e-! e-id)) tt

ne : `∀ (＇ zero ⇒ ★) ≢ ★ {0}
ne ()

-- source: ∀X.∀W.X→W ⊑ ∀Y.★→Y below `∀⊑` (X left-only)
q : only [] ⊢ `∀ (＇ suc zero ⇒ ＇ zero) ⊑ `∀ (★ ⇒ ＇ zero)
q = ∀⊑∀ (⇒⊑⇒ (X⊑★ (only-pair only-here)) (X⊑Y ↔-here))

-- target: ∀W.X→W ⊑ Z→★ below `∀⊑∀` (X paired with Z), W left-only
r₁ : pair [] ⊢ `∀ (＇ suc zero ⇒ ＇ zero) ⊑ ＇ zero ⇒ ★
r₁ = ∀⊑ nonvar-fun (∈-fun-right (∉-var fin-zero≢suc) var-∈)
  (⇒⊑⇒ (X⊑Y (↔-only ↔-here)) (X⊑★ only-here))

z : zero {0} ∈ᵗ `∀ (＇ suc zero ⇒ ＇ zero)
z = ∈-all (∈-fun-left var-∈)

src : [] ⊢ `∀ (`∀ (＇ suc zero ⇒ ＇ zero)) ⊑ `∀ (★ ⇒ ＇ zero)
src = ∀⊑ nonvar-all z q

tgt : [] ⊢ `∀ (`∀ (＇ suc zero ⇒ ＇ zero)) ⊑ `∀ (＇ zero ⇒ ★)
tgt = ∀⊑∀ r₁

-- the whole casts are eager
zR : zero {0} ∈ᵗ ★ ⇒ ＇ zero
zR = ∈-fun-right ∉-star var-∈

eL : Eager (∀ᶜ c₁)
eL = e-∀ e₁

eR : Eager ((inst_ ⦃ nonvar-fun ⦄ ⦃ zR ⦄ c₁′) ne)
eR = e-inst ⦃ nonvar-fun ⦄ ⦃ zR ⦄ e₁′


------------------------------------------------------------------------
-- A compiled program pair reaching the instance
------------------------------------------------------------------------

module Programs where
  open import Data.Bool using (true)
  open import Data.Maybe using (just)
  import Data.List as L
  import Data.Nat as N
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)
  open import GradualTerms
  open import GradualTypeCheck
  open import Imprecision
  open import GradualTermImprecision
  open import Primitives
  open import LR.Elaborate using (compileᴱ)
  open import Eval using (eval)
  open import proof.LR.ReachProbe

  -- p4's left parameter and body, p3's left argument
  p5L p5R : GTerm 0
  p5L = f4L ·[ 2 ] h ∀XWW
  p5R = f4R ·[ 2 ] h ∀★YY

  p5L-⊢ : 0 ∣ L.[] ⊢ p5L ⦂ 𝔹ᵗ
  p5L-⊢ = fromJust (type-check-expect 0 L.[] p5L 𝔹ᵗ) is-just

  p5R-⊢ : 0 ∣ L.[] ⊢ p5R ⦂ ★
  p5R-⊢ = fromJust (type-check-expect 0 L.[] p5R ★) is-just

  -- left: ∀ᶜ (∀ᶜ (id X ↦ (id W ↦ id W)))
  p5L-cast : argCast (compileᴱ p5L-⊢)
    ≡ just (s∀ (s∀ (s↦ (sidX 1) (s↦ (sidX 0) (sidX 0)))))
  p5L-cast = refl

  -- right: inst (gen ((Z!) ↦ (？Y ↦ Y!)))
  p5R-cast : argCast (compileᴱ p5R-⊢)
    ≡ just (sinst (sgen (s↦ (s! (sidX 0)) (s↦ (s？ (sidX 1)) (s! (sidX 1))))))
  p5R-cast = refl

  p5L-runs : outcome (eval gas (compileᴱ p5L-⊢)) ≡ ret
  p5L-runs = refl

  p5R-runs : outcome (eval gas (compileᴱ p5R-⊢)) ≡ ret
  p5R-runs = refl

  -- arguments at `∀⊑` (X left-only, W paired with Y), parameters at
  -- `∀⊑∀ (∀⊑ …)` (X paired with Z, W left-only)
  p5-prec : idᵐ ∣ L.[] ⊢ᴳ p5L ⊑ p5R ⦂ 𝔹ᵗ ⊑ ★ ∶ ι⊑★
  p5-prec =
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
      (h⊑h (∀⊑ nonvar-all (∈-all (∈-fun-left var-∈))
             (∀⊑∀ (⇒⊑⇒ (X⊑★ refl) (⇒⊑⇒ X⊑X X⊑X))))
        is-just is-just)
      (cons ∀XWW ∀XWW is-just) (cons ∀Z★★ ∀★YY is-just)

  ----------------------------------------------------------------------
  -- (b) a right chain `inst (inst (gen …))`, and (c) a left-only binder
  -- before the paired one in the source
  ----------------------------------------------------------------------

  v2 : ∀ {Δ} → Ty (N.suc (N.suc (N.suc Δ)))
  v2 = ＇ suc (suc zero)

  ∀XW₁W₂ ∀Y₁Y₂ ∀XVW ∀★★Y : Ty 0
  ∀XW₁W₂ = `∀ (`∀ (`∀ (v2 ⇒ v1 ⇒ v0)))   -- ∀X.∀W₁.∀W₂.X→W₁→W₂
  ∀Y₁Y₂ = `∀ (`∀ (★ ⇒ v1 ⇒ v0))          -- ∀Y₁.∀Y₂.★→Y₁→Y₂
  ∀XVW = ∀XW₁W₂                           -- ∀X.∀V.∀W.X→V→W
  ∀★★Y = `∀ (★ ⇒ ★ ⇒ v0)                  -- ∀Y.★→★→Y

  p6L p6R p7L p7R : GTerm 0
  p6L = f3 ·[ 2 ] h ∀XW₁W₂
  p6R = f3 ·[ 2 ] h ∀Y₁Y₂
  p7L = f3 ·[ 2 ] h ∀XVW
  p7R = f3 ·[ 2 ] h ∀★★Y

  p6L-⊢ : 0 ∣ L.[] ⊢ p6L ⦂ ★
  p6L-⊢ = fromJust (type-check-expect 0 L.[] p6L ★) is-just

  p6R-⊢ : 0 ∣ L.[] ⊢ p6R ⦂ ★
  p6R-⊢ = fromJust (type-check-expect 0 L.[] p6R ★) is-just

  p7R-⊢ : 0 ∣ L.[] ⊢ p7R ⦂ ★
  p7R-⊢ = fromJust (type-check-expect 0 L.[] p7R ★) is-just

  -- left: ∀ᶜ (inst (inst (id X ↦ (？W₁ ↦ W₂!))))
  p6L-cast : argCast (compileᴱ p6L-⊢)
    ≡ just (s∀ (sinst (sinst
        (s↦ (sidX 2) (s↦ (s？ (sidX 1)) (s! (sidX 0)))))))
  p6L-cast = refl

  -- right: inst (inst (gen ((Z!) ↦ (？Y₁ ↦ Y₂!))))
  p6R-cast : argCast (compileᴱ p6R-⊢)
    ≡ just (sinst (sinst (sgen
        (s↦ (s! (sidX 0)) (s↦ (s？ (sidX 2)) (s! (sidX 1)))))))
  p6R-cast = refl

  p6L-runs : outcome (eval gas (compileᴱ p6L-⊢)) ≡ blm
  p6L-runs = refl

  p6R-runs : outcome (eval gas (compileᴱ p6R-⊢)) ≡ blm
  p6R-runs = refl

  -- X left-only, W₁ with Y₁, W₂ with Y₂
  p6-prec : idᵐ ∣ L.[] ⊢ᴳ p6L ⊑ p6R ⦂ ★ ⊑ ★ ∶ ★⊑★
  p6-prec =
    ·⊑·ᴳ {pA = ∀⊑∀ (⇒⊑⇒ X⊑X (⇒⊑⇒ ★⊑★ ★⊑★))}
      (ƛ⊑ƛᴳ
        (·⊑·ᴳ {pA = ★⊑★}
          (·⊑·ᴳ {pA = ι⊑ι}
            ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι (⇒⊑⇒ ι⊑ι (⇒⊑⇒ ★⊑★ ★⊑★)))
            (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just))
          (κ⊑κᴳ (κ𝔹 true)) (cons ★ 𝔹ᵗ is-just) (cons ★ 𝔹ᵗ is-just)))
      (h⊑h (∀⊑ nonvar-all (∈-all (∈-all (∈-fun-left var-∈)))
             (∀⊑∀ (∀⊑∀ (⇒⊑⇒ (X⊑★ refl) (⇒⊑⇒ X⊑X X⊑X)))))
        is-just is-just)
      (cons ∀Z★★ ∀XW₁W₂ is-just) (cons ∀Z★★ ∀Y₁Y₂ is-just)

  -- right: inst (gen ((Z!) ↦ (id ★ ↦ Y!))); the left is p6's
  p7R-cast : argCast (compileᴱ p7R-⊢)
    ≡ just (sinst (sgen (s↦ (s! (sidX 0)) (s↦ sid★ (s! (sidX 1))))))
  p7R-cast = refl

  p7R-runs : outcome (eval gas (compileᴱ p7R-⊢)) ≡ blm
  p7R-runs = refl

  -- X and V left-only, W with Y: `∀⊑ (∀⊑ (∀⊑∀ …))`
  p7-prec : idᵐ ∣ L.[] ⊢ᴳ p7L ⊑ p7R ⦂ ★ ⊑ ★ ∶ ★⊑★
  p7-prec =
    ·⊑·ᴳ {pA = ∀⊑∀ (⇒⊑⇒ X⊑X (⇒⊑⇒ ★⊑★ ★⊑★))}
      (ƛ⊑ƛᴳ
        (·⊑·ᴳ {pA = ★⊑★}
          (·⊑·ᴳ {pA = ι⊑ι}
            ([]⊑[]ᴳ (x⊑xᴳ Zⁱ) ι⊑ι (⇒⊑⇒ ι⊑ι (⇒⊑⇒ ★⊑★ ★⊑★)))
            (κ⊑κᴳ (κℕ 3)) (cons ℕᵗ ℕᵗ is-just) (cons ℕᵗ ℕᵗ is-just))
          (κ⊑κᴳ (κ𝔹 true)) (cons ★ 𝔹ᵗ is-just) (cons ★ 𝔹ᵗ is-just)))
      (h⊑h (∀⊑ nonvar-all (∈-all (∈-all (∈-fun-left var-∈)))
             (∀⊑ nonvar-all
               (∈-all (∈-fun-right (∉-var (fin-suc≢suc fin-zero≢suc))
                 (∈-fun-left var-∈)))
               (∀⊑∀ (⇒⊑⇒ (X⊑★ refl) (⇒⊑⇒ (X⊑★ refl) X⊑X)))))
        is-just is-just)
      (cons ∀Z★★ ∀XVW is-just) (cons ∀Z★★ ∀★★Y is-just)
