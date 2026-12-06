module proof.Compose.Upcast where

-- File Charter:
--   * The upcast of a precision derivation (notes/merged-relation.md,
--     Section 21): for `p : Φ ⊢ A ⊑ B`, an eager cast `up h p` from A to
--     B (B embedded into the left context, `embed Φ`) and the matching
--     downcast `down h p`, by recursion on p.  The casts live in a
--     consistency environment that sends each left-only variable to
--     `X∼★` (up, `UpEnv`) or to `★∼X` (down, `DownEnv`).
--   * By example: `(∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ` gives
--     `gen (X! ↦ ？X) ↦ id ℕ`; `ℕ⇒ℕ ⊑ ★` gives `(？ℕ ↦ ℕ!) !`;
--     `∀X. X⇒X ⊑ ★⇒★` gives `inst (？X ↦ X!)`.
--   * Into `★` from a type that is neither `★` nor a variable, the
--     upcast is a cast into a closed ground (`upG`, the ground
--     `groundOf`) and the injection there; the downcast is the
--     projection and a cast out of the ground (`downG`).
--   * Both are eager (`eagerUp`, `eagerDown`), and no downcast is headed
--     by `inst` (`notInstDown`), as `gen`'s body must not be.

open import Data.Fin using (zero; suc)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl;
  sym; trans; cong)

open import Types
open import Consistency
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager; NotInst; e-id; e-↦; e-∀; e-!;
  e-？; e-inst; e-gen; e-bot-elim; e-bot-intro; eager-subst-left;
  eager-subst-right; notInst-subst-left)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Environments
------------------------------------------------------------------------

-- the upcast sends each left-only variable to `★`, the downcast takes
-- it from `★`; records, so that unification can recover the
-- environments from their types
record UpEnv (Φ : Corr Δ Δ′) (μ : Env∼ Δ) : Set where
  constructor upEnv
  field
    toStar : ∀ {X} → Φ ∋ X only → μ ‼ X ≡ X∼★

record DownEnv (Φ : Corr Δ Δ′) (ν : Env∼ Δ) : Set where
  constructor downEnv
  field
    fromStar : ∀ {X} → Φ ∋ X only → ν ‼ X ≡ ★∼X

open UpEnv public
open DownEnv public

flipUp : ∀ {Φ : Corr Δ Δ′} {μ} → UpEnv Φ μ → DownEnv Φ (flipᵐ μ)
fromStar (flipUp {μ = μ} h) {X} o =
  trans (flipᵐ-‼ μ X) (cong flipVar∼ (toStar h o))

flipDown : ∀ {Φ : Corr Δ Δ′} {ν} → DownEnv Φ ν → UpEnv Φ (flipᵐ ν)
toStar (flipDown {ν = ν} h) {X} o =
  trans (flipᵐ-‼ ν X) (cong flipVar∼ (fromStar h o))

pairUp : ∀ {Φ : Corr Δ Δ′} {μ} → UpEnv Φ μ → UpEnv (pair Φ) (extᵐ μ)
toStar (pairUp h) (only-pair o) = toStar h o

onlyUp : ∀ {Φ : Corr Δ Δ′} {μ} → UpEnv Φ μ → UpEnv (only Φ) (instᵐ μ)
toStar (onlyUp h) only-here = refl
toStar (onlyUp h) (only-only o) = toStar h o

deadUp : ∀ {Φ : Corr Δ Δ′} {μ} → UpEnv Φ μ → UpEnv (dead Φ) (extᵐ μ)
toStar (deadUp h) (only-dead o) = toStar h o

pairDown : ∀ {Φ : Corr Δ Δ′} {ν}
  → DownEnv Φ ν → DownEnv (pair Φ) (extᵐ ν)
fromStar (pairDown h) (only-pair o) = fromStar h o

onlyDown : ∀ {Φ : Corr Δ Δ′} {ν}
  → DownEnv Φ ν → DownEnv (only Φ) (genᵐ ν)
fromStar (onlyDown h) only-here = refl
fromStar (onlyDown h) (only-only o) = fromStar h o

deadDown : ∀ {Φ : Corr Δ Δ′} {ν}
  → DownEnv Φ ν → DownEnv (dead Φ) (extᵐ ν)
fromStar (deadDown h) (only-dead o) = fromStar h o

------------------------------------------------------------------------
-- Closed grounds
------------------------------------------------------------------------

data CG : Set where
  cfun call : CG
  cbase : Base → CG

⌈_⌉ : CG → Ty Δ
⌈ cfun ⌉ = ★ ⇒ ★
⌈ call ⌉ = `∀ ★
⌈ cbase ι ⌉ = ‵ ι

cgGround : (g : CG) → Ground {Δ} ⌈ g ⌉
cgGround cfun = ★⇒★
cgGround call = ∀★
cgGround (cbase ι) = ‵ ι

cg∼★ : (g : CG) {μ : Env∼ Δ} → μ ⊢ ⌈ g ⌉ ∼★
cg∼★ cfun = ⇒∼★
cg∼★ call = ∀∼★
cg∼★ (cbase ι) = ι∼★

cg★∼ : (g : CG) {μ : Env∼ Δ} → μ ⊢★∼ ⌈ g ⌉
cg★∼ cfun = ★∼⇒
cg★∼ call = ★∼∀
cg★∼ (cbase ι) = ★∼ι

cgNS : (g : CG) → NonStar {Δ} ⌈ g ⌉
cgNS cfun = nonstar-⇒
cgNS call = nonstar-∀
cgNS (cbase ι) = nonstar-ι

cg≢★ : (g : CG) → _≢_ {A = Ty Δ} ⌈ g ⌉ ★
cg≢★ cfun ()
cg≢★ call ()
cg≢★ (cbase ι) ()

cg⇑ : (g : CG) → ⇑ᵗ {Δ} ⌈ g ⌉ ≡ ⌈ g ⌉
cg⇑ cfun = refl
cg⇑ call = refl
cg⇑ (cbase ι) = refl

-- a bound variable that occurs makes the type not `★`
∈NS : ∀ {X} {A : Ty Δ} → X ∈ᵗ A → NonStar A
∈NS var-∈ = nonstar-X
∈NS (∈-fun-left x) = nonstar-⇒
∈NS (∈-fun-right n x) = nonstar-⇒
∈NS (∈-all x) = nonstar-∀

-- the ground a type into `★` goes through
groundOf : ∀ {Φ : Corr Δ Δ′} {A} → Φ ⊢ A ⊑ ★ → NonStar A → NonVar A → CG
groundOf ★⊑★ () nv
groundOf (⇒⊑★ p q) ns nv = cfun
groundOf (ι⊑★ {ι = ι}) ns nv = cbase ι
groundOf (X⊑★ x) ns ()
groundOf (∀⊑ Anv z p) ns nv = groundOf p (∈NS z) Anv
groundOf ∀★⊑★ ns nv = call
groundOf (∀⊑★ Ans p) ns nv = call
groundOf bot⊑★ ns nv = call

-- the right type embedded into the left context
⌊_⌋ : Corr Δ Δ′ → Ty Δ′ → Ty Δ
⌊ Φ ⌋ B = renameᵗ (embed Φ) B

⌊only⌋ : ∀ (Φ : Corr Δ Δ′) (B : Ty Δ′) → ⌊ only Φ ⌋ B ≡ ⇑ᵗ (⌊ Φ ⌋ B)
⌊only⌋ Φ B = sym (embed-under-only Φ B refl)

------------------------------------------------------------------------
-- The casts
------------------------------------------------------------------------

mutual
  up : ∀ {Φ : Corr Δ Δ′} {μ A B} → UpEnv Φ μ → Φ ⊢ A ⊑ B → μ ⊢ A ∼ ⌊ Φ ⌋ B
  up h ★⊑★ = id ★
  up h (ι⊑ι {ι = ι}) = id (‵ ι)
  up h (X⊑Y {X = X} x) =
    subst-right-∼ (cong ＇_ (sym (embed-pair x))) (id (＇ X))
  up h (⇒⊑⇒ p q) = down (flipUp h) p ↦ up h q
  up {Φ = Φ} h (∀⊑∀ {B = B} p) =
    ∀ᶜ (subst-right-∼ (embed-keep Φ B) (up (pairUp h) p))
  up h r@(⇒⊑★ p q) = upInj h r nonstar-⇒ nonvar-fun
  up h r@ι⊑★ = upInj h r nonstar-ι nonvar-base
  up h (X⊑★ {X = X} x) =
    _! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (toStar h x) ⦄ (id (＇ X)) ⦃ nonstar-X ⦄
  up h r@(∀⊑ {B = ★} Anv z p) = upInj h r nonstar-∀ nonvar-all
  up h (∀⊑ {B = ＇ Y} Anv z p) = upInst h Anv z p (λ ())
  up h (∀⊑ {B = ‵ ι} Anv z p) = upInst h Anv z p (λ ())
  up h (∀⊑ {B = B₁ ⇒ B₂} Anv z p) = upInst h Anv z p (λ ())
  up h (∀⊑ {B = `∀ B₀} Anv z p) = upInst h Anv z p (λ ())
  up h r@∀★⊑★ = upInj h r nonstar-∀ nonvar-all
  up h r@(∀⊑★ Ans p) = upInj h r nonstar-∀ nonvar-all
  up h bot-elim = bot-elim
  up h r@bot⊑★ = upInj h r nonstar-∀ nonvar-all

  -- into `★`: through the ground
  upInj : ∀ {Φ : Corr Δ Δ′} {μ A} → UpEnv Φ μ → (p : Φ ⊢ A ⊑ ★)
    → (ns : NonStar A) (nv : NonVar A) → μ ⊢ A ∼ ★
  upInj h p ns nv =
    _! ⦃ cgGround g ⦄ ⦃ cg∼★ g ⦄ (upG h p ns nv) ⦃ ns ⦄
    where g = groundOf p ns nv

  -- a left-only `∀` into a type that is not `★`
  upInst : ∀ {Φ : Corr Δ Δ′} {μ A B} → UpEnv Φ μ
    → (Anv : NonVar A) (z : zero ∈ᵗ A) → only Φ ⊢ A ⊑ B
    → ⌊ Φ ⌋ B ≢ ★ → μ ⊢ `∀ A ∼ ⌊ Φ ⌋ B
  upInst {Φ = Φ} {B = B} h Anv z p B≢★ =
    (inst_ ⦃ Anv ⦄ ⦃ z ⦄
      (subst-right-∼ (⌊only⌋ Φ B) (up (onlyUp h) p))) B≢★

  -- into the closed ground
  upG : ∀ {Φ : Corr Δ Δ′} {μ A} → UpEnv Φ μ → (p : Φ ⊢ A ⊑ ★)
    → (ns : NonStar A) (nv : NonVar A) → μ ⊢ A ∼ ⌈ groundOf p ns nv ⌉
  upG h ★⊑★ () nv
  upG h (⇒⊑★ p q) ns nv = down (flipUp h) p ↦ up h q
  upG h (ι⊑★ {ι = ι}) ns nv = id (‵ ι)
  upG h (X⊑★ x) ns ()
  upG h (∀⊑ Anv z p) ns nv =
    (inst_ ⦃ Anv ⦄ ⦃ z ⦄
      (subst-right-∼ (sym (cg⇑ g)) (upG (onlyUp h) p (∈NS z) Anv)))
      (cg≢★ g)
    where g = groundOf p (∈NS z) Anv
  upG h ∀★⊑★ ns nv = ∀ᶜ (id ★)
  upG h (∀⊑★ Ans p) ns nv = ∀ᶜ (up (deadUp h) p)
  upG h bot⊑★ ns nv = bot-elim

  down : ∀ {Φ : Corr Δ Δ′} {ν A B} → DownEnv Φ ν → Φ ⊢ A ⊑ B
    → ν ⊢ ⌊ Φ ⌋ B ∼ A
  down h ★⊑★ = id ★
  down h (ι⊑ι {ι = ι}) = id (‵ ι)
  down h (X⊑Y {X = X} x) =
    subst-left-∼ (cong ＇_ (sym (embed-pair x))) (id (＇ X))
  down h (⇒⊑⇒ p q) = up (flipDown h) p ↦ down h q
  down {Φ = Φ} h (∀⊑∀ {B = B} p) =
    ∀ᶜ (subst-left-∼ (embed-keep Φ B) (down (pairDown h) p))
  down h r@(⇒⊑★ p q) = downProj h r nonstar-⇒ nonvar-fun
  down h r@ι⊑★ = downProj h r nonstar-ι nonvar-base
  down h (X⊑★ {X = X} x) =
    ？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ (fromStar h x) ⦄ (id (＇ X)) ⦃ nonstar-X ⦄
  down h r@(∀⊑ {B = ★} Anv z p) = downProj h r nonstar-∀ nonvar-all
  down h (∀⊑ {B = ＇ Y} Anv z p) = downGen h Anv z p (λ ())
  down h (∀⊑ {B = ‵ ι} Anv z p) = downGen h Anv z p (λ ())
  down h (∀⊑ {B = B₁ ⇒ B₂} Anv z p) = downGen h Anv z p (λ ())
  down h (∀⊑ {B = `∀ B₀} Anv z p) = downGen h Anv z p (λ ())
  down h r@∀★⊑★ = downProj h r nonstar-∀ nonvar-all
  down h r@(∀⊑★ Ans p) = downProj h r nonstar-∀ nonvar-all
  down h bot-elim = bot-intro
  down h r@bot⊑★ = downProj h r nonstar-∀ nonvar-all

  -- out of `★`: through the ground
  downProj : ∀ {Φ : Corr Δ Δ′} {ν A} → DownEnv Φ ν → (p : Φ ⊢ A ⊑ ★)
    → (ns : NonStar A) (nv : NonVar A) → ν ⊢ ★ ∼ A
  downProj h p ns nv =
    ？_ ⦃ cgGround g ⦄ ⦃ cg★∼ g ⦄ (downG h p ns nv) ⦃ ns ⦄
    where g = groundOf p ns nv

  -- into a left-only `∀` from a type that is not `★`
  downGen : ∀ {Φ : Corr Δ Δ′} {ν A B} → DownEnv Φ ν
    → (Anv : NonVar A) (z : zero ∈ᵗ A) → only Φ ⊢ A ⊑ B
    → ⌊ Φ ⌋ B ≢ ★ → ν ⊢ ⌊ Φ ⌋ B ∼ `∀ A
  downGen {Φ = Φ} {B = B} h Anv z p B≢★ =
    (gen_ ⦃ Anv ⦄ ⦃ z ⦄
      (subst-left-∼ (⌊only⌋ Φ B) (down (onlyDown h) p))) B≢★

  -- out of the closed ground
  downG : ∀ {Φ : Corr Δ Δ′} {ν A} → DownEnv Φ ν → (p : Φ ⊢ A ⊑ ★)
    → (ns : NonStar A) (nv : NonVar A) → ν ⊢ ⌈ groundOf p ns nv ⌉ ∼ A
  downG h ★⊑★ () nv
  downG h (⇒⊑★ p q) ns nv = up (flipDown h) p ↦ down h q
  downG h (ι⊑★ {ι = ι}) ns nv = id (‵ ι)
  downG h (X⊑★ x) ns ()
  downG h (∀⊑ Anv z p) ns nv =
    (gen_ ⦃ Anv ⦄ ⦃ z ⦄
      (subst-left-∼ (sym (cg⇑ g)) (downG (onlyDown h) p (∈NS z) Anv)))
      (cg≢★ g)
    where g = groundOf p (∈NS z) Anv
  downG h ∀★⊑★ ns nv = ∀ᶜ (id ★)
  downG h (∀⊑★ Ans p) ns nv = ∀ᶜ (down (deadDown h) p)
  downG h bot⊑★ ns nv = bot-intro

------------------------------------------------------------------------
-- No downcast is headed by `inst`
------------------------------------------------------------------------

notInstDownG : ∀ {Φ : Corr Δ Δ′} {ν A} (h : DownEnv Φ ν)
  → (p : Φ ⊢ A ⊑ ★) (ns : NonStar A) (nv : NonVar A)
  → NotInst (downG h p ns nv)
notInstDownG h ★⊑★ () nv
notInstDownG h (⇒⊑★ p q) ns nv = tt
notInstDownG h ι⊑★ ns nv = tt
notInstDownG h (X⊑★ x) ns ()
notInstDownG h (∀⊑ Anv z p) ns nv = tt
notInstDownG h ∀★⊑★ ns nv = tt
notInstDownG h (∀⊑★ Ans p) ns nv = tt
notInstDownG h bot⊑★ ns nv = tt

notInstDown : ∀ {Φ : Corr Δ Δ′} {ν A B} (h : DownEnv Φ ν)
  → (p : Φ ⊢ A ⊑ B) → NotInst (down h p)
notInstDown h ★⊑★ = tt
notInstDown h ι⊑ι = tt
notInstDown h (X⊑Y x) =
  notInst-subst-left (cong ＇_ (sym (embed-pair x))) tt
notInstDown h (⇒⊑⇒ p q) = tt
notInstDown h (∀⊑∀ p) = tt
notInstDown h (⇒⊑★ p q) = tt
notInstDown h ι⊑★ = tt
notInstDown h (X⊑★ x) = tt
notInstDown h (∀⊑ {B = ★} Anv z p) = tt
notInstDown h (∀⊑ {B = ＇ Y} Anv z p) = tt
notInstDown h (∀⊑ {B = ‵ ι} Anv z p) = tt
notInstDown h (∀⊑ {B = B₁ ⇒ B₂} Anv z p) = tt
notInstDown h (∀⊑ {B = `∀ B₀} Anv z p) = tt
notInstDown h ∀★⊑★ = tt
notInstDown h (∀⊑★ Ans p) = tt
notInstDown h bot-elim = tt
notInstDown h bot⊑★ = tt

------------------------------------------------------------------------
-- The casts are eager
------------------------------------------------------------------------

mutual
  eagerUp : ∀ {Φ : Corr Δ Δ′} {μ A B} (h : UpEnv Φ μ) (p : Φ ⊢ A ⊑ B)
    → Eager (up h p)
  eagerUp h ★⊑★ = e-id
  eagerUp h ι⊑ι = e-id
  eagerUp h (X⊑Y x) =
    eager-subst-right (cong ＇_ (sym (embed-pair x))) e-id
  eagerUp h (⇒⊑⇒ p q) = e-↦ (eagerDown (flipUp h) p) (eagerUp h q)
  eagerUp {Φ = Φ} h (∀⊑∀ {B = B} p) =
    e-∀ (eager-subst-right (embed-keep Φ B) (eagerUp (pairUp h) p))
  eagerUp h r@(⇒⊑★ p q) = eagerUpInj h r nonstar-⇒ nonvar-fun
  eagerUp h r@ι⊑★ = eagerUpInj h r nonstar-ι nonvar-base
  eagerUp h (X⊑★ {X = X} x) =
    e-! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (toStar h x) ⦄ ⦃ nonstar-X ⦄ e-id
  eagerUp h r@(∀⊑ {B = ★} Anv z p) = eagerUpInj h r nonstar-∀ nonvar-all
  eagerUp h (∀⊑ {B = ＇ Y} Anv z p) = eagerUpInst h Anv z p (λ ())
  eagerUp h (∀⊑ {B = ‵ ι} Anv z p) = eagerUpInst h Anv z p (λ ())
  eagerUp h (∀⊑ {B = B₁ ⇒ B₂} Anv z p) = eagerUpInst h Anv z p (λ ())
  eagerUp h (∀⊑ {B = `∀ B₀} Anv z p) = eagerUpInst h Anv z p (λ ())
  eagerUp h r@∀★⊑★ = eagerUpInj h r nonstar-∀ nonvar-all
  eagerUp h r@(∀⊑★ Ans p) = eagerUpInj h r nonstar-∀ nonvar-all
  eagerUp h bot-elim = e-bot-elim
  eagerUp h r@bot⊑★ = eagerUpInj h r nonstar-∀ nonvar-all

  eagerUpInj : ∀ {Φ : Corr Δ Δ′} {μ A} (h : UpEnv Φ μ)
    → (p : Φ ⊢ A ⊑ ★) (ns : NonStar A) (nv : NonVar A)
    → Eager (upInj h p ns nv)
  eagerUpInj h p ns nv =
    e-! ⦃ cgGround g ⦄ ⦃ cg∼★ g ⦄ ⦃ ns ⦄ (eagerUpG h p ns nv)
    where g = groundOf p ns nv

  eagerUpInst : ∀ {Φ : Corr Δ Δ′} {μ A B} (h : UpEnv Φ μ)
    → (Anv : NonVar A) (z : zero ∈ᵗ A) (p : only Φ ⊢ A ⊑ B)
    → (B≢★ : ⌊ Φ ⌋ B ≢ ★) → Eager (upInst h Anv z p B≢★)
  eagerUpInst {Φ = Φ} {B = B} h Anv z p B≢★ =
    e-inst ⦃ Anv ⦄ ⦃ z ⦄
      (eager-subst-right (⌊only⌋ Φ B) (eagerUp (onlyUp h) p))

  eagerUpG : ∀ {Φ : Corr Δ Δ′} {μ A} (h : UpEnv Φ μ) (p : Φ ⊢ A ⊑ ★)
    → (ns : NonStar A) (nv : NonVar A) → Eager (upG h p ns nv)
  eagerUpG h ★⊑★ () nv
  eagerUpG h (⇒⊑★ p q) ns nv =
    e-↦ (eagerDown (flipUp h) p) (eagerUp h q)
  eagerUpG h ι⊑★ ns nv = e-id
  eagerUpG h (X⊑★ x) ns ()
  eagerUpG h (∀⊑ Anv z p) ns nv =
    e-inst ⦃ Anv ⦄ ⦃ z ⦄
      (eager-subst-right (sym (cg⇑ (groundOf p (∈NS z) Anv)))
      (eagerUpG (onlyUp h) p (∈NS z) Anv))
  eagerUpG h ∀★⊑★ ns nv = e-∀ e-id
  eagerUpG h (∀⊑★ Ans p) ns nv = e-∀ (eagerUp (deadUp h) p)
  eagerUpG h bot⊑★ ns nv = e-bot-elim

  eagerDown : ∀ {Φ : Corr Δ Δ′} {ν A B} (h : DownEnv Φ ν) (p : Φ ⊢ A ⊑ B)
    → Eager (down h p)
  eagerDown h ★⊑★ = e-id
  eagerDown h ι⊑ι = e-id
  eagerDown h (X⊑Y x) =
    eager-subst-left (cong ＇_ (sym (embed-pair x))) e-id
  eagerDown h (⇒⊑⇒ p q) = e-↦ (eagerUp (flipDown h) p) (eagerDown h q)
  eagerDown {Φ = Φ} h (∀⊑∀ {B = B} p) =
    e-∀ (eager-subst-left (embed-keep Φ B) (eagerDown (pairDown h) p))
  eagerDown h r@(⇒⊑★ p q) = eagerDownProj h r nonstar-⇒ nonvar-fun
  eagerDown h r@ι⊑★ = eagerDownProj h r nonstar-ι nonvar-base
  eagerDown h (X⊑★ {X = X} x) =
    e-？ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ (fromStar h x) ⦄ ⦃ nonstar-X ⦄ e-id
  eagerDown h r@(∀⊑ {B = ★} Anv z p) =
    eagerDownProj h r nonstar-∀ nonvar-all
  eagerDown h (∀⊑ {B = ＇ Y} Anv z p) = eagerDownGen h Anv z p (λ ())
  eagerDown h (∀⊑ {B = ‵ ι} Anv z p) = eagerDownGen h Anv z p (λ ())
  eagerDown h (∀⊑ {B = B₁ ⇒ B₂} Anv z p) = eagerDownGen h Anv z p (λ ())
  eagerDown h (∀⊑ {B = `∀ B₀} Anv z p) = eagerDownGen h Anv z p (λ ())
  eagerDown h r@∀★⊑★ = eagerDownProj h r nonstar-∀ nonvar-all
  eagerDown h r@(∀⊑★ Ans p) = eagerDownProj h r nonstar-∀ nonvar-all
  eagerDown h bot-elim = e-bot-intro
  eagerDown h r@bot⊑★ = eagerDownProj h r nonstar-∀ nonvar-all

  eagerDownProj : ∀ {Φ : Corr Δ Δ′} {ν A} (h : DownEnv Φ ν)
    → (p : Φ ⊢ A ⊑ ★) (ns : NonStar A) (nv : NonVar A)
    → Eager (downProj h p ns nv)
  eagerDownProj h p ns nv =
    e-？ ⦃ cgGround g ⦄ ⦃ cg★∼ g ⦄ ⦃ ns ⦄ (eagerDownG h p ns nv)
    where g = groundOf p ns nv

  eagerDownGen : ∀ {Φ : Corr Δ Δ′} {ν A B} (h : DownEnv Φ ν)
    → (Anv : NonVar A) (z : zero ∈ᵗ A) (p : only Φ ⊢ A ⊑ B)
    → (B≢★ : ⌊ Φ ⌋ B ≢ ★) → Eager (downGen h Anv z p B≢★)
  eagerDownGen {Φ = Φ} {B = B} h Anv z p B≢★ =
    e-gen ⦃ Anv ⦄ ⦃ z ⦄
      (eager-subst-left (⌊only⌋ Φ B) (eagerDown (onlyDown h) p))
      (notInst-subst-left (⌊only⌋ Φ B) (notInstDown (onlyDown h) p))

  eagerDownG : ∀ {Φ : Corr Δ Δ′} {ν A} (h : DownEnv Φ ν)
    → (p : Φ ⊢ A ⊑ ★) (ns : NonStar A) (nv : NonVar A)
    → Eager (downG h p ns nv)
  eagerDownG h ★⊑★ () nv
  eagerDownG h (⇒⊑★ p q) ns nv =
    e-↦ (eagerUp (flipDown h) p) (eagerDown h q)
  eagerDownG h ι⊑★ ns nv = e-id
  eagerDownG h (X⊑★ x) ns ()
  eagerDownG h (∀⊑ Anv z p) ns nv =
    e-gen ⦃ Anv ⦄ ⦃ z ⦄ (eager-subst-left (sym (cg⇑ g))
             (eagerDownG (onlyDown h) p (∈NS z) Anv))
      (notInst-subst-left (sym (cg⇑ g))
        (notInstDownG (onlyDown h) p (∈NS z) Anv))
    where g = groundOf p (∈NS z) Anv
  eagerDownG h ∀★⊑★ ns nv = e-∀ e-id
  eagerDownG h (∀⊑★ Ans p) ns nv = e-∀ (eagerDown (deadDown h) p)
  eagerDownG h bot⊑★ ns nv = e-bot-intro
