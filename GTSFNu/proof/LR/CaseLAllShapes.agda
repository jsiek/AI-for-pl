module proof.LR.CaseLAllShapes where

-- File Charter:
--   * The shapes of the derivations at a left `∀ᶜ` with the right cast
--     the identity (`CastCaseL`), read off the types alone
--     (`proof.LR.Positions`, `proof.LR.GroundAgree`).
--   * The impossible shapes: `∀ᶜ` across `∀⊑∀`/`∀⊑` (`crossPOL`,
--     `crossOPL`), a left-only binder against a dead one (`onlyToDead`,
--     `onlyFromDead`), a dead bound variable that occurs (`deadZ`), a
--     body with a variable below a base type (`⊑ι-closed`),
--     `inst` from `∀⊑∀` (`instPairL`), `gen` to `∀⊑∀` (`genPairL`).
--     Example: left `∀ᶜ (id X ↦ id X)` from `∀X.X→X ⊑ ∀Y.Y→Y` (X
--     paired) to `∀X.X→X ⊑ ★→★` (X left-only): X is at the same
--     position of both bodies, paired with Y in one and below `★` in
--     the other.
--   * The right's ground into `★`, from the source body to the target
--     body (`injOf-cast`): the body cast keeps the shape (`shape-cast`),
--     and bodies of the same shape predict the same ground.  Example:
--     bodies `X → ★` and `X → X` both predict `★ → ★`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst)

open import Types
open import Consistency
open import CastTerms using (Term)
open import proof.LR.Desc using (tt)
open import proof.LR.Precision
open import proof.LR.Relation
open import proof.LR.Positions using (_at_∈_; at★; at→∈; ∈→at; keep→;
  keep←; pair→; only⊑; unall; ★⊑; ★-unren; fresh→; fresh←; zero∉⇑;
  at-unique; at-all)
open import proof.LR.PrecisionSubst using (only★; ∀⊑ᴸ★⊥)
open import proof.LR.GroundAgree using (Shape; sb; sv; sf; sa; sn;
  shapeOf; down; shape-in; down≡sf; down≡sa; nv-sv; deadShape; shape-cast;
  injOf-sf; injOf-sa)
open import TypeRenaming using (∈→≢★)

------------------------------------------------------------------------
-- The impossible shapes
------------------------------------------------------------------------

-- source `∀⊑∀`, target `∀⊑`, the right unmoved (`crossPO` at the right's
-- identity)
crossPOL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → pair Φs ⊢ A ⊑ C → zero ∈ᵗ B → only Φt ⊢ B ⊑ `∀ C
  → ⊥
crossPOL c p₁ zB r₁ with ∈→at zB
crossPOL c p₁ zB r₁ | π , x =
  at★ (pair→ p₁ ↔-here (keep← c refl x)) (unall (only⊑ r₁ only-here x))

-- source `∀⊑`, target `∀⊑∀`
crossOPL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → only Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ C
  → ⊥
crossOPL c zA p₁ r₁ with ∈→at zA
crossOPL c zA p₁ r₁ | π , x =
  at★ (pair→ r₁ ↔-here (keep→ c refl x)) (unall (only⊑ p₁ only-here x))

-- source `∀⊑∀`, target `∀⊑ᴸ`: the binder's position holds the right's
-- bound variable in one and the free Y in the other
crossPLL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → pair Φs ⊢ A ⊑ C → zero ∈ᵗ B
  → link Y Φt ⊢ B ⊑ `∀ C → ⊥
crossPLL c p₁ zB r₁ with ∈→at zB
crossPLL c p₁ zB r₁ | π , x with pair→ r₁ ↔-link-here x
crossPLL c p₁ zB r₁ | π , x | at-all j
    with at-unique (pair→ p₁ ↔-here (keep← c refl x)) j
crossPLL c p₁ zB r₁ | π , x | at-all j | ()

-- source `∀⊑ᴸ`, target `∀⊑∀`
crossLPL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → link Y Φs ⊢ A ⊑ `∀ C
  → pair Φt ⊢ B ⊑ C → ⊥
crossLPL c zA p₁ r₁ with ∈→at zA
crossLPL c zA p₁ r₁ | π , x with pair→ p₁ ↔-link-here x
crossLPL c zA p₁ r₁ | π , x | at-all j
    with at-unique (pair→ r₁ ↔-here (keep→ c refl x)) j
crossLPL c zA p₁ r₁ | π , x | at-all j | ()

-- source `∀⊑`, target `∀⊑ᴸ`: a `★` and Y at one position
crossOLL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty Δ′}
    {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → only Φs ⊢ A ⊑ C → zero ∈ᵗ B → link Y Φt ⊢ B ⊑ C
  → ⊥
crossOLL c p₁ zB r₁ with ∈→at zB
crossOLL c p₁ zB r₁ | π , x =
  at★ (pair→ r₁ ↔-link-here x) (only⊑ p₁ only-here (keep← c refl x))

-- source `∀⊑ᴸ`, target `∀⊑`
crossLOL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty Δ′}
    {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → link Y Φs ⊢ A ⊑ C → only Φt ⊢ B ⊑ C
  → ⊥
crossLOL c zA p₁ r₁ with ∈→at zA
crossLOL c zA p₁ r₁ | π , x =
  at★ (pair→ p₁ ↔-link-here x) (only⊑ r₁ only-here (keep→ c refl x))

-- a dead variable does not occur
deadIn : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty (suc Δ)} {π}
  → dead Φ ⊢ A ⊑ ★ → zero at π ∈ A → ⊥
deadIn p i with only★ p (at→∈ i)
deadIn p i | ()

-- `∀⊑` against a dead target body, or from a dead source body
onlyToDead : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ : Corr Δ Δ′} {A B : Ty (suc Δ)}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → dead Φ ⊢ B ⊑ ★ → ⊥
onlyToDead c zA r₁ with ∈→at zA
onlyToDead c zA r₁ | π , x = deadIn r₁ (keep→ c refl x)

onlyFromDead : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ : Corr Δ Δ′} {A B : Ty (suc Δ)}
  → extᵐ ν ⊢ A ∼ B → dead Φ ⊢ A ⊑ ★ → zero ∈ᵗ B → ⊥
onlyFromDead c p₁ zB with ∈→at zB
onlyFromDead c p₁ zB | π , x = deadIn p₁ (keep← c refl x)

-- a dead variable is not the bound variable of a body
deadZ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty (suc Δ)}
  → dead Φ ⊢ A ⊑ ★ → zero ∈ᵗ A → ⊥
deadZ p z with ∈→at z
deadZ p z | π , x = deadIn p x

-- a type with a variable in it is not below a base type
⊑ι-closed : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A ι} → Φ ⊢ A ⊑ ‵ ι
  → ∀ {X} → X ∈ᵗ A → ⊥
⊑ι-closed ι⊑ι ()
⊑ι-closed (∀⊑ Anv z p) (∈-all x) = ⊑ι-closed p x
⊑ι-closed (∀⊑ᴸ y Anv z p) (∈-all x) = ⊑ι-closed p x

-- left `inst` alone, source `∀⊑∀`: the left sends X to `★` (`fresh←`),
-- where the right keeps its partner (`instPair` at the right's
-- identity)
instPairL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    {C : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → pair Φs ⊢ A ⊑ C → Φt ⊢ B ⊑ `∀ C
  → ⊥
instPairL {B = B} zA c p₁ r with ∈→at zA
instPairL {B = B} zA c p₁ r | π , x =
  at★ (pair→ p₁ ↔-here x)
    (unall (★⊑ (★-unren suc B (fresh← c (zero∉⇑ B) x)) r))

-- left `inst` alone, source `∀⊑ᴸ`: the left sends X to `★` where the
-- source puts Y
instLinkL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    {C : Ty Δ′} {Φs Φt : Corr Δ Δ′} {Y}
  → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → link Y Φs ⊢ A ⊑ C → Φt ⊢ B ⊑ C
  → ⊥
instLinkL {B = B} zA c p₁ r with ∈→at zA
instLinkL {B = B} zA c p₁ r | π , x =
  at★ (pair→ p₁ ↔-link-here x)
    (★⊑ (★-unren suc B (fresh← c (zero∉⇑ B) x)) r)

-- left `gen` alone, target `∀⊑ᴸ`
genLinkL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    {C : Ty Δ′} {Φs Φt : Corr Δ Δ′} {Y}
  → zero ∈ᵗ B → genᵐ ν ⊢ ⇑ᵗ A ∼ B → Φs ⊢ A ⊑ C → link Y Φt ⊢ B ⊑ C
  → ⊥
genLinkL {A = A} zB c p r₁ with ∈→at zB
genLinkL {A = A} zB c p r₁ | π , x =
  at★ (pair→ r₁ ↔-link-here x)
    (★⊑ (★-unren suc A (fresh→ c (zero∉⇑ A) x)) p)

-- left `gen` alone, target `∀⊑∀`: the new variable sits below a `★` of
-- the source (`fresh→`), where the right has `★` too
genPairL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    {C : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → zero ∈ᵗ B → genᵐ ν ⊢ ⇑ᵗ A ∼ B → Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ C
  → ⊥
genPairL {A = A} zB c p r₁ with ∈→at zB
genPairL {A = A} zB c p r₁ | π , x =
  at★ (pair→ r₁ ↔-here x)
    (unall (★⊑ (★-unren suc A (fresh→ c (zero∉⇑ A) x)) p))

------------------------------------------------------------------------
-- The right's ground, from the source body to the target body
------------------------------------------------------------------------

-- the shapes that predict no ground
data NoGround {Δ} : Shape Δ → Set where
  ng-b : ∀ {ι} → NoGround (sb ι)
  ng-v : ∀ {X} → NoGround (sv X)
  ng-n : NoGround sn

noGround-down : ∀ {Δ} (s : Shape (suc Δ)) → NoGround (down s)
  → NoGround s
noGround-down (sb ι) ng = ng-b
noGround-down (sv zero) ()
noGround-down (sv (suc X)) ng = ng-v
noGround-down sf ()
noGround-down sa ()
noGround-down sn ng = ng-n

injOf-none : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {B} (r : Φ ⊢ B ⊑ ★)
  → NoGround (shapeOf B) → ∀ {Θ} {V : Term Θ} → injOf r V
injOf-none ★⊑★ ng = tt
injOf-none (⇒⊑★ p q) ()
injOf-none ι⊑★ ng = tt
injOf-none (X⊑★ o) ng = tt
injOf-none {B = `∀ B} (∀⊑ a z r) ng {V = V} =
  injOf-none r (noGround-down (shapeOf B) (subst NoGround (shape-in z) ng))
    {V = V}
injOf-none (∀⊑★ p) ng with subst NoGround (deadShape p) ng
injOf-none (∀⊑★ p) ng | ()
injOf-none (∀⊑ᴸ y a z p) ng = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf-none bot⊑★ ng = tt

-- the converses of `injOf-sf`, `injOf-sa`
injOf→sf : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → shapeOf A ≡ sf
  → ∀ {Θ} {V : Term Θ} → injOf p V → injFun V
injOf→sf ★⊑★ () i
injOf→sf (⇒⊑★ p q) eq i = i
injOf→sf ι⊑★ () i
injOf→sf (X⊑★ o) () i
injOf→sf {A = `∀ A} (∀⊑ a z p) eq {V = V} i =
  injOf→sf p (down≡sf (shapeOf A) (trans (sym (shape-in z)) eq)) {V = V} i
injOf→sf (∀⊑★ p) eq i with trans (sym (deadShape p)) eq
injOf→sf (∀⊑★ p) eq i | ()
injOf→sf (∀⊑ᴸ y a z p) eq i = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf→sf bot⊑★ () i

injOf→sa : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) {X} → X ∈ᵗ A
  → shapeOf A ≡ sa → ∀ {Θ} {V : Term Θ} → injOf p V → injAll V
injOf→sa ★⊑★ () eq i
injOf→sa (⇒⊑★ p q) x () i
injOf→sa ι⊑★ () eq i
injOf→sa (X⊑★ o) x () i
injOf→sa {A = `∀ A} (∀⊑ a z p) x eq {V = V} i =
  injOf→sa p z
    (down≡sa (shapeOf A) (trans (sym (shape-in z)) eq) (nv-sv a)) {V = V} i
injOf→sa (∀⊑★ p) x eq i = i
injOf→sa (∀⊑ᴸ y a z p) x eq i = ⊥-elim (∀⊑ᴸ★⊥ z p)
injOf→sa bot⊑★ (∈-all ()) eq i

-- bodies of the same shape predict the same ground
injOf-at : ∀ {Δ Δ′} {Φ Ψ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ ★)
    (r : Ψ ⊢ B ⊑ ★) {X} → X ∈ᵗ A → ∀ s → shapeOf A ≡ s → shapeOf B ≡ s
  → ∀ {Θ} {V : Term Θ} → injOf p V → injOf r V
injOf-at p r x (sb ι) ea eb i = injOf-none r (subst NoGround (sym eb) ng-b)
injOf-at p r x (sv Y) ea eb i = injOf-none r (subst NoGround (sym eb) ng-v)
injOf-at p r x sf ea eb {V = V} i =
  injOf-sf r eb {V = V} (injOf→sf p ea {V = V} i)
injOf-at p r x sa ea eb {V = V} i =
  injOf-sa r eb {V = V} (injOf→sa p x ea {V = V} i)
injOf-at p r x sn ea eb i = injOf-none r (subst NoGround (sym eb) ng-n)

-- the left's body cast keeps the shape
injOf-cast : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ Ψ : Corr Δ Δ′} {A B}
    (c : ν ⊢ A ∼ B) (p : Φ ⊢ A ⊑ ★) (r : Ψ ⊢ B ⊑ ★) {X Y}
  → X ∈ᵗ A → Y ∈ᵗ B → ∀ {Θ} {V : Term Θ} → injOf p V → injOf r V
injOf-cast {B = B} c p r x y {V = V} =
  injOf-at p r x (shapeOf B) (shape-cast c (∈→≢★ x) (∈→≢★ y)) refl {V = V}
