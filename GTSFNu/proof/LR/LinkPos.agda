module proof.LR.LinkPos where

-- File Charter:
--   * Positions (`proof.LR.Positions`) for derivations with a linked
--     binder (`∀⊑ᴸ`, option Q, notes/step2-q-check.md): the shapes of
--     the cast lemma's link rows that are empty or that agree.
--   * `sameAt`: a cast relates the variable at a position only to
--     itself.  `linkSame`, `linkSameR`: a left `∀ᶜ` with both bodies
--     linked links them to the same right variable (the bound variable
--     has mode `X∼X`, so it keeps its positions).  Example: `∀X.X→★` to
--     `∀X.X→★` against `Y→★`: X sits at the domain, so both links name
--     Y.
--   * `crossLP`, `genLinkPair`: a left `∀ᶜ` from a source `∀⊑ᴸ` to a
--     target `∀⊑∀`, against a right `∀ᶜ` or `gen`, is empty.  Example:
--     left `∀ᶜ (∀ᶜ (id X ↦ id W))`, right `∀ᶜ (id Y ↦ id Z)`, source
--     `∀X.∀W.X→W ⊑ ∀Z.Y→Z` (X linked to Y): a target `∀⊑∀` would pair
--     X with Z at X's domain position, where the right keeps Y.
--   * `allKeepV`: `allKeep` with no variable at all (not just no `★`) at
--     the binder's position in the target; `pairLink`: a left `∀ᶜ` from
--     a source `∀⊑∀` to a target `∀⊑ᴸ`, against an eager non-`inst`
--     right cast from `∀`, has the right source `∀X.X`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using () renaming (suc to sucℕ)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym)

open import Types
open import Consistency
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager; NotInst; e-gen)
open import proof.LR.Positions using (_at_∈_; at-all; at-dom; at-cod;
  ∈→at; at-unique;
  at-ren; at★; zero∉⇑; keep→; keep←; fresh→; pair→; pair←; unrenZero)
open import proof.LR.GroundAgree using (sole-here)
open import TypeRenaming using (∈→≢★)

private
  variable
    Δ Δ′ : TyCtx

  suc≢zero : ∀ {Δ} {X : TyVar Δ} → _≡_ {A = TyVar (sucℕ Δ)} (suc X) zero
    → ⊥
  suc≢zero ()

-- a cast relates the variables at a position only to themselves (`∀`
-- nodes are transparent, so `inst` and `gen` keep positions)
sameAt : ∀ {μ : Env∼ Δ} {S T} → μ ⊢ S ∼ T → ∀ {X Y π}
  → X at π ∈ S → Y at π ∈ T → X ≡ Y
sameAt (id a) i j = at-unique i j
sameAt (c ↦ d) (at-dom i) (at-dom j) = sym (sameAt c j i)
sameAt (c ↦ d) (at-cod i) (at-cod j) = sameAt d i j
sameAt (∀ᶜ c) (at-all i) (at-all j) with sameAt c i j
sameAt (∀ᶜ c) (at-all i) (at-all j) | refl = refl
sameAt (c !) i ()
sameAt (？ c) () j
sameAt ((inst c) n) (at-all i) j with sameAt c i (at-ren suc j)
sameAt ((inst c) n) (at-all i) j | refl = refl
sameAt ((gen c) n) i (at-all j) with sameAt c (at-ren suc i) j
sameAt ((gen c) n) i (at-all j) | refl = refl
sameAt bot-elim i (at-all ())
sameAt bot-intro (at-all ()) j

-- a left `∀ᶜ`, both bodies linked, against a right cast: the same right
-- variable.  Example: left `∀ᶜ (id X ↦ id ★)`, right `id Y ↦ id ★`:
-- X sits at the domain on both sides, and the right keeps Y there.
linkSameR : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C′ T′ : Ty Δ′} {Φs Φt : Corr Δ Δ′} {Y Y′}
  → extᵐ ν ⊢ A ∼ B → ν′ ⊢ C′ ∼ T′ → zero ∈ᵗ A
  → link Y Φs ⊢ A ⊑ C′ → link Y′ Φt ⊢ B ⊑ T′ → Y ≡ Y′
linkSameR c c′ z p₁ r₁ with ∈→at z
linkSameR c c′ z p₁ r₁ | π , x =
  sameAt c′ (pair→ p₁ ↔-link-here x)
    (pair→ r₁ ↔-link-here (keep→ c refl x))

-- a left `∀ᶜ` alone, both bodies linked: the same right variable
linkSame : ∀ {ν : Env∼ Δ} {A B : Ty (sucℕ Δ)} {C′ : Ty Δ′}
    {Φs Φt : Corr Δ Δ′} {Y Y′}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A
  → link Y Φs ⊢ A ⊑ C′ → link Y′ Φt ⊢ B ⊑ C′ → Y ≡ Y′
linkSame c z p₁ r₁ with ∈→at z
linkSame c z p₁ r₁ | π , x =
  at-unique (pair→ p₁ ↔-link-here x)
    (pair→ r₁ ↔-link-here (keep→ c refl x))

-- left and right `∀ᶜ`, source `∀⊑ᴸ`, target `∀⊑∀`
crossLP : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C D : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → extᵐ ν′ ⊢ C ∼ D
  → zero ∈ᵗ A → link Y Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ D → ⊥
crossLP c c′ zA p₁ r₁ with ∈→at zA
crossLP c c′ zA p₁ r₁ | π , x with pair→ p₁ ↔-link-here x
crossLP c c′ zA p₁ r₁ | π , x | at-all i =
  suc≢zero
    (at-unique i (keep← c′ refl (pair→ r₁ ↔-here (keep→ c refl x))))

-- left `∀ᶜ`, right `gen`, source `∀⊑ᴸ`, target `∀⊑∀`: the right's new
-- variable sits where the source has Y, which its source has there
genLinkPair : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C′ : Ty Δ′} {D : Ty (sucℕ Δ′)} {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D → zero ∈ᵗ D
  → link Y Φs ⊢ A ⊑ C′ → pair Φt ⊢ B ⊑ D → ⊥
genLinkPair {C′ = C′} c c′ zD p₁ r₁ with ∈→at zD
genLinkPair {C′ = C′} c c′ zD p₁ r₁ | π , y =
  at★ (at-ren suc z) (fresh→ c′ (zero∉⇑ C′) y)
  where
  z = pair→ p₁ ↔-link-here (keep← c refl (pair← r₁ sole-here y))

-- the binder of an eager non-`inst` cast's `∀` source: no variable at
-- its position in the target, unless the source is `∀X.X`
allKeepV : ∀ {μ : Env∼ Δ} {S : Ty (sucℕ Δ)} {T}
    (c : μ ⊢ `∀ S ∼ T) → Eager c → NotInst c → T ≢ ★
  → ∀ {π} → zero at π ∈ S
  → S ≡ ＇ zero ⊎ (∀ {X} → X at π ∈ T → ⊥)
allKeepV (id ()) e ni T≢★ i
allKeepV (∀ᶜ c) e ni T≢★ i =
  inj₂ (λ { (at-all j) → suc≢zero (at-unique j (keep→ c refl i)) })
allKeepV (c !) e ni T≢★ i = ⊥-elim (T≢★ refl)
allKeepV ((inst c) n) e () T≢★ i
allKeepV {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    with allKeepV c e ni′ (∈→≢★ z) (at-ren (extᵗ suc) i)
allKeepV {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    | inj₁ eq = inj₁ (unrenZero S eq)
allKeepV {S = S} ((gen_ ⦃ z∈B = z ⦄ c) n) (e-gen e ni′) ni T≢★ i
    | inj₂ f = inj₂ (λ { (at-all j) → f j })
allKeepV bot-elim e ni T≢★ i = inj₁ refl
allKeepV bot-intro e ni T≢★ ()

-- left `∀ᶜ`, right an eager non-`inst` cast from `∀`, source `∀⊑∀`,
-- target `∀⊑ᴸ`: the right keeps its binder where the target has Y,
-- unless its source is `∀X.X`
pairLink : ∀ {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (sucℕ Δ)}
    {C₀ : Ty (sucℕ Δ′)} {T : Ty Δ′} {Φs Φt : Corr Δ Δ′} {Y}
  → extᵐ ν ⊢ A ∼ B → (g : ν′ ⊢ `∀ C₀ ∼ T) → Eager g → NotInst g
  → T ≢ ★ → pair Φs ⊢ A ⊑ C₀ → zero ∈ᵗ B → link Y Φt ⊢ B ⊑ T
  → C₀ ≡ ＇ zero
pairLink c g e ni T≢★ p₁ zB r₁ with ∈→at zB
pairLink c g e ni T≢★ p₁ zB r₁ | π , x
    with allKeepV g e ni T≢★ (pair→ p₁ ↔-here (keep← c refl x))
pairLink c g e ni T≢★ p₁ zB r₁ | π , x | inj₁ eq = eq
pairLink c g e ni T≢★ p₁ zB r₁ | π , x | inj₂ f =
  ⊥-elim (f (pair→ r₁ ↔-link-here x))
