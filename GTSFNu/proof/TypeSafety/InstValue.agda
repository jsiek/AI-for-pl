module proof.TypeSafety.InstValue where

-- File Charter:
--   * Proves that applying a well-typed value of type `∀ A` to the newest
--     name (`V •`), with A not a variable and mentioning the bound
--     variable, reaches a value in finitely many counted steps (no
--     blame): `inst-value`.
--   * Proves the same for a `ν̅` cast applied to such a value
--     (`inst-cast-value`): `β-ν̅`, then `ν-step` allocates, then the
--     instantiation runs and the body's cast is applied.
--   * A cast that is applied during the run has a function, universal,
--     `ν` or `ν̅` cast at its top (`Top`), by the shape of its types
--     (`top-shape`) and the occurrence of the bound variable
--     (`occ-ts`); a `ν` body is `GenSafe` by validity, so it is inert.
--   * The induction is on the mass of the value: the number of `∀ᶜ`,
--     `ν` and `ν̅` constructors at the tops of its casts, under `Λ` and
--     cast wrappers.  A run never increases it.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
open import Data.Nat.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-monoʳ-≤; m≤m+n; n≤1+n;
   +-suc)
import Data.Fin as Fin
open import Data.Fin.Properties using (suc-injective)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Types
open import TyStore
open import Primitives using (κℕ; κ𝔹)
open import Consistency
open import Coercion
open import CastTerms
open import Reduction
open import proof.LR.Steps using (_—→^_[_]_; none; more; steps→↠)
open import proof.Consistency using
  (rename-preimage; found; zero-not-shift)
open import proof.ImprecisionConsistency using (flip-self-mode)
open import proof.TypeInTermSubst using
  (renameᵗᵐ-preserves-Value; rename-occurs; rename-star-injective)
open import proof.TypeSafety.Progress using (no-bot-value)
open import proof.TypeSafety.Preservation using
  (preservation; multi-preservation)

------------------------------------------------------------------------
-- Arithmetic
------------------------------------------------------------------------

pred-≤ : ∀ {a n} → suc a ≤ suc n → a ≤ n
pred-≤ (s≤s le) = le

plus-suc-pred : ∀ a b {n} → a + suc b ≤ suc n → a + b ≤ n
plus-suc-pred a b le =
  pred-≤ (≤-trans (≤-reflexive (sym (+-suc a b))) le)

plus-suc-zero : ∀ a b → a + suc b ≤ zero → ⊥
plus-suc-zero a b le
    with ≤-trans (≤-reflexive (sym (+-suc a b))) le
plus-suc-zero a b le | ()

------------------------------------------------------------------------
-- Coercion size and value mass
------------------------------------------------------------------------

-- the number of `∀ᶜ`, `ν` and `ν̅` constructors at the top of a coercion
sizeᶜ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → ℕ
sizeᶜ (id a) = zero
sizeᶜ (c ↦ d) = zero
sizeᶜ (∀ᶜ c) = suc (sizeᶜ c)
sizeᶜ (c !) = zero
sizeᶜ (？ c) = zero
sizeᶜ ((ν̅ᶜ c) B≢★) = suc (sizeᶜ c)
sizeᶜ ((νᶜ c) A≢★) = suc (sizeᶜ c)
sizeᶜ bot-elim = zero
sizeᶜ bot-intro = zero
sizeᶜ (_♯_ X R) = zero
sizeᶜ (_♭_ X R) = zero

size-subst-right : ∀ {Δ} {μ : Env∼ Δ} {A B B′ : Ty Δ}
  → (eq : B ≡ B′) (c : μ ⊢ A ⇝ B)
  → sizeᶜ (subst-right-⇝ eq c) ≡ sizeᶜ c
size-subst-right refl c = refl

size-subst-left : ∀ {Δ} {μ : Env∼ Δ} {A A′ B : Ty Δ}
  → (eq : A ≡ A′) (c : μ ⊢ A ⇝ B)
  → sizeᶜ (subst-left-⇝ eq c) ≡ sizeᶜ c
size-subst-left refl c = refl

size-rename : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X)
  → (c : μ ⊢ A ⇝ B)
  → sizeᶜ (rename⇝ {μ′ = μ′} ρ eq c) ≡ sizeᶜ c
size-rename ρ eq (id ★) = refl
size-rename ρ eq (id (‵ ι)) = refl
size-rename ρ eq (id (＇ X)) = refl
size-rename ρ eq (c ↦ d) = refl
size-rename ρ eq (∀ᶜ c) =
  cong suc (size-rename (extᵗ ρ) (extᵐ-rename ρ eq) c)
size-rename ρ eq (c !) = refl
size-rename ρ eq (？ c) = refl
size-rename ρ eq (ν̅ᶜ_ {B = B} c B≢★) =
  cong suc
    (trans (size-subst-right (renameᵗ-shift ρ B) _)
      (size-rename (extᵗ ρ) (ν̅ᵐ-rename ρ eq) c))
size-rename ρ eq (νᶜ_ {A = A} c A≢★) =
  cong suc
    (trans (size-subst-left (renameᵗ-shift ρ A) _)
      (size-rename (extᵗ ρ) (genᵐ-rename ρ eq) c))
size-rename ρ eq bot-elim = refl
size-rename ρ eq bot-intro = refl
size-rename ρ eq (_♯_ X R) = refl
size-rename ρ eq (_♭_ X R) = refl

size-apply : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (χs : StoreChanges Δ Δ′) (c : μ ⊢ A ⇝ B)
  → sizeᶜ (χs ▶ᶜ c) ≡ sizeᶜ c
size-apply [] c = refl
size-apply (keep ∷ χs) c = size-apply χs c
size-apply (bind A ∷ χs) c =
  trans (size-apply χs _) (size-rename Fin.suc (λ X → refl) c)

mass : ∀ {Δ} → Term Δ → ℕ
mass (` x) = zero
mass (ƛ N) = zero
mass (L · M) = zero
mass (Λ W) = mass W
mass (ν:= A ∙ L ⟨ c ⟩) = zero
mass (V •) = zero
mass ($ κ) = zero
mass (L ⊕[ op ] M) = zero
mass (W ⟨ c ⟩) = mass W + sizeᶜ c
mass blame = zero

mass-rename : ∀ {Δ Δ′} (ρ : Δ ↪ᵗ Δ′) (M : Term Δ)
  → mass (renameᵗᵐ ρ M) ≡ mass M
mass-rename ρ (` x) = refl
mass-rename ρ (ƛ N) = refl
mass-rename ρ (L · M) = refl
mass-rename ρ (Λ W) = mass-rename (keep ρ) W
mass-rename ρ (ν:= A ∙ L ⟨ c ⟩) = refl
mass-rename (keep ρ) (V •) = refl
mass-rename (skip ρ) (V •) = refl
mass-rename ρ ($ κ) = refl
mass-rename ρ (L ⊕[ op ] M) = refl
mass-rename ρ (W ⟨ c ⟩) =
  cong₂ _+_ (mass-rename ρ W) (size-rename _ _ c)
mass-rename ρ blame = refl

------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

nonvar-occ-≢★ : ∀ {Δ} {A : Ty Δ} {Y : TyVar Δ}
  → NonVar A → Y ∈ᵗ A → A ≢ ★
nonvar-occ-≢★ nonvar-base ()
nonvar-occ-≢★ nonvar-star ()
nonvar-occ-≢★ nonvar-fun Y∈A = λ ()
nonvar-occ-≢★ nonvar-all Y∈A = λ ()

fun-occ-right : ∀ {Δ} {Y : TyVar Δ} {A B : Ty Δ}
  → Y ∈ᵗ B → Y ∈ᵗ A ⇒ B
fun-occ-right {Y = Y} {A = A} Y∈B with occurs? Y A
fun-occ-right {Y = Y} {A = A} Y∈B | present Y∈A = ∈-fun-left Y∈A
fun-occ-right {Y = Y} {A = A} Y∈B | absent Y∉A = ∈-fun-right Y∉A Y∈B

unshift-occ : ∀ {Δ} {Y : TyVar Δ} {A : Ty Δ}
  → Fin.suc Y ∈ᵗ ⇑ᵗ A → Y ∈ᵗ A
unshift-occ {A = A} p with rename-preimage {ρ = Fin.suc} {A = A} p
unshift-occ {A = A} p | found X refl X∈A = X∈A

-- the body of a universal value's type is not a variable when it
-- mentions the bound variable
body-nonvar : ∀ {Δ} {Σ : TyStore Δ} {W : Term Δ} {C : Ty (suc Δ)}
  → Value W
  → ⟨ Δ , Σ , [] ⟩ ⊢ W ⦂ `∀ C
  → Fin.zero ∈ᵗ C
  → NonVar C
body-nonvar {C = ＇ Fin.zero} vW W⊢ z∈C = ⊥-elim (no-bot-value vW W⊢)
body-nonvar {C = ＇ Fin.suc X} vW W⊢ ()
body-nonvar {C = ‵ ι} vW W⊢ z∈C = nonvar-base
body-nonvar {C = ★} vW W⊢ z∈C = nonvar-star
body-nonvar {C = A ⇒ B} vW W⊢ z∈C = nonvar-fun
body-nonvar {C = `∀ A} vW W⊢ z∈C = nonvar-all

------------------------------------------------------------------------
-- Occurrences across valid coercions
------------------------------------------------------------------------

-- Y is neither a stored variable nor mentioned by a stored type
Avoids : ∀ {Δ} → TyStore Δ → TyVar Δ → Set
Avoids Σ Y = ∀ {X R} → Σ ∋ X ⦂ R → (X ≡ Y → ⊥) × (Y ∈ᵗ R → ⊥)

avoids-zero : ∀ {Δ} {Σ : TyStore Δ} → Avoids (store-lift Σ) Fin.zero
avoids-zero (S-lift∋ X∈ refl) = (λ ()) , zero-not-shift

avoids-lift : ∀ {Δ} {Σ : TyStore Δ} {Y : TyVar Δ}
  → Avoids Σ Y → Avoids (store-lift Σ) (Fin.suc Y)
avoids-lift av (S-lift∋ X∈ refl) =
  (λ eq → proj₁ (av X∈) (suc-injective eq)) ,
  (λ p → proj₂ (av X∈) (unshift-occ p))

-- the binding of a `ν̅` body's variable
avoids-bind★ : ∀ {Δ} {Σ : TyStore Δ} {Y : TyVar Δ}
  → Avoids Σ Y → Avoids (store-bind Σ ★) (Fin.suc Y)
avoids-bind★ av (Z∋ refl) = (λ ()) , (λ ())
avoids-bind★ av (S-bind∋ X∈ refl) =
  (λ eq → proj₁ (av X∈) (suc-injective eq)) ,
  (λ p → proj₂ (av X∈) (unshift-occ p))

-- a variable of mode `X∼X` is neither tagged nor projected
tag-occ : ∀ {Δ} {μ : Env∼ Δ} {G : Ty Δ} {Y : TyVar Δ}
  → μ ⊢ G ∼★ → μ ‼ Y ≡ X∼X → Y ∈ᵗ G → ⊥
tag-occ ⇒∼★ same (∈-fun-left ())
tag-occ ⇒∼★ same (∈-fun-right Y∉A ())
tag-occ ι∼★ same ()
tag-occ (X∼★ᵍ eq) same var-∈ with trans (sym eq) same
tag-occ (X∼★ᵍ eq) same var-∈ | ()
tag-occ (X∼★ᶜ eq) same var-∈ with trans (sym eq) same
tag-occ (X∼★ᶜ eq) same var-∈ | ()
tag-occ ∀∼★ same (∈-all ())

proj-occ : ∀ {Δ} {μ : Env∼ Δ} {G : Ty Δ} {Y : TyVar Δ}
  → μ ⊢★∼ G → μ ‼ Y ≡ X∼X → Y ∈ᵗ G → ⊥
proj-occ ★∼⇒ same (∈-fun-left ())
proj-occ ★∼⇒ same (∈-fun-right Y∉A ())
proj-occ ★∼ι same ()
proj-occ (★∼Xᵍ eq) same var-∈ with trans (sym eq) same
proj-occ (★∼Xᵍ eq) same var-∈ | ()
proj-occ (★∼Xᶜ eq) same var-∈ with trans (sym eq) same
proj-occ (★∼Xᶜ eq) same var-∈ | ()
proj-occ ★∼∀ same (∈-all ())

mutual
  occ-st : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {Y : TyVar Δ}
      {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
    → μ ‼ Y ≡ X∼X → Avoids Σ Y → Σ ⊢♯ c → Y ∈ᵗ A → Y ∈ᵗ B
  occ-st same av ♯-id p = p
  occ-st {μ = μ} {Y = Y} same av (♯-↦ c⊢ d⊢) (∈-fun-left p) =
    ∈-fun-left (occ-ts (flip-self-mode {ν = μ} {X = Y} same) av c⊢ p)
  occ-st same av (♯-↦ c⊢ d⊢) (∈-fun-right Y∉A p) =
    fun-occ-right (occ-st same av d⊢ p)
  occ-st same av (♯-∀ c⊢) (∈-all p) =
    ∈-all (occ-st same (avoids-lift av) c⊢ p)
  occ-st same av (♯-! ⦃ G∼★ = g ⦄ c⊢) p =
    ⊥-elim (tag-occ g same (occ-st same av c⊢ p))
  occ-st same av (♯-？ c⊢) ()
  occ-st same av (♯-ν̅ c⊢) (∈-all p) =
    unshift-occ (occ-st same (avoids-bind★ av) c⊢ p)
  occ-st same av (♯-ν g c⊢) p =
    ∈-all (occ-st same (avoids-lift av) c⊢ (rename-occurs Fin.suc p))
  occ-st same av ♯-bot-elim (∈-all ())
  occ-st same av ♯-bot-intro (∈-all ())
  occ-st same av (♯-seal X∈) p = ⊥-elim (proj₂ (av X∈) p)
  occ-st same av (♯-unseal X∈) var-∈ = ⊥-elim (proj₁ (av X∈) refl)

  occ-ts : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {Y : TyVar Δ}
      {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
    → μ ‼ Y ≡ X∼X → Avoids Σ Y → Σ ⊢♯ c → Y ∈ᵗ B → Y ∈ᵗ A
  occ-ts same av ♯-id p = p
  occ-ts {μ = μ} {Y = Y} same av (♯-↦ c⊢ d⊢) (∈-fun-left p) =
    ∈-fun-left (occ-st (flip-self-mode {ν = μ} {X = Y} same) av c⊢ p)
  occ-ts same av (♯-↦ c⊢ d⊢) (∈-fun-right Y∉A p) =
    fun-occ-right (occ-ts same av d⊢ p)
  occ-ts same av (♯-∀ c⊢) (∈-all p) =
    ∈-all (occ-ts same (avoids-lift av) c⊢ p)
  occ-ts same av (♯-! c⊢) ()
  occ-ts same av (♯-？ ⦃ ★∼G = g ⦄ c⊢) p =
    ⊥-elim (proj-occ g same (occ-ts same av c⊢ p))
  occ-ts same av (♯-ν̅ c⊢) p =
    ∈-all (occ-ts same (avoids-bind★ av) c⊢ (rename-occurs Fin.suc p))
  occ-ts same av (♯-ν g c⊢) (∈-all p) =
    unshift-occ (occ-ts same (avoids-lift av) c⊢ p)
  occ-ts same av ♯-bot-elim (∈-all ())
  occ-ts same av ♯-bot-intro (∈-all ())
  occ-ts same av (♯-seal X∈) var-∈ = ⊥-elim (proj₁ (av X∈) refl)
  occ-ts same av (♯-unseal X∈) p = ⊥-elim (proj₂ (av X∈) p)

------------------------------------------------------------------------
-- Coercions with a function, universal, `ν` or `ν̅` top
------------------------------------------------------------------------

data Top {Δ : TyCtx} {μ : Env∼ Δ} :
    ∀ {A B : Ty Δ} → μ ⊢ A ⇝ B → Set where
  top-fun : ∀ {A A′ B B′}
      {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Top (c ↦ d)

  top-all : ∀ {A B : Ty (suc Δ)} {c : extᵐ μ ⊢ A ⇝ B}
    → Top (∀ᶜ c)

  top-ν : ∀ {A : Ty Δ} {B : Ty (suc Δ)}
      ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : Fin.zero ∈ᵗ B ⦄
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★}
    → Top ((νᶜ_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c) A≢★)

  top-ν̅ : ∀ {A : Ty (suc Δ)} {B : Ty Δ}
      ⦃ Anv : NonVar A ⦄ ⦃ z∈A : Fin.zero ∈ᵗ A ⦄
      {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
    → Top ((ν̅ᶜ_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c) B≢★)

top-rename : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    {c : μ ⊢ A ⇝ B}
  → (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X)
  → Top c
  → Top (rename⇝ {μ′ = μ′} ρ eq c)
top-rename ρ eq top-fun = top-fun
top-rename ρ eq top-all = top-all
top-rename ρ eq top-ν = top-ν ⦃ _ ⦄ ⦃ _ ⦄
top-rename ρ eq top-ν̅ = top-ν̅ ⦃ _ ⦄ ⦃ _ ⦄

top-apply : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
  → (χs : StoreChanges Δ Δ′)
  → Top c
  → Top (χs ▶ᶜ c)
top-apply [] t = t
top-apply (keep ∷ χs) t = top-apply χs t
top-apply (bind A ∷ χs) t =
  top-apply χs (top-rename Fin.suc (λ X → refl) t)

-- a valid coercion whose source is not a variable and mentions a
-- variable that no stored type mentions, and whose target is not ★
top-shape : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {S T : Ty Δ}
    {Y : TyVar Δ} {c : μ ⊢ S ⇝ T}
  → Σ ⊢♯ c → NonVar S → Y ∈ᵗ S
  → (∀ {X R} → Σ ∋ X ⦂ R → Y ∈ᵗ R → ⊥)
  → T ≢ ★
  → Top c
top-shape (♯-id {a = ＇ X}) () Y∈S av T≢★
top-shape (♯-id {a = ‵ ι}) Snv () av T≢★
top-shape (♯-id {a = ★}) Snv () av T≢★
top-shape (♯-↦ c⊢ d⊢) Snv Y∈S av T≢★ = top-fun
top-shape (♯-∀ c⊢) Snv Y∈S av T≢★ = top-all
top-shape (♯-! c⊢) Snv Y∈S av T≢★ = ⊥-elim (T≢★ refl)
top-shape (♯-？ c⊢) Snv () av T≢★
top-shape (♯-ν̅ c⊢) Snv Y∈S av T≢★ = top-ν̅
top-shape (♯-ν g c⊢) Snv Y∈S av T≢★ = top-ν
top-shape ♯-bot-elim Snv (∈-all ()) av T≢★
top-shape ♯-bot-intro Snv (∈-all ()) av T≢★
top-shape (♯-seal X∈) Snv Y∈S av T≢★ = ⊥-elim (av X∈ Y∈S)
top-shape (♯-unseal X∈) () Y∈S av T≢★

-- no stored type of a `ν̅` body's store mentions its variable
avoid-bind★ : ∀ {Δ} {Σ : TyStore Δ} {X : TyVar (suc Δ)} {R}
  → store-bind Σ ★ ∋ X ⦂ R → Fin.zero ∈ᵗ R → ⊥
avoid-bind★ (Z∋ refl) ()
avoid-bind★ (S-bind∋ X∈ refl) p = zero-not-shift p

-- a `GenSafe` coercion is inert
safe-inert : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ⇝ B}
  → GenSafe c → Inert c
safe-inert safe-⇒ = fun
safe-inert safe-∀ = all
safe-inert (safe-ν {A≢★ = A≢★} g) = νᵥ A≢★ g

------------------------------------------------------------------------
-- Counted runs: composition and frames
------------------------------------------------------------------------

infixr 5 _++ᶜ_

_++ᶜ_ : ∀ {Δ Δ′ Δ″}
  → StoreChanges Δ Δ′ → StoreChanges Δ′ Δ″ → StoreChanges Δ Δ″
[] ++ᶜ χs′ = χs′
(χ ∷ χs) ++ᶜ χs′ = χ ∷ (χs ++ᶜ χs′)

run-++ : ∀ {Δ Δ′ Δ″ j k} {L : Term Δ} {M : Term Δ′} {N : Term Δ″}
    {χs : StoreChanges Δ Δ′} {χs′ : StoreChanges Δ′ Δ″}
  → L —→^ j [ χs ] M
  → M —→^ k [ χs′ ] N
  → L —→^ j + k [ χs ++ᶜ χs′ ] N
run-++ none r = r
run-++ (more s r₁) r₂ = more s (run-++ r₁ r₂)

run-⟨⟩ : ∀ {Δ Δ′ k} {M : Term Δ} {N : Term Δ′}
    {χs : StoreChanges Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ}
  → (c : μ ⊢ A ⇝ B)
  → M —→^ k [ χs ] N
  → M ⟨ c ⟩ —→^ k [ χs ] N ⟨ χs ▶ᶜ c ⟩
run-⟨⟩ c none = none
run-⟨⟩ c (more {χ = χ} s r) =
  more (ξ-⟨⟩ s refl) (run-⟨⟩ (χ ▷ᶜ c) r)

------------------------------------------------------------------------
-- Reaching a value
------------------------------------------------------------------------

data Reaches {Δ : TyCtx} (M : Term Δ) (b : ℕ) : Set where
  reaches : ∀ {k Δ′} {χs : StoreChanges Δ Δ′} {U : Term Δ′}
    → M —→^ k [ χs ] U → Value U → mass U ≤ b → Reaches M b

bindR : ∀ {Δ} {M : Term Δ} {b : ℕ} {P : Set}
  → Reaches M b
  → (∀ {k Δ′} {χs : StoreChanges Δ Δ′} {U : Term Δ′}
       → M —→^ k [ χs ] U → Value U → mass U ≤ b → P)
  → P
bindR (reaches r vU bU) κ = κ r vU bU

pre1 : ∀ {Δ Δ′ b} {L : Term Δ} {M : Term Δ′}
    {χ : StoreChange Δ Δ′}
  → L —→[ χ ] M → Reaches M b → Reaches L b
pre1 s (reaches r vU bU) = reaches (more s r) vU bU

-- the mass after a run to U₁ and then a cast c
massBound : ∀ {Δ Δ′} {μ : Env∼ Δ} {A B : Ty Δ} (χs : StoreChanges Δ Δ′)
    (c : μ ⊢ A ⇝ B) (b : ℕ) {U₁ : Term Δ′}
  → mass U₁ ≤ b
  → mass U₁ + sizeᶜ (χs ▶ᶜ c) ≤ b + sizeᶜ c
massBound χs c b b₁ = +-mono-≤ b₁ (≤-reflexive (size-apply χs c))

------------------------------------------------------------------------
-- Instantiation and cast application reach values
------------------------------------------------------------------------

mutual
  inst-reaches : ∀ (n : ℕ) {Δ} {Σ : TyStore Δ} {V : Term Δ}
      {A : Ty (suc Δ)}
    → Value V
    → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ `∀ A
    → NonVar A
    → Fin.zero ∈ᵗ A
    → mass V ≤ n
    → Reaches (V •) (mass V)
  inst-reaches n (Λ_ {V = W} vW) V⊢ Anv z∈A mV =
    reaches (more (pure-step β-Λ•) none) vW ≤-refl
  inst-reaches zero (_《_》 {V = W} vW (all {c = c})) V⊢ Anv z∈A mV =
    ⊥-elim (plus-suc-zero (mass W) (sizeᶜ c) mV)
  inst-reaches (suc n) {Σ = Σ} {A = A}
      (_《_》 {V = W} vW (all {A = A₁} {c = c}))
      V⊢@(⊢⟨⟩ W⊢ _ (♯-∀ c⊢)) Anv z∈A mV =
    pre1 step
      (bindR (inst-reaches n vW W⊢ A₁nv z∈A₁ mW)
        (λ {χs = χs} {U = U₁} r₁ vU₁ b₁ →
          bindR
            (cast-reaches n (top-apply χs topc) vU₁
              (multi-preservation M⊢ (steps→↠ (run-⟨⟩ c r₁)))
              (≤-trans (massBound χs c (mass W) {U₁} b₁) le′))
            (λ r₂ vU₂ b₂ →
              reaches (run-++ (run-⟨⟩ c r₁) r₂) vU₂
                (≤-trans b₂
                  (≤-trans (massBound χs c (mass W) {U₁} b₁)
                    (+-monoʳ-≤ (mass W) (n≤1+n (sizeᶜ c))))))))
    where
    le′ = plus-suc-pred (mass W) (sizeᶜ c) mV
    mW = ≤-trans (m≤m+n (mass W) (sizeᶜ c)) le′
    z∈A₁ : Fin.zero ∈ᵗ A₁
    z∈A₁ = occ-ts refl avoids-zero c⊢ z∈A
    A₁nv = body-nonvar vW W⊢ z∈A₁
    topc : Top c
    topc =
      top-shape c⊢ A₁nv z∈A₁ (λ X∈ → proj₂ (avoids-zero X∈))
        (nonvar-occ-≢★ Anv z∈A)
    step : (W ⟨ ∀ᶜ c ⟩) • —→[ keep ] (W •) ⟨ c ⟩
    step = pure-step (β-∀• vW)
    M⊢ : ⟨ suc _ , store-bind Σ ★ , [] ⟩ ⊢ (W •) ⟨ c ⟩ ⦂ A
    M⊢ = preservation (⊢• {A = ★} V⊢ (vW 《 all 》)) step
  inst-reaches n (_《_》 {V = W} vW (νᵥ {c = c} A≢★ safe)) V⊢ Anv z∈A
      mV =
    reaches (more (pure-step (β-ν• vW A≢★)) none)
      (renameᵗᵐ-preserves-Value wk↪ᵗ vW 《 safe-inert safe 》)
      (≤-trans
        (≤-reflexive (cong (_+ sizeᶜ c) (mass-rename wk↪ᵗ W)))
        (+-monoʳ-≤ (mass W) (n≤1+n (sizeᶜ c))))
  inst-reaches n (ƛ N) () Anv z∈A mV
  inst-reaches n ($ (κℕ k)) () Anv z∈A mV
  inst-reaches n ($ (κ𝔹 b)) () Anv z∈A mV
  inst-reaches n (vW 《 inj 》) () Anv z∈A mV
  inst-reaches n (vW 《 fun 》) () Anv z∈A mV
  inst-reaches n (vW 《 seal 》) () Anv z∈A mV

  cast-reaches : ∀ (n : ℕ) {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ}
      {S T : Ty Δ} {U : Term Δ} {d : μ ⊢ S ⇝ T}
    → Top d
    → Value U
    → ⟨ Δ , Σ , [] ⟩ ⊢ U ⟨ d ⟩ ⦂ T
    → mass U + sizeᶜ d ≤ n
    → Reaches (U ⟨ d ⟩) (mass U + sizeᶜ d)
  cast-reaches n top-fun vU U⊢ le = reaches none (vU 《 fun 》) ≤-refl
  cast-reaches n top-all vU U⊢ le = reaches none (vU 《 all 》) ≤-refl
  cast-reaches n top-ν vU (⊢⟨⟩ U⊢ _ (♯-ν safe c⊢)) le =
    reaches none (vU 《 safe-inert (safe-ν safe) 》) ≤-refl
  cast-reaches zero {U = U} (top-ν̅ {c = c}) vU U⊢ le =
    ⊥-elim (plus-suc-zero (mass U) (sizeᶜ c) le)
  cast-reaches (suc n) {Σ = Σ} {U = U}
      (top-ν̅ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ {c = c} {B≢★ = B≢★}) vU
      (⊢⟨⟩ U⊢ _ (♯-ν̅ c⊢)) le =
    pre1 (pure-step (β-ν̅ vU B≢★))
      (pre1 (ν-step vU)
        (bindR (inst-reaches n vU U⊢ Anv z∈A mU)
          (λ {χs = χs} {U = U₁} r₁ vU₁ b₁ →
            bindR
              (cast-reaches n (top-apply χs topc) vU₁
                (multi-preservation M⊢ (steps→↠ (run-⟨⟩ c r₁)))
                (≤-trans (massBound χs c (mass U) {U₁} b₁) le′))
              (λ r₂ vU₂ b₂ →
                reaches (run-++ (run-⟨⟩ c r₁) r₂) vU₂
                  (≤-trans b₂
                    (≤-trans (massBound χs c (mass U) {U₁} b₁)
                      (+-monoʳ-≤ (mass U) (n≤1+n (sizeᶜ c)))))))))
    where
    le′ = plus-suc-pred (mass U) (sizeᶜ c) le
    mU = ≤-trans (m≤m+n (mass U) (sizeᶜ c)) le′
    ⇑B≢★ : ⇑ᵗ B ≢ ★
    ⇑B≢★ eq = B≢★ (rename-star-injective Fin.suc eq)
    topc : Top c
    topc = top-shape c⊢ Anv z∈A avoid-bind★ ⇑B≢★
    M⊢ : ⟨ suc _ , store-bind Σ ★ , [] ⟩ ⊢ (U •) ⟨ c ⟩ ⦂ ⇑ᵗ B
    M⊢ = ⊢⟨⟩ (⊢• U⊢ vU) c c⊢

------------------------------------------------------------------------
-- Main statements
------------------------------------------------------------------------

forget : ∀ {Δ} {M : Term Δ} {b : ℕ}
  → Reaches M b
  → Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges Δ Δ′ ]
      Σ[ U ∈ Term Δ′ ] ((M —→^ k [ χs ] U) × Value U)
forget (reaches r vU bU) = _ , _ , _ , _ , r , vU

-- `V α` reaches a value, for V of type `∀X.A` with A not a variable
-- and mentioning X
inst-value : ∀ {Δ} {Σ : TyStore Δ} {V : Term Δ} {A : Ty (suc Δ)}
  → Value V
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ `∀ A
  → NonVar A
  → Fin.zero ∈ᵗ A
  → Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (suc Δ) Δ′ ]
      Σ[ U ∈ Term Δ′ ] ((V • —→^ k [ χs ] U) × Value U)
inst-value {V = V} vV V⊢ Anv z∈A =
  forget (inst-reaches (mass V) vV V⊢ Anv z∈A ≤-refl)

-- a valid `ν̅` cast applied to a value reaches a value; at embedded
-- evidence, `⌈ (inst c) B≢★ ⌉` is `(ν̅ᶜ ⌈ c ⌉ˢ (sealed⁺ ∷ none)) B≢★`
inst-cast-value : ∀ {Δ} {Σ : TyStore Δ} {μ : Env∼ Δ} {V : Term Δ}
    {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : Fin.zero ∈ᵗ A ⦄
    {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
  → Value V
  → ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ `∀ A
  → Σ ⊢♯ (ν̅ᶜ c) B≢★
  → Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges Δ Δ′ ]
      Σ[ U ∈ Term Δ′ ] ((V ⟨ (ν̅ᶜ c) B≢★ ⟩ —→^ k [ χs ] U) × Value U)
inst-cast-value {V = V} {c = c} vV V⊢ c⊢ =
  forget
    (cast-reaches (mass V + suc (sizeᶜ c)) top-ν̅ vV (⊢⟨⟩ V⊢ _ c⊢)
      ≤-refl)
