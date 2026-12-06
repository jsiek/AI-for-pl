{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.RevealSyntax (res : Resizing) where

-- File Charter:
--   * Type-level facts for the reveal and conceal lemmas of the
--     parametricity relation (notes/parametricity.md, Section 6).
--   * A generated conversion `〖 α , T ↑ S 〗` (`makeConceal α T S`) at a
--     type S in which α does not occur is seal-free and has equal
--     endpoints (`replaceTy-∉`, `sf↑`, `sf↓`).
--   * Freshness survives injective renaming (`rename-∉`) and holds for
--     a variable outside a renaming's image (`∉-image`).
--   * The left and right types of a weakened interpretation are the
--     weakened types (`σL-wk`, `σR-wk`), and the substitution of an
--     interpretation under a binder (`exts-wk`).
--   * `SetupL`: the shape of a left reveal at variable position i, the
--     interpretations before (ρI) and after (ρO), and its transport
--     along weakening (`SetupL-wk`); the reveal's target type is the
--     type read by ρO (`replace-subst`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (id↪ᵗ; toRenameᵗ)
open import Conversion
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.LR.ConvSyntax using (Injective; ext-injective;
  replaceTy-self; replaceTy-other; replaceTy-subst)
open import proof.TypeInTermSubst using (toRename-id-eq; renameᵗ-wk-eq)

private
  variable
    Δ Δ′ m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Absent variables
------------------------------------------------------------------------

replaceTy-∉ : ∀ {X : TyVar Δ} (R : Ty Δ) {S : Ty Δ}
  → X ∉ᵗ S → replaceTy X R S ≡ S
replaceTy-∉ R (∉-var ne) = replaceTy-other R (λ eq → ≢ᶠ→≢ ne (sym eq))
replaceTy-∉ R ∉-base = refl
replaceTy-∉ R ∉-star = refl
replaceTy-∉ R (∉-fun a b) = cong₂ _⇒_ (replaceTy-∉ R a) (replaceTy-∉ R b)
replaceTy-∉ R (∉-all a) = cong `∀ (replaceTy-∉ (⇑ᵗ R) a)

mutual
  sf↑ : (X : TyVar Δ) (R : Ty Δ) {S : Ty Δ}
    → X ∉ᵗ S → SealFree↑ 〖 X , R ↑ S 〗
  sf↑ X R {＇ Y} (∉-var ne) with X ≟ Y
  sf↑ X R {＇ .X} (∉-var ne) | yes refl = ⊥-elim (≢ᶠ→≢ ne refl)
  sf↑ X R {＇ Y} (∉-var ne) | no ne′ = sf-id↑
  sf↑ X R {‵ ι} ∉-base = sf-id↑
  sf↑ X R {★} ∉-star = sf-id↑
  sf↑ X R {A ⇒ B} (∉-fun a b) = sf-↦↑ (sf↓ X R a) (sf↑ X R b)
  sf↑ X R {`∀ A} (∉-all a) = sf-∀↑ (sf↑ (suc X) (⇑ᵗ R) a)

  sf↓ : (X : TyVar Δ) (R : Ty Δ) {S : Ty Δ}
    → X ∉ᵗ S → SealFree↓ (makeConceal X R S)
  sf↓ X R {＇ Y} (∉-var ne) with X ≟ Y
  sf↓ X R {＇ .X} (∉-var ne) | yes refl = ⊥-elim (≢ᶠ→≢ ne refl)
  sf↓ X R {＇ Y} (∉-var ne) | no ne′ = sf-id↓
  sf↓ X R {‵ ι} ∉-base = sf-id↓
  sf↓ X R {★} ∉-star = sf-id↓
  sf↓ X R {A ⇒ B} (∉-fun a b) = sf-↦↓ (sf↑ X R a) (sf↓ X R b)
  sf↓ X R {`∀ A} (∉-all a) = sf-∀↓ (sf↓ (suc X) (⇑ᵗ R) a)

rename-∉ : (ρ : Δ ⇒ʳ Δ′) → Injective ρ → ∀ {X S}
  → X ∉ᵗ S → ρ X ∉ᵗ renameᵗ ρ S
rename-∉ ρ inj (∉-var ne) = ∉-var (≢→≢ᶠ (λ eq → ≢ᶠ→≢ ne (inj eq)))
rename-∉ ρ inj ∉-base = ∉-base
rename-∉ ρ inj ∉-star = ∉-star
rename-∉ ρ inj (∉-fun a b) = ∉-fun (rename-∉ ρ inj a) (rename-∉ ρ inj b)
rename-∉ ρ inj (∉-all a) = ∉-all (rename-∉ (extᵗ ρ) (ext-injective inj) a)

∉-image : (ρ : Δ ⇒ʳ Δ′) {Y : TyVar Δ′} → (∀ X → ρ X ≢ Y)
  → ∀ S → Y ∉ᵗ renameᵗ ρ S
∉-image ρ nb (＇ X) = ∉-var (≢→≢ᶠ (λ eq → nb X (sym eq)))
∉-image ρ nb (‵ ι) = ∉-base
∉-image ρ nb ★ = ∉-star
∉-image ρ nb (A ⇒ B) = ∉-fun (∉-image ρ nb A) (∉-image ρ nb B)
∉-image ρ {Y} nb (`∀ A) = ∉-all (∉-image (extᵗ ρ) nb′ A)
  where
  nb′ : ∀ X → extᵗ ρ X ≢ suc Y
  nb′ zero ()
  nb′ (suc X) eq = nb X (suc-injective eq)

-- the newest name is fresh for a weakened type
∉-step : (p : m ≼ m′) (S : Ty m) → zero ∉ᵗ wkTy (≼-step p) S
∉-step p S = ∉-image (λ X → suc (wkFin p X)) (λ X ()) S

wkFin-inj : (p : m ≼ m′) → Injective (wkFin p)
wkFin-inj ≼-refl {X} {Y} eq =
  trans (sym (toRename-id-eq X)) (trans eq (toRename-id-eq Y))
wkFin-inj (≼-step p) eq = wkFin-inj p (suc-injective eq)

wkTy-step : (p : m ≼ m′) (A : Ty m) → wkTy (≼-step p) A ≡ ⇑ᵗ (wkTy p A)
wkTy-step p A = sym (renameᵗ-comp (wkFin p) suc A)

wkTy-s : (A : Ty m) → wkTy (≼-step ≼-refl) A ≡ ⇑ᵗ A
wkTy-s A = renameᵗ-wk-eq A

------------------------------------------------------------------------
-- Weakened interpretations
------------------------------------------------------------------------

σL-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (X : Fin Δ)
  → σL (wkᴵ p q ρ) X ≡ wkTy p (σL ρ X)
σL-wk p q ρ X =
  trans (cong entryL (lookup-map X (wkEntry p q) ρ)) (eL (lookup ρ X))
  where
  eL : (E : Entry _ _) → entryL (wkEntry p q E) ≡ wkTy p (entryL E)
  eL (sem T T′ R κ) = refl

σR-wk : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (X : Fin Δ)
  → σR (wkᴵ p q ρ) X ≡ wkTy q (σR ρ X)
σR-wk p q ρ X =
  trans (cong entryR (lookup-map X (wkEntry p q) ρ)) (eR (lookup ρ X))
  where
  eR : (E : Entry _ _) → entryR (wkEntry p q E) ≡ wkTy q (entryR E)
  eR (sem T T′ R κ) = refl

subst-wkL : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (B : Ty Δ)
  → substᵗ (σL (wkᴵ p q ρ)) B ≡ wkTy p (substᵗ (σL ρ) B)
subst-wkL p q ρ B =
  trans (substᵗ-cong B (σL-wk p q ρ)) (sym (renameᵗ-subst (wkFin p) (σL ρ) B))

subst-wkR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (B : Ty Δ)
  → substᵗ (σR (wkᴵ p q ρ)) B ≡ wkTy q (substᵗ (σR ρ) B)
subst-wkR p q ρ B =
  trans (substᵗ-cong B (σR-wk p q ρ)) (sym (renameᵗ-subst (wkFin q) (σR ρ) B))

-- under a binder whose variable is the newest name
exts-wkL : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (E : Entry (suc m′) n′)
  → entryL E ≡ ＇ zero → (B : Ty (suc Δ))
  → substᵗ (σL (E ∷ wkᴵ (≼-step p) q ρ)) B
    ≡ renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ (σL ρ)) B)
exts-wkL p q ρ E eE B =
  trans (substᵗ-cong B pt) (sym (renameᵗ-subst (extᵗ (wkFin p)) _ B))
  where
  pt : ∀ X → σL (E ∷ wkᴵ (≼-step p) q ρ) X
    ≡ renameᵗ (extᵗ (wkFin p)) (extsᵗ (σL ρ) X)
  pt zero = eE
  pt (suc X) =
    trans (σL-wk (≼-step p) q ρ X)
      (trans (wkTy-step p (σL ρ X)) (sym (renameᵗ-shift (wkFin p) (σL ρ X))))

exts-wkR : (p : m ≼ m′) (q : n ≼ n′) (ρ : Interp Δ m n) (E : Entry m′ (suc n′))
  → entryR E ≡ ＇ zero → (B : Ty (suc Δ))
  → substᵗ (σR (E ∷ wkᴵ p (≼-step q) ρ)) B
    ≡ renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ (σR ρ)) B)
exts-wkR p q ρ E eE B =
  trans (substᵗ-cong B pt) (sym (renameᵗ-subst (extᵗ (wkFin q)) _ B))
  where
  pt : ∀ X → σR (E ∷ wkᴵ p (≼-step q) ρ) X
    ≡ renameᵗ (extᵗ (wkFin q)) (extsᵗ (σR ρ) X)
  pt zero = eE
  pt (suc X) =
    trans (σR-wk p (≼-step q) ρ X)
      (trans (wkTy-step q (σR ρ X)) (sym (renameᵗ-shift (wkFin q) (σR ρ X))))

------------------------------------------------------------------------
-- The shape of a left reveal
------------------------------------------------------------------------

-- ρI reads position i as the name α, ρO reads it as T; elsewhere they
-- agree, and α occurs neither in T nor in another position's type
record SetupL (ρI ρO : Interp Δ m n) (i : Fin Δ) (α : Fin m) (T : Ty m)
    : Set₁ where
  field
    atI : σL ρI i ≡ ＇ α
    atO : σL ρO i ≡ T
    sameR : ∀ X → σR ρI X ≡ σR ρO X
    other : ∀ X → X ≢ i → lookup ρI X ≡ lookup ρO X
    freshT : α ∉ᵗ T
    fresh : ∀ X → X ≢ i → α ∉ᵗ σL ρI X

open SetupL public

lookup-wk : (p : m ≼ m′) (q : n ≼ n′) {ρ ρ′ : Interp Δ m n} (X : Fin Δ)
  → lookup ρ X ≡ lookup ρ′ X → lookup (wkᴵ p q ρ) X ≡ lookup (wkᴵ p q ρ′) X
lookup-wk p q {ρ} {ρ′} X eq =
  trans (lookup-map X (wkEntry p q) ρ)
    (trans (cong (wkEntry p q) eq) (sym (lookup-map X (wkEntry p q) ρ′)))

SetupL-wk : (p : m ≼ m′) (q : n ≼ n′) {ρI ρO : Interp Δ m n} {i : Fin Δ}
  {α : Fin m} {T : Ty m} → SetupL ρI ρO i α T
  → SetupL (wkᴵ p q ρI) (wkᴵ p q ρO) i (wkFin p α) (wkTy p T)
SetupL-wk p q {ρI} {ρO} {i} {α} {T} s = record
  { atI = trans (σL-wk p q ρI i) (cong (wkTy p) (atI s))
  ; atO = trans (σL-wk p q ρO i) (cong (wkTy p) (atO s))
  ; sameR = λ X → trans (σR-wk p q ρI X)
      (trans (cong (wkTy q) (sameR s X)) (sym (σR-wk p q ρO X)))
  ; other = λ X ne → lookup-wk p q {ρI} {ρO} X (other s X ne)
  ; freshT = rename-∉ (wkFin p) (wkFin-inj p) (freshT s)
  ; fresh = λ X ne → substFresh (sym (σL-wk p q ρI X))
      (rename-∉ (wkFin p) (wkFin-inj p) (fresh s X ne))
  }
  where
  substFresh : ∀ {A B} → A ≡ B → wkFin p α ∉ᵗ A → wkFin p α ∉ᵗ B
  substFresh refl f = f

-- the reveal's target is the type ρO reads
replace-subst : (σI σO : Δ ⇒ˢ m) (i : Fin Δ) {α : Fin m} {T : Ty m}
  → σI i ≡ ＇ α → σO i ≡ T
  → (∀ X → X ≢ i → σI X ≡ σO X) → (∀ X → X ≢ i → α ∉ᵗ σI X)
  → ∀ B → replaceTy α T (substᵗ σI B) ≡ substᵗ σO B
replace-subst σI σO i {α} {T} eI eO oth fr B =
  trans (replaceTy-subst α T σI B) (substᵗ-cong B pt)
  where
  pt : ∀ X → replaceTy α T (σI X) ≡ σO X
  pt X with X ≟ i
  pt X | yes refl =
    trans (cong (replaceTy α T) eI) (trans (replaceTy-self α T) (sym eO))
  pt X | no ne = trans (replaceTy-∉ T (fr X ne)) (oth X ne)

SetupL-subst : {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
  → SetupL ρI ρO i α T
  → ∀ B → replaceTy α T (substᵗ (σL ρI) B) ≡ substᵗ (σL ρO) B
SetupL-subst {ρI = ρI} {ρO} {i} s =
  replace-subst (σL ρI) (σL ρO) i (atI s) (atO s)
    (λ X ne → cong entryL (other s X ne)) (fresh s)

SetupL-substR : {ρI ρO : Interp Δ m n} {i : Fin Δ} {α : Fin m} {T : Ty m}
  → SetupL ρI ρO i α T
  → ∀ B → substᵗ (σR ρI) B ≡ substᵗ (σR ρO) B
SetupL-substR s B = substᵗ-cong B (sameR s)
