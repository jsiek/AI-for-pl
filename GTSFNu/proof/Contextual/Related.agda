module proof.Contextual.Related where

-- File Charter:
--   * `H ∣ η ⊢ M ≍ M′`: two cast terms are equal up to three
--     differences.  Their names correspond by η (`Nm`), reflexive proxies
--     (`proof.ReflexiveProxy`) may occur on either side, and closed terms
--     that H relates (the programs in the holes of a context) may take
--     each other's place.
--   * No rule relates `V •`, which occurs only between a `ν-step` and
--     the steps that open V's binder (`proof.Contextual.Values`,
--     `open•`).
--   * Closure: renaming along new names (`≍-ren`), substitution
--     (`≍-subst`), symmetry (`≍-sym`), and reflexivity at terms typed in
--     a store that binds nothing (`≍-refl`).

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Types
open import TyStore hiding (_∋_⦂_)
open import Consistency
open import Coercion
open import TermCtx using (TermCtx; _∋_⦂_; Z; S; ⇑ᶜ)
open import CastTerms
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.TypeInTermSubst using (toRename-wk-eq)
open import proof.LR.CompatSubst using (renᵗ-rename)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.LR.FreeTheorems using (∅⊢_⦂_; isTm-typed; none₀)
open import proof.ReflexiveProxy using (Refl⇝; Refl-ren)

private
  variable
    Δ Δ′ Δ₁ Δ₁′ : TyCtx

------------------------------------------------------------------------
-- Corresponding names
------------------------------------------------------------------------

-- which names of the left store correspond to which of the right store,
-- newest first
data Nm : TyCtx → TyCtx → Set where
  [] : Nm 0 0
  both : Nm Δ Δ′ → Nm (suc Δ) (suc Δ′)
  left : Nm Δ Δ′ → Nm (suc Δ) Δ′
  right : Nm Δ Δ′ → Nm Δ (suc Δ′)

infix 4 _∋_~_

data _∋_~_ : Nm Δ Δ′ → TyVar Δ → TyVar Δ′ → Set where
  here : {η : Nm Δ Δ′} → both η ∋ zero ~ zero
  both↑ : {η : Nm Δ Δ′} → ∀ {X Y} → η ∋ X ~ Y → both η ∋ suc X ~ suc Y
  left↑ : {η : Nm Δ Δ′} → ∀ {X Y} → η ∋ X ~ Y → left η ∋ suc X ~ Y
  right↑ : {η : Nm Δ Δ′} → ∀ {X Y} → η ∋ X ~ Y → right η ∋ X ~ suc Y

~-fun : ∀ {η : Nm Δ Δ′} {X Y Y′} → η ∋ X ~ Y → η ∋ X ~ Y′ → Y ≡ Y′
~-fun here here = refl
~-fun (both↑ x) (both↑ y) = cong suc (~-fun x y)
~-fun (left↑ x) (left↑ y) = ~-fun x y
~-fun (right↑ x) (right↑ y) = cong suc (~-fun x y)

flipⁿ : Nm Δ Δ′ → Nm Δ′ Δ
flipⁿ [] = []
flipⁿ (both η) = both (flipⁿ η)
flipⁿ (left η) = right (flipⁿ η)
flipⁿ (right η) = left (flipⁿ η)

~-sym : ∀ {η : Nm Δ Δ′} {X Y} → η ∋ X ~ Y → flipⁿ η ∋ Y ~ X
~-sym here = here
~-sym (both↑ x) = both↑ (~-sym x)
~-sym (left↑ x) = right↑ (~-sym x)
~-sym (right↑ x) = left↑ (~-sym x)

idⁿ : ∀ Δ → Nm Δ Δ
idⁿ zero = []
idⁿ (suc Δ) = both (idⁿ Δ)

~-refl : (X : TyVar Δ) → idⁿ Δ ∋ X ~ X
~-refl zero = here
~-refl (suc X) = both↑ (~-refl X)

-- renamings that carry corresponding names to corresponding names
Carry : Nm Δ Δ′ → Nm Δ₁ Δ₁′ → Δ ⇒ʳ Δ₁ → Δ′ ⇒ʳ Δ₁′ → Set
Carry η η₁ ρ ρ′ = ∀ {X Y} → η ∋ X ~ Y → η₁ ∋ ρ X ~ ρ′ Y

Carry-ext : ∀ {η : Nm Δ Δ′} {η₁ : Nm Δ₁ Δ₁′} {ρ ρ′}
  → Carry η η₁ ρ ρ′ → Carry (both η) (both η₁) (extᵗ ρ) (extᵗ ρ′)
Carry-ext h here = here
Carry-ext h (both↑ x) = both↑ (h x)

Carry-keep : ∀ {η : Nm Δ Δ′} {η₁ : Nm Δ₁ Δ₁′} {ρ : Δ ↪ᵗ Δ₁} {ρ′ : Δ′ ↪ᵗ Δ₁′}
  → Carry η η₁ (toRenameᵗ ρ) (toRenameᵗ ρ′)
  → Carry (both η) (both η₁) (toRenameᵗ (keep ρ)) (toRenameᵗ (keep ρ′))
Carry-keep h here = here
Carry-keep h (both↑ x) = both↑ (h x)

------------------------------------------------------------------------
-- Types
------------------------------------------------------------------------

infix 4 _⊢_≈_

data _⊢_≈_ (η : Nm Δ Δ′) : Ty Δ → Ty Δ′ → Set where
  ≈-X : ∀ {X Y} → η ∋ X ~ Y → η ⊢ ＇ X ≈ ＇ Y
  ≈-ι : ∀ {ι} → η ⊢ ‵ ι ≈ ‵ ι
  ≈-★ : η ⊢ ★ ≈ ★
  ≈-⇒ : ∀ {A B A′ B′} → η ⊢ A ≈ A′ → η ⊢ B ≈ B′ → η ⊢ A ⇒ B ≈ A′ ⇒ B′
  ≈-∀ : ∀ {A A′} → both η ⊢ A ≈ A′ → η ⊢ `∀ A ≈ `∀ A′

≈-fun : ∀ {η : Nm Δ Δ′} {A B B′} → η ⊢ A ≈ B → η ⊢ A ≈ B′ → B ≡ B′
≈-fun (≈-X x) (≈-X y) = cong ＇_ (~-fun x y)
≈-fun ≈-ι ≈-ι = refl
≈-fun ≈-★ ≈-★ = refl
≈-fun (≈-⇒ a b) (≈-⇒ a′ b′) with ≈-fun a a′ | ≈-fun b b′
≈-fun (≈-⇒ a b) (≈-⇒ a′ b′) | refl | refl = refl
≈-fun (≈-∀ a) (≈-∀ a′) = cong `∀ (≈-fun a a′)

≈-sym : ∀ {η : Nm Δ Δ′} {A B} → η ⊢ A ≈ B → flipⁿ η ⊢ B ≈ A
≈-sym (≈-X x) = ≈-X (~-sym x)
≈-sym ≈-ι = ≈-ι
≈-sym ≈-★ = ≈-★
≈-sym (≈-⇒ a b) = ≈-⇒ (≈-sym a) (≈-sym b)
≈-sym (≈-∀ a) = ≈-∀ (≈-sym a)

≈-refl : (A : Ty Δ) → idⁿ Δ ⊢ A ≈ A
≈-refl (＇ X) = ≈-X (~-refl X)
≈-refl (‵ ι) = ≈-ι
≈-refl ★ = ≈-★
≈-refl (A ⇒ B) = ≈-⇒ (≈-refl A) (≈-refl B)
≈-refl (`∀ A) = ≈-∀ (≈-refl A)

≈-ren : ∀ {η : Nm Δ Δ′} {η₁ : Nm Δ₁ Δ₁′} {ρ ρ′} {A B}
  → Carry η η₁ ρ ρ′ → η ⊢ A ≈ B → η₁ ⊢ renameᵗ ρ A ≈ renameᵗ ρ′ B
≈-ren h (≈-X x) = ≈-X (h x)
≈-ren h ≈-ι = ≈-ι
≈-ren h ≈-★ = ≈-★
≈-ren h (≈-⇒ a b) = ≈-⇒ (≈-ren h a) (≈-ren h b)
≈-ren h (≈-∀ a) = ≈-∀ (≈-ren (Carry-ext h) a)

≈-⇑ : ∀ {η : Nm Δ Δ′} {A B} → η ⊢ A ≈ B → both η ⊢ ⇑ᵗ A ≈ ⇑ᵗ B
≈-⇑ = ≈-ren both↑

-- distinct types correspond to distinct types
≈-≢ : ∀ {η : Nm Δ Δ′} {A B A′ B′}
  → η ⊢ A ≈ A′ → η ⊢ B ≈ B′ → A ≢ B → A′ ≢ B′
≈-≢ a b ne refl = ne (≈-fun (≈-sym a) (≈-sym b))

------------------------------------------------------------------------
-- Coercions
------------------------------------------------------------------------

infix 4 _⊢_≈ᶜ_

-- the modes are not compared: they do not affect reduction
data _⊢_≈ᶜ_ : ∀ {Δ Δ′} (η : Nm Δ Δ′) {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    {A B A′ B′} → μ ⊢ A ⇝ B → μ′ ⊢ A′ ⇝ B′ → Set where
  ≈-id : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A A′}
      {a : Atom A} {a′ : Atom A′}
    → η ⊢ A ≈ A′ → η ⊢ id {μ = μ} a ≈ᶜ id {μ = μ′} a′
  ≈-↦ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
      {A B C D A′ B′ C′ D′}
      {c : flipᵐ μ ⊢ C ⇝ A} {d : μ ⊢ B ⇝ D}
      {c′ : flipᵐ μ′ ⊢ C′ ⇝ A′} {d′ : μ′ ⊢ B′ ⇝ D′}
    → η ⊢ c ≈ᶜ c′ → η ⊢ d ≈ᶜ d′ → η ⊢ (c ↦ d) ≈ᶜ (c′ ↦ d′)
  ≈-∀ᶜ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {c : extᵐ μ ⊢ A ⇝ B} {c′ : extᵐ μ′ ⊢ A′ ⇝ B′}
    → both η ⊢ c ≈ᶜ c′ → η ⊢ (∀ᶜ c) ≈ᶜ (∀ᶜ c′)
  ≈-! : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A G A′ G′}
      {g : Ground G} {g′ : Ground G′} {s : μ ⊢ G ∼★} {s′ : μ′ ⊢ G′ ∼★}
      {n : NonStar A} {n′ : NonStar A′} {c : μ ⊢ A ⇝ G} {c′ : μ′ ⊢ A′ ⇝ G′}
    → η ⊢ c ≈ᶜ c′
    → η ⊢ (_! ⦃ g ⦄ ⦃ s ⦄ c ⦃ n ⦄) ≈ᶜ (_! ⦃ g′ ⦄ ⦃ s′ ⦄ c′ ⦃ n′ ⦄)
  ≈-？ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {B G B′ G′}
      {g : Ground G} {g′ : Ground G′} {s : μ ⊢★∼ G} {s′ : μ′ ⊢★∼ G′}
      {n : NonStar B} {n′ : NonStar B′} {c : μ ⊢ G ⇝ B} {c′ : μ′ ⊢ G′ ⇝ B′}
    → η ⊢ c ≈ᶜ c′
    → η ⊢ (？_ ⦃ g ⦄ ⦃ s ⦄ c ⦃ n ⦄) ≈ᶜ (？_ ⦃ g′ ⦄ ⦃ s′ ⦄ c′ ⦃ n′ ⦄)
  ≈-ν̅ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {v : NonVar A} {v′ : NonVar A′} {z : zero ∈ᵗ A} {z′ : zero ∈ᵗ A′}
      {c : ν̅ᵐ μ ⊢ A ⇝ ⇑ᵗ B} {c′ : ν̅ᵐ μ′ ⊢ A′ ⇝ ⇑ᵗ B′}
      {h : B ≢ ★} {h′ : B′ ≢ ★}
    → η ⊢ B ≈ B′ → both η ⊢ c ≈ᶜ c′
    → η ⊢ (ν̅ᶜ_ ⦃ v ⦄ ⦃ z ⦄ c) h ≈ᶜ (ν̅ᶜ_ ⦃ v′ ⦄ ⦃ z′ ⦄ c′) h′
  ≈-ν : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {v : NonVar B} {v′ : NonVar B′} {z : zero ∈ᵗ B} {z′ : zero ∈ᵗ B′}
      {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {c′ : genᵐ μ′ ⊢ ⇑ᵗ A′ ⇝ B′}
      {h : A ≢ ★} {h′ : A′ ≢ ★}
    → η ⊢ A ≈ A′ → both η ⊢ c ≈ᶜ c′
    → η ⊢ (νᶜ_ ⦃ v ⦄ ⦃ z ⦄ c) h ≈ᶜ (νᶜ_ ⦃ v′ ⦄ ⦃ z′ ⦄ c′) h′
  ≈-be : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    → η ⊢ bot-elim {μ = μ} ≈ᶜ bot-elim {μ = μ′}
  ≈-bi : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    → η ⊢ bot-intro {μ = μ} ≈ᶜ bot-intro {μ = μ′}
  ≈-♯ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {X R X′ R′}
      {m : μ ‼ X ≡ X♯} {m′ : μ′ ‼ X′ ≡ X♯}
    → η ∋ X ~ X′ → η ⊢ R ≈ R′
    → η ⊢ (_♯_ {μ = μ} X R ⦃ m ⦄) ≈ᶜ (_♯_ {μ = μ′} X′ R′ ⦃ m′ ⦄)
  ≈-♭ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {X R X′ R′}
      {m : μ ‼ X ≡ X♯} {m′ : μ′ ‼ X′ ≡ X♯}
    → η ∋ X ~ X′ → η ⊢ R ≈ R′
    → η ⊢ (_♭_ {μ = μ} X R ⦃ m ⦄) ≈ᶜ (_♭_ {μ = μ′} X′ R′ ⦃ m′ ⦄)

mutual
  ≈-src : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′} → η ⊢ c ≈ᶜ c′ → η ⊢ A ≈ A′
  ≈-src (≈-id a) = a
  ≈-src (≈-↦ c d) = ≈-⇒ (≈-tgt c) (≈-src d)
  ≈-src (≈-∀ᶜ c) = ≈-∀ (≈-src c)
  ≈-src (≈-! c) = ≈-src c
  ≈-src (≈-？ c) = ≈-★
  ≈-src (≈-ν̅ b c) = ≈-∀ (≈-src c)
  ≈-src (≈-ν a c) = a
  ≈-src ≈-be = ≈-∀ (≈-X here)
  ≈-src ≈-bi = ≈-∀ ≈-★
  ≈-src (≈-♯ x r) = r
  ≈-src (≈-♭ x r) = ≈-X x

  ≈-tgt : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′} → η ⊢ c ≈ᶜ c′ → η ⊢ B ≈ B′
  ≈-tgt (≈-id a) = a
  ≈-tgt (≈-↦ c d) = ≈-⇒ (≈-src c) (≈-tgt d)
  ≈-tgt (≈-∀ᶜ c) = ≈-∀ (≈-tgt c)
  ≈-tgt (≈-! c) = ≈-★
  ≈-tgt (≈-？ c) = ≈-tgt c
  ≈-tgt (≈-ν̅ b c) = b
  ≈-tgt (≈-ν a c) = ≈-∀ (≈-tgt c)
  ≈-tgt ≈-be = ≈-∀ ≈-★
  ≈-tgt ≈-bi = ≈-∀ (≈-X here)
  ≈-tgt (≈-♯ x r) = ≈-X x
  ≈-tgt (≈-♭ x r) = r

≈ᶜ-sym : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
    {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
  → η ⊢ c ≈ᶜ c′ → flipⁿ η ⊢ c′ ≈ᶜ c
≈ᶜ-sym (≈-id a) = ≈-id (≈-sym a)
≈ᶜ-sym (≈-↦ c d) = ≈-↦ (≈ᶜ-sym c) (≈ᶜ-sym d)
≈ᶜ-sym (≈-∀ᶜ c) = ≈-∀ᶜ (≈ᶜ-sym c)
≈ᶜ-sym (≈-! c) = ≈-! (≈ᶜ-sym c)
≈ᶜ-sym (≈-？ c) = ≈-？ (≈ᶜ-sym c)
≈ᶜ-sym (≈-ν̅ b c) = ≈-ν̅ (≈-sym b) (≈ᶜ-sym c)
≈ᶜ-sym (≈-ν a c) = ≈-ν (≈-sym a) (≈ᶜ-sym c)
≈ᶜ-sym ≈-be = ≈-be
≈ᶜ-sym ≈-bi = ≈-bi
≈ᶜ-sym (≈-♯ x r) = ≈-♯ (~-sym x) (≈-sym r)
≈ᶜ-sym (≈-♭ x r) = ≈-♭ (~-sym x) (≈-sym r)

≈ᶜ-refl : ∀ {μ : Env∼ Δ} {A B} (c : μ ⊢ A ⇝ B) → idⁿ Δ ⊢ c ≈ᶜ c
≈ᶜ-refl (id a) = ≈-id (≈-refl _)
≈ᶜ-refl (c ↦ d) = ≈-↦ (≈ᶜ-refl c) (≈ᶜ-refl d)
≈ᶜ-refl (∀ᶜ c) = ≈-∀ᶜ (≈ᶜ-refl c)
≈ᶜ-refl (c !) = ≈-! (≈ᶜ-refl c)
≈ᶜ-refl (？ c) = ≈-？ (≈ᶜ-refl c)
≈ᶜ-refl ((ν̅ᶜ c) h) = ≈-ν̅ (≈-refl _) (≈ᶜ-refl c)
≈ᶜ-refl ((νᶜ c) h) = ≈-ν (≈-refl _) (≈ᶜ-refl c)
≈ᶜ-refl bot-elim = ≈-be
≈ᶜ-refl bot-intro = ≈-bi
≈ᶜ-refl (X ♯ R) = ≈-♯ (~-refl X) (≈-refl R)
≈ᶜ-refl (X ♭ R) = ≈-♭ (~-refl X) (≈-refl R)

≈-substʳ : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B C A′ B′ C′}
    {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′} (e : B ≡ C) (e′ : B′ ≡ C′)
  → η ⊢ c ≈ᶜ c′ → η ⊢ subst-right-⇝ e c ≈ᶜ subst-right-⇝ e′ c′
≈-substʳ refl refl c = c

≈-substˡ : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B C A′ B′ C′}
    {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′} (e : A ≡ C) (e′ : A′ ≡ C′)
  → η ⊢ c ≈ᶜ c′ → η ⊢ subst-left-⇝ e c ≈ᶜ subst-left-⇝ e′ c′
≈-substˡ refl refl c = c

≈ᶜ-ren : ∀ {η : Nm Δ Δ′} {η₁ : Nm Δ₁ Δ₁′} {ρ ρ′}
    {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {μ₁ : Env∼ Δ₁} {μ₁′ : Env∼ Δ₁′}
    {A B A′ B′} {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
    {q : ∀ X → μ₁ ‼ ρ X ≡ μ ‼ X} {q′ : ∀ X → μ₁′ ‼ ρ′ X ≡ μ′ ‼ X}
  → Carry η η₁ ρ ρ′ → η ⊢ c ≈ᶜ c′
  → η₁ ⊢ rename⇝ {μ′ = μ₁} ρ q c ≈ᶜ rename⇝ {μ′ = μ₁′} ρ′ q′ c′
≈ᶜ-ren h (≈-id {a = ＇ X} {＇ Y} a) = ≈-id (≈-ren h a)
≈ᶜ-ren h (≈-id {a = ‵ ι} {‵ ι′} a) = ≈-id (≈-ren h a)
≈ᶜ-ren h (≈-id {a = ★} {★} a) = ≈-id (≈-ren h a)
≈ᶜ-ren h (≈-id {a = ＇ X} {‵ ι} ())
≈ᶜ-ren h (≈-id {a = ＇ X} {★} ())
≈ᶜ-ren h (≈-id {a = ‵ ι} {＇ X} ())
≈ᶜ-ren h (≈-id {a = ‵ ι} {★} ())
≈ᶜ-ren h (≈-id {a = ★} {＇ X} ())
≈ᶜ-ren h (≈-id {a = ★} {‵ ι} ())
≈ᶜ-ren h (≈-↦ c d) = ≈-↦ (≈ᶜ-ren h c) (≈ᶜ-ren h d)
≈ᶜ-ren h (≈-∀ᶜ c) = ≈-∀ᶜ (≈ᶜ-ren (Carry-ext h) c)
≈ᶜ-ren h (≈-! c) = ≈-! (≈ᶜ-ren h c)
≈ᶜ-ren h (≈-？ c) = ≈-？ (≈ᶜ-ren h c)
≈ᶜ-ren h (≈-ν̅ b c) =
  ≈-ν̅ (≈-ren h b) (≈-substʳ _ _ (≈ᶜ-ren (Carry-ext h) c))
≈ᶜ-ren h (≈-ν a c) =
  ≈-ν (≈-ren h a) (≈-substˡ _ _ (≈ᶜ-ren (Carry-ext h) c))
≈ᶜ-ren h ≈-be = ≈-be
≈ᶜ-ren h ≈-bi = ≈-bi
≈ᶜ-ren h (≈-♯ x r) = ≈-♯ (h x) (≈-ren h r)
≈ᶜ-ren h (≈-♭ x r) = ≈-♭ (h x) (≈-ren h r)

------------------------------------------------------------------------
-- Terms
------------------------------------------------------------------------

-- which closed programs may take each other's place
Holes : Set₁
Holes = Term 0 → Term 0 → Set

flipᴴ : Holes → Holes
flipᴴ H M M′ = H M′ M

infix 4 _∣_⊢_≍_

data _∣_⊢_≍_ (H : Holes) : ∀ {Δ Δ′} → Nm Δ Δ′ → Term Δ → Term Δ′ → Set where
  ≍-` : ∀ {Δ Δ′} {η : Nm Δ Δ′} {x} → H ∣ η ⊢ ` x ≍ ` x
  ≍-ƛ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {N N′} → H ∣ η ⊢ N ≍ N′ → H ∣ η ⊢ ƛ N ≍ ƛ N′
  ≍-· : ∀ {Δ Δ′} {η : Nm Δ Δ′} {L M L′ M′}
    → H ∣ η ⊢ L ≍ L′ → H ∣ η ⊢ M ≍ M′ → H ∣ η ⊢ L · M ≍ L′ · M′
  ≍-Λ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {V V′}
    → H ∣ both η ⊢ V ≍ V′ → H ∣ η ⊢ Λ V ≍ Λ V′
  ≍-ν : ∀ {Δ Δ′} {η : Nm Δ Δ′} {A A′ L L′ C B C′ B′}
      {μ : Env∼ (suc Δ)} {μ′ : Env∼ (suc Δ′)}
      {c : μ ⊢ C ⇝ B} {c′ : μ′ ⊢ C′ ⇝ B′}
    → η ⊢ A ≈ A′ → H ∣ η ⊢ L ≍ L′ → both η ⊢ c ≈ᶜ c′
    → H ∣ η ⊢ (ν:= A ∙ L ⟨ c ⟩) ≍ (ν:= A′ ∙ L′ ⟨ c′ ⟩)
  ≍-$ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {κ} → H ∣ η ⊢ $ κ ≍ $ κ
  ≍-⊕ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {op L M L′ M′}
    → H ∣ η ⊢ L ≍ L′ → H ∣ η ⊢ M ≍ M′
    → H ∣ η ⊢ L ⊕[ op ] M ≍ L′ ⊕[ op ] M′
  ≍-⟨⟩ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {M M′ A B A′ B′}
      {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
    → H ∣ η ⊢ M ≍ M′ → η ⊢ c ≈ᶜ c′ → H ∣ η ⊢ M ⟨ c ⟩ ≍ M′ ⟨ c′ ⟩
  ≍-blame : ∀ {Δ Δ′} {η : Nm Δ Δ′} → H ∣ η ⊢ blame ≍ blame
  -- a reflexive proxy on one side
  ≍-proxyˡ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {M M′ A B} {μ : Env∼ Δ} {r : μ ⊢ A ⇝ B}
    → H ∣ η ⊢ M ≍ M′ → Refl⇝ r → H ∣ η ⊢ M ⟨ r ⟩ ≍ M′
  ≍-proxyʳ : ∀ {Δ Δ′} {η : Nm Δ Δ′} {M M′ A B} {μ : Env∼ Δ′} {r : μ ⊢ A ⇝ B}
    → H ∣ η ⊢ M ≍ M′ → Refl⇝ r → H ∣ η ⊢ M ≍ M′ ⟨ r ⟩
  ≍-hole : ∀ {Δ Δ′} {η : Nm Δ Δ′} {M M′ Q Q′}
    → H Q Q′ → M ≡ renameᵗᵐ ε↪ᵗ Q → M′ ≡ renameᵗᵐ ε↪ᵗ Q′
    → H ∣ η ⊢ M ≍ M′

≍-sym : ∀ {H} {η : Nm Δ Δ′} {M M′}
  → H ∣ η ⊢ M ≍ M′ → flipᴴ H ∣ flipⁿ η ⊢ M′ ≍ M
≍-sym ≍-` = ≍-`
≍-sym (≍-ƛ n) = ≍-ƛ (≍-sym n)
≍-sym (≍-· l m) = ≍-· (≍-sym l) (≍-sym m)
≍-sym (≍-Λ v) = ≍-Λ (≍-sym v)
≍-sym (≍-ν a l c) = ≍-ν (≈-sym a) (≍-sym l) (≈ᶜ-sym c)
≍-sym ≍-$ = ≍-$
≍-sym (≍-⊕ l m) = ≍-⊕ (≍-sym l) (≍-sym m)
≍-sym (≍-⟨⟩ m c) = ≍-⟨⟩ (≍-sym m) (≈ᶜ-sym c)
≍-sym ≍-blame = ≍-blame
≍-sym (≍-proxyˡ m r) = ≍-proxyʳ (≍-sym m) r
≍-sym (≍-proxyʳ m r) = ≍-proxyˡ (≍-sym m) r
≍-sym (≍-hole h e e′) = ≍-hole h e′ e

≍-mapᴴ : ∀ {H H₁ : Holes} {η : Nm Δ Δ′} {M M′}
  → (∀ {Q Q′} → H Q Q′ → H₁ Q Q′) → H ∣ η ⊢ M ≍ M′ → H₁ ∣ η ⊢ M ≍ M′
≍-mapᴴ f ≍-` = ≍-`
≍-mapᴴ f (≍-ƛ n) = ≍-ƛ (≍-mapᴴ f n)
≍-mapᴴ f (≍-· l m) = ≍-· (≍-mapᴴ f l) (≍-mapᴴ f m)
≍-mapᴴ f (≍-Λ v) = ≍-Λ (≍-mapᴴ f v)
≍-mapᴴ f (≍-ν a l c) = ≍-ν a (≍-mapᴴ f l) c
≍-mapᴴ f ≍-$ = ≍-$
≍-mapᴴ f (≍-⊕ l m) = ≍-⊕ (≍-mapᴴ f l) (≍-mapᴴ f m)
≍-mapᴴ f (≍-⟨⟩ m c) = ≍-⟨⟩ (≍-mapᴴ f m) c
≍-mapᴴ f ≍-blame = ≍-blame
≍-mapᴴ f (≍-proxyˡ m r) = ≍-proxyˡ (≍-mapᴴ f m) r
≍-mapᴴ f (≍-proxyʳ m r) = ≍-proxyʳ (≍-mapᴴ f m) r
≍-mapᴴ f (≍-hole h e e′) = ≍-hole (f h) e e′

-- there is one embedding of the empty store
ε-unique : (ρ : 0 ↪ᵗ Δ) → ρ ≡ ε↪ᵗ
ε-unique empty = refl
ε-unique (skip ρ) = cong skip (ε-unique ρ)

ren-ε : (ρ : Δ ↪ᵗ Δ₁) (M : Term 0)
  → renameᵗᵐ ρ (renameᵗᵐ ε↪ᵗ M) ≡ renameᵗᵐ ε↪ᵗ M
ren-ε ρ M = trans (renameᵗᵐ-∘ ρ ε↪ᵗ M)
  (cong (λ π → renameᵗᵐ π M) (ε-unique (ρ ∘↪ ε↪ᵗ)))

≍-ren : ∀ {H} {η : Nm Δ Δ′} {η₁ : Nm Δ₁ Δ₁′} {ρ : Δ ↪ᵗ Δ₁} {ρ′ : Δ′ ↪ᵗ Δ₁′}
    {M M′}
  → Carry η η₁ (toRenameᵗ ρ) (toRenameᵗ ρ′)
  → H ∣ η ⊢ M ≍ M′ → H ∣ η₁ ⊢ renameᵗᵐ ρ M ≍ renameᵗᵐ ρ′ M′
≍-ren h ≍-` = ≍-`
≍-ren h (≍-ƛ n) = ≍-ƛ (≍-ren h n)
≍-ren h (≍-· l m) = ≍-· (≍-ren h l) (≍-ren h m)
≍-ren {ρ = ρ} {ρ′} h (≍-Λ v) =
  ≍-Λ (≍-ren (Carry-keep {ρ = ρ} {ρ′ = ρ′} h) v)
≍-ren {ρ = ρ} {ρ′} h (≍-ν a l c) =
  ≍-ν (≈-ren h a) (≍-ren h l)
    (≈ᶜ-ren (Carry-keep {ρ = ρ} {ρ′ = ρ′} h) c)
≍-ren h ≍-$ = ≍-$
≍-ren h (≍-⊕ l m) = ≍-⊕ (≍-ren h l) (≍-ren h m)
≍-ren h (≍-⟨⟩ m c) = ≍-⟨⟩ (≍-ren h m) (≈ᶜ-ren h c)
≍-ren h ≍-blame = ≍-blame
≍-ren h (≍-proxyˡ m r) = ≍-proxyˡ (≍-ren h m) (Refl-ren _ _ r)
≍-ren h (≍-proxyʳ m r) = ≍-proxyʳ (≍-ren h m) (Refl-ren _ _ r)
≍-ren {ρ = ρ} {ρ′} h (≍-hole {Q = Q} {Q′} q refl refl) =
  ≍-hole q (ren-ε ρ Q) (ren-ε ρ′ Q′)

≍-⇑ : ∀ {H} {η : Nm Δ Δ′} {M M′}
  → H ∣ η ⊢ M ≍ M′ → H ∣ both η ⊢ ⇑ᵗᵐ M ≍ ⇑ᵗᵐ M′
≍-⇑ {Δ} {Δ′} {η = η} = ≍-ren {ρ = wk↪ᵗ} {ρ′ = wk↪ᵗ} carry
  where
  carry : Carry η (both η) (toRenameᵗ wk↪ᵗ) (toRenameᵗ wk↪ᵗ)
  carry {X} {Y} x rewrite toRename-wk-eq X | toRename-wk-eq Y = both↑ x

------------------------------------------------------------------------
-- Terms typed in the empty context have no free variables
------------------------------------------------------------------------

unshift∋ : ∀ {Γ : TermCtx Δ} {x A}
  → ⇑ᶜ Γ ∋ x ⦂ A → Σ[ B ∈ Ty Δ ] (Γ ∋ x ⦂ B)
unshift∋ {Γ = B ∷ Γ} Z = B , Z
unshift∋ {Γ = B ∷ Γ} (S x) with unshift∋ x
unshift∋ {Γ = B ∷ Γ} (S x) | C , y = C , S y

rename-closed : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A} (r : Rename)
  → (∀ {x B} → Γ ∋ x ⦂ B → r x ≡ x)
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → rename r M ≡ M
rename-closed r h (⊢` x) = cong `_ (h x)
rename-closed r h (⊢ƛ M⊢) = cong ƛ_ (rename-closed (ext r) h′ M⊢)
  where
  h′ : ∀ {x B} → (_ ∷ _) ∋ x ⦂ B → ext r x ≡ x
  h′ Z = refl
  h′ (S x) = cong suc (h x)
rename-closed r h (⊢· L⊢ M⊢) =
  cong₂ _·_ (rename-closed r h L⊢) (rename-closed r h M⊢)
rename-closed r h (⊢Λ v V⊢) =
  cong Λ_ (rename-closed r (λ x → h (proj₂ (unshift∋ x))) V⊢)
rename-closed r h (⊢ν L⊢ c e c⊢) =
  cong (λ L → ν:= _ ∙ L ⟨ c ⟩) (rename-closed r h L⊢)
rename-closed r h (⊢• V⊢ v) = refl
rename-closed r h (⊢$ κ) = refl
rename-closed r h (⊢⊕ op L⊢ M⊢) =
  cong₂ (λ L M → L ⊕[ op ] M) (rename-closed r h L⊢) (rename-closed r h M⊢)
rename-closed r h (⊢⟨⟩ M⊢ c c⊢) = cong (_⟨ c ⟩) (rename-closed r h M⊢)
rename-closed r h ⊢blame = refl

subst-closed : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A} (σ : Subst Δ)
  → (∀ {x B} → Γ ∋ x ⦂ B → σ x ≡ ` x)
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → subst σ M ≡ M
subst-closed σ h (⊢` x) = h x
subst-closed σ h (⊢ƛ M⊢) = cong ƛ_ (subst-closed (exts σ) h′ M⊢)
  where
  h′ : ∀ {x B} → (_ ∷ _) ∋ x ⦂ B → exts σ x ≡ ` x
  h′ Z = refl
  h′ (S x) = cong (rename suc) (h x)
subst-closed σ h (⊢· L⊢ M⊢) =
  cong₂ _·_ (subst-closed σ h L⊢) (subst-closed σ h M⊢)
subst-closed σ h (⊢Λ v V⊢) = cong Λ_ (subst-closed (liftˢ σ)
  (λ x → cong ⇑ᵗᵐ (h (proj₂ (unshift∋ x)))) V⊢)
subst-closed σ h (⊢ν L⊢ c e c⊢) =
  cong (λ L → ν:= _ ∙ L ⟨ c ⟩) (subst-closed σ h L⊢)
subst-closed σ h (⊢• V⊢ v) = refl
subst-closed σ h (⊢$ κ) = refl
subst-closed σ h (⊢⊕ op L⊢ M⊢) =
  cong₂ (λ L M → L ⊕[ op ] M) (subst-closed σ h L⊢) (subst-closed σ h M⊢)
subst-closed σ h (⊢⟨⟩ M⊢ c c⊢) = cong (_⟨ c ⟩) (subst-closed σ h M⊢)
subst-closed σ h ⊢blame = refl

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

∅⊢-ren : ∀ {Σ : TyStore Δ} {Q A} → ∅⊢ Q ⦂ A
  → ⟨ Δ , Σ , [] ⟩ ⊢ renameᵗᵐ ε↪ᵗ Q ⦂ renameᵗ none₀ A
∅⊢-ren t = isTm-typed (ε↪ᵗ , refl) refl t

-- the programs in the holes are closed
Typedᴴ : Holes → Set
Typedᴴ H = ∀ {Q Q′} → H Q Q′
  → Σ[ A ∈ Ty 0 ] ∅⊢ Q ⦂ A × Σ[ A′ ∈ Ty 0 ] ∅⊢ Q′ ⦂ A′

module _ {H : Holes} (tyᴴ : Typedᴴ H) where

  ≍-rename : ∀ {η : Nm Δ Δ′} {M M′} (r : Rename)
    → H ∣ η ⊢ M ≍ M′ → H ∣ η ⊢ rename r M ≍ rename r M′
  ≍-rename r ≍-` = ≍-`
  ≍-rename r (≍-ƛ n) = ≍-ƛ (≍-rename (ext r) n)
  ≍-rename r (≍-· l m) = ≍-· (≍-rename r l) (≍-rename r m)
  ≍-rename r (≍-Λ v) = ≍-Λ (≍-rename r v)
  ≍-rename r (≍-ν a l c) = ≍-ν a (≍-rename r l) c
  ≍-rename r ≍-$ = ≍-$
  ≍-rename r (≍-⊕ l m) = ≍-⊕ (≍-rename r l) (≍-rename r m)
  ≍-rename r (≍-⟨⟩ m c) = ≍-⟨⟩ (≍-rename r m) c
  ≍-rename r ≍-blame = ≍-blame
  ≍-rename r (≍-proxyˡ m p) = ≍-proxyˡ (≍-rename r m) p
  ≍-rename r (≍-proxyʳ m p) = ≍-proxyʳ (≍-rename r m) p
  ≍-rename r (≍-hole q refl refl) with tyᴴ q
  ≍-rename r (≍-hole q refl refl) | A , t , A′ , t′ =
    ≍-hole q (closedʳ t) (closedʳ t′)
    where
    closedʳ : ∀ {Δ Q A} → ∅⊢ Q ⦂ A
      → rename r (renameᵗᵐ (ε↪ᵗ {Δ}) Q) ≡ renameᵗᵐ ε↪ᵗ Q
    closedʳ t = trans (sym (renᵗ-rename ε↪ᵗ r _))
      (cong (renameᵗᵐ ε↪ᵗ) (rename-closed r (λ ()) t))

  Related : Nm Δ Δ′ → Subst Δ → Subst Δ′ → Set
  Related η σ σ′ = ∀ x → H ∣ η ⊢ σ x ≍ σ′ x

  ≍-subst : ∀ {η : Nm Δ Δ′} {σ σ′ M M′}
    → Related η σ σ′ → H ∣ η ⊢ M ≍ M′ → H ∣ η ⊢ subst σ M ≍ subst σ′ M′
  ≍-subst h (≍-` {x = x}) = h x
  ≍-subst {η = η} {σ} {σ′} h (≍-ƛ n) = ≍-ƛ (≍-subst h′ n)
    where
    h′ : Related η (exts σ) (exts σ′)
    h′ zero = ≍-`
    h′ (suc x) = ≍-rename suc (h x)
  ≍-subst h (≍-· l m) = ≍-· (≍-subst h l) (≍-subst h m)
  ≍-subst h (≍-Λ v) = ≍-Λ (≍-subst (λ x → ≍-⇑ (h x)) v)
  ≍-subst h (≍-ν a l c) = ≍-ν a (≍-subst h l) c
  ≍-subst h ≍-$ = ≍-$
  ≍-subst h (≍-⊕ l m) = ≍-⊕ (≍-subst h l) (≍-subst h m)
  ≍-subst h (≍-⟨⟩ m c) = ≍-⟨⟩ (≍-subst h m) c
  ≍-subst h ≍-blame = ≍-blame
  ≍-subst h (≍-proxyˡ m p) = ≍-proxyˡ (≍-subst h m) p
  ≍-subst h (≍-proxyʳ m p) = ≍-proxyʳ (≍-subst h m) p
  ≍-subst {σ = σ} {σ′} h (≍-hole q refl refl) with tyᴴ q
  ≍-subst {σ = σ} {σ′} h (≍-hole q refl refl) | A , t , A′ , t′ =
    ≍-hole q (subst-closed σ (λ ()) (∅⊢-ren {Σ = liftsᵗ _} t))
      (subst-closed σ′ (λ ()) (∅⊢-ren {Σ = liftsᵗ _} t′))

  ≍-[] : ∀ {η : Nm Δ Δ′} {N N′ W W′}
    → H ∣ η ⊢ N ≍ N′ → H ∣ η ⊢ W ≍ W′ → H ∣ η ⊢ N [ W ] ≍ N′ [ W′ ]
  ≍-[] {η = η} {W = W} {W′} n w = ≍-subst h n
    where
    h : Related η (singleSub W) (singleSub W′)
    h zero = w
    h (suc x) = ≍-`

------------------------------------------------------------------------
-- Reflexivity
------------------------------------------------------------------------

-- `V •` is typed only in a store whose newest name is bound
≍-refl : ∀ {H} {Γ : TermCtx Δ} {M A}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → H ∣ idⁿ Δ ⊢ M ≍ M
≍-refl M⊢ = go M⊢ refl
  where
  go : ∀ {H Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A}
    → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → Σ ≡ liftsᵗ Δ → H ∣ idⁿ Δ ⊢ M ≍ M
  go (⊢` x) e = ≍-`
  go (⊢ƛ M⊢) e = ≍-ƛ (go M⊢ e)
  go (⊢· L⊢ M⊢) e = ≍-· (go L⊢ e) (go M⊢ e)
  go (⊢Λ v V⊢) e = ≍-Λ (go V⊢ (cong store-lift e))
  go (⊢ν L⊢ c eq c⊢) e = ≍-ν (≈-refl _) (go L⊢ e) (≈ᶜ-refl c)
  go (⊢• V⊢ v) ()
  go (⊢$ κ) e = ≍-$
  go (⊢⊕ op L⊢ M⊢) e = ≍-⊕ (go L⊢ e) (go M⊢ e)
  go (⊢⟨⟩ M⊢ c c⊢) e = ≍-⟨⟩ (go M⊢ e) (≈ᶜ-refl c)
  go ⊢blame e = ≍-blame
