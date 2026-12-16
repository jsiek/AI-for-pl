module proof.LR.ConvSyntax where

-- File Charter:
--   * Syntactic facts about the generated reveal and conceal coercions
--     `〖 X , R ↑ B 〗` and `makeConceal X R B`, for the conversion lemma
--     of the logical relation (notes/logrel-dgg.md, Section 6.9, item 5).
--   * Coercions with different endpoints are compared packed with their
--     endpoints at one mode (`_≈ᶜ_`, from `proof.TermRename`).
--   * Renaming a generated coercion along an injective renaming
--     generates the coercion of the renamed variable, representation
--     and type, at the renamed mode.
--   * `replaceTy` commutes with substitution; at a variable it gives the
--     representation, or leaves another variable alone, and so the
--     generated coercions there are the unseal/seal or the identity.

open import Axiom.UniquenessOfIdentityProofs.WithK using (uip)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Nat using () renaming (suc to sucℕ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using
  (Env∼; _‼_; X♯; flipᵐ; extᵐ; flip-rename-env; extᵐ-rename; _↪ᵗ_;
   toRenameᵗ; renameEnv∼; renameEnv∼-preserves)
open import Coercion
open import CastTerms using (Term; _⟨_⟩)
open import proof.TermRename using
  (⟪_⟫; _≈ᶜ_; castPacked; ↦-≈; ∀-≈)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Packed coercions
------------------------------------------------------------------------

-- equal packed coercions make equal casts and have equal endpoints
⟨⟩-pk : ∀ {μ : Env∼ Δ} {M : Term Δ} {A B C D}
    {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ C ⇝ D}
  → c ≈ᶜ c′ → M ⟨ c ⟩ ≡ M ⟨ c′ ⟩
⟨⟩-pk {μ = μ} {M = M} eq = cong (castPacked {μ = μ} M) eq

tgtᶜ : ∀ {μ : Env∼ Δ} {A B C D} {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ C ⇝ D}
  → c ≈ᶜ c′ → B ≡ D
tgtᶜ refl = refl

------------------------------------------------------------------------
-- Renaming generated coercions
------------------------------------------------------------------------

Injective : (Δ ⇒ʳ Δ′) → Set
Injective ρ = ∀ {X Y} → ρ X ≡ ρ Y → X ≡ Y

ext-injective : ∀ {ρ : Δ ⇒ʳ Δ′} → Injective ρ → Injective (extᵗ ρ)
ext-injective inj {zero} {zero} eq = refl
ext-injective inj {zero} {suc Y} ()
ext-injective inj {suc X} {zero} ()
ext-injective inj {suc X} {suc Y} eq = cong suc (inj (suc-injective eq))

suc-inj : Injective {Δ = Δ} suc
suc-inj = suc-injective

mutual
  〖〗-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    → (ρ : Δ ⇒ʳ Δ′) → Injective ρ
    → (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
    → ∀ X R B (m : μ ‼ X ≡ X♯)
    → rename⇝ {μ′ = μ′} ρ eq (〖_,_↑_〗 {μ = μ} X R B ⦃ m ⦄)
      ≈ᶜ 〖 ρ X , renameᵗ ρ R ↑ renameᵗ ρ B 〗 ⦃ trans (eq X) m ⦄
  〖〗-rename ρ inj eq X R (＇ Y) m with X ≟ Y | ρ X ≟ ρ Y
  〖〗-rename ρ inj eq X R (＇ .X) m | yes refl | yes refl = refl
  〖〗-rename ρ inj eq X R (＇ .X) m | yes refl | no ne = ⊥-elim (ne refl)
  〖〗-rename ρ inj eq X R (＇ Y) m | no ne | yes e = ⊥-elim (ne (inj e))
  〖〗-rename ρ inj eq X R (＇ Y) m | no ne | no ne′ = refl
  〖〗-rename ρ inj eq X R (‵ ι) m = refl
  〖〗-rename ρ inj eq X R ★ m = refl
  〖〗-rename {μ = μ} {μ′} ρ inj eq X R (A ⇒ B) m =
    ↦-≈
      (trans
        (makeConceal-rename {μ = flipᵐ μ} {μ′ = flipᵐ μ′} ρ inj
          (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) X R A (flip-X♯ μ X m))
        (cong (λ m′ → ⟪ makeConceal (ρ X) (renameᵗ ρ R) (renameᵗ ρ A)
                          ⦃ m′ ⦄ ⟫)
          (uip _ _)))
      (〖〗-rename {μ = μ} {μ′ = μ′} ρ inj eq X R B m)
  〖〗-rename {μ = μ} {μ′} ρ inj eq X R (`∀ A) m =
    ∀-≈ (trans
      (〖〗-rename {μ = extᵐ μ} {μ′ = extᵐ μ′} (extᵗ ρ) (ext-injective inj)
        (extᵐ-rename ρ eq) (suc X) (⇑ᵗ R) A m)
      (cong (λ R′ → ⟪ 〖 suc (ρ X) , R′ ↑ renameᵗ (extᵗ ρ) A 〗
                        ⦃ trans (eq X) m ⦄ ⟫)
        (renameᵗ-shift ρ R)))

  makeConceal-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′}
    → (ρ : Δ ⇒ʳ Δ′) → Injective ρ
    → (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
    → ∀ X R B (m : μ ‼ X ≡ X♯)
    → rename⇝ {μ′ = μ′} ρ eq (makeConceal {μ = μ} X R B ⦃ m ⦄)
      ≈ᶜ makeConceal (ρ X) (renameᵗ ρ R) (renameᵗ ρ B) ⦃ trans (eq X) m ⦄
  makeConceal-rename ρ inj eq X R (＇ Y) m with X ≟ Y | ρ X ≟ ρ Y
  makeConceal-rename ρ inj eq X R (＇ .X) m | yes refl | yes refl = refl
  makeConceal-rename ρ inj eq X R (＇ .X) m | yes refl | no ne =
    ⊥-elim (ne refl)
  makeConceal-rename ρ inj eq X R (＇ Y) m | no ne | yes e =
    ⊥-elim (ne (inj e))
  makeConceal-rename ρ inj eq X R (＇ Y) m | no ne | no ne′ = refl
  makeConceal-rename ρ inj eq X R (‵ ι) m = refl
  makeConceal-rename ρ inj eq X R ★ m = refl
  makeConceal-rename {μ = μ} {μ′} ρ inj eq X R (A ⇒ B) m =
    ↦-≈
      (trans
        (〖〗-rename {μ = flipᵐ μ} {μ′ = flipᵐ μ′} ρ inj
          (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) X R A (flip-X♯ μ X m))
        (cong (λ m′ → ⟪ 〖 ρ X , renameᵗ ρ R ↑ renameᵗ ρ A 〗 ⦃ m′ ⦄ ⟫)
          (uip _ _)))
      (makeConceal-rename {μ = μ} {μ′ = μ′} ρ inj eq X R B m)
  makeConceal-rename {μ = μ} {μ′} ρ inj eq X R (`∀ A) m =
    ∀-≈ (trans
      (makeConceal-rename {μ = extᵐ μ} {μ′ = extᵐ μ′} (extᵗ ρ)
        (ext-injective inj) (extᵐ-rename ρ eq) (suc X) (⇑ᵗ R) A m)
      (cong (λ R′ → ⟪ makeConceal (suc (ρ X)) R′ (renameᵗ (extᵗ ρ) A)
                        ⦃ trans (eq X) m ⦄ ⟫)
        (renameᵗ-shift ρ R)))

-- the renaming of the seal mode along any renaming
sealᵐ-rename : (ρ : Δ ⇒ʳ Δ′) → ∀ X → sealᵐ ‼ (ρ X) ≡ sealᵐ ‼ X
sealᵐ-rename ρ X = trans (sealᵐ-‼ (ρ X)) (sym (sealᵐ-‼ X))

-- the generated reveal at the mode `sealᵐ`, renamed
〖〗♯-rename : (ρ : Δ ⇒ʳ Δ′) → Injective ρ → ∀ X R B
  → rename⇝ ρ (sealᵐ-rename ρ) 〖 X , R ↑ B 〗♯
    ≈ᶜ 〖 ρ X , renameᵗ ρ R ↑ renameᵗ ρ B 〗♯
〖〗♯-rename ρ inj X R B =
  trans (〖〗-rename {μ = sealᵐ} {μ′ = sealᵐ} ρ inj (sealᵐ-rename ρ)
          X R B (sealᵐ-‼ X))
    (cong (λ m → ⟪ 〖 ρ X , renameᵗ ρ R ↑ renameᵗ ρ B 〗 ⦃ m ⦄ ⟫)
      (uip _ _))

replaceTy-rename : (ρ : Δ ⇒ʳ Δ′) → Injective ρ → ∀ X R B
  → renameᵗ ρ (replaceTy X R B) ≡ replaceTy (ρ X) (renameᵗ ρ R) (renameᵗ ρ B)
replaceTy-rename ρ inj X R B = tgtᶜ (〖〗♯-rename ρ inj X R B)

------------------------------------------------------------------------
-- `replaceTy` at variables and under substitution
------------------------------------------------------------------------

replaceTy-self : ∀ (X : TyVar Δ) R → replaceTy X R (＇ X) ≡ R
replaceTy-self X R with X ≟ X
replaceTy-self X R | yes refl = refl
replaceTy-self X R | no ne = ⊥-elim (ne refl)

replaceTy-other : ∀ {X Y : TyVar Δ} R → Y ≢ X → replaceTy X R (＇ Y) ≡ ＇ Y
replaceTy-other {X = X} {Y} R ne with X ≟ Y
replaceTy-other {X = X} {.X} R ne | yes refl = ⊥-elim (ne refl)
replaceTy-other {X = X} {Y} R ne | no ne′ = refl

replaceTy-subst : ∀ (X : TyVar Δ′) R (σ : Δ ⇒ˢ Δ′) A
  → replaceTy X R (substᵗ σ A) ≡ substᵗ (λ Z → replaceTy X R (σ Z)) A
replaceTy-subst X R σ (＇ Z) = refl
replaceTy-subst X R σ (‵ ι) = refl
replaceTy-subst X R σ ★ = refl
replaceTy-subst X R σ (A ⇒ B) =
  cong₂ _⇒_ (replaceTy-subst X R σ A) (replaceTy-subst X R σ B)
replaceTy-subst X R σ (`∀ A) =
  cong `∀ (trans (replaceTy-subst (suc X) (⇑ᵗ R) (extsᵗ σ) A)
    (substᵗ-cong A eq))
  where
  eq : ∀ Z → replaceTy (suc X) (⇑ᵗ R) (extsᵗ σ Z)
    ≡ extsᵗ (λ Z′ → replaceTy X R (σ Z′)) Z
  eq zero = replaceTy-other {X = suc X} (⇑ᵗ R) (λ ())
  eq (suc Z) = sym (replaceTy-rename suc suc-inj X R (σ Z))

------------------------------------------------------------------------
-- The generated coercions at a variable
------------------------------------------------------------------------

〖〗-self : ∀ {μ : Env∼ Δ} (X : TyVar Δ) R {T} (m : μ ‼ X ≡ X♯) → T ≡ ＇ X
  → 〖_,_↑_〗 {μ = μ} X R T ⦃ m ⦄ ≈ᶜ _♭_ X R ⦃ m ⦄
〖〗-self X R m refl with X ≟ X
〖〗-self X R m refl | yes refl = refl
〖〗-self X R m refl | no ne = ⊥-elim (ne refl)

〖〗-other : ∀ {μ : Env∼ Δ} {X Y : TyVar Δ} R {T} (m : μ ‼ X ≡ X♯)
  → T ≡ ＇ Y → Y ≢ X
  → 〖 X , R ↑ T 〗 ⦃ m ⦄ ≈ᶜ id {μ = μ} (＇ Y)
〖〗-other {X = X} {Y} R m refl ne with X ≟ Y
〖〗-other {X = X} {.X} R m refl ne | yes refl = ⊥-elim (ne refl)
〖〗-other {X = X} {Y} R m refl ne | no ne′ = refl

makeConceal-self : ∀ {μ : Env∼ Δ} (X : TyVar Δ) R {T} (m : μ ‼ X ≡ X♯)
  → T ≡ ＇ X
  → makeConceal {μ = μ} X R T ⦃ m ⦄ ≈ᶜ _♯_ X R ⦃ m ⦄
makeConceal-self X R m refl with X ≟ X
makeConceal-self X R m refl | yes refl = refl
makeConceal-self X R m refl | no ne = ⊥-elim (ne refl)

makeConceal-other : ∀ {μ : Env∼ Δ} {X Y : TyVar Δ} R {T}
    (m : μ ‼ X ≡ X♯)
  → T ≡ ＇ Y → Y ≢ X
  → makeConceal X R T ⦃ m ⦄ ≈ᶜ id {μ = μ} (＇ Y)
makeConceal-other {X = X} {Y} R m refl ne with X ≟ Y
makeConceal-other {X = X} {.X} R m refl ne | yes refl = ⊥-elim (ne refl)
makeConceal-other {X = X} {Y} R m refl ne | no ne′ = refl

------------------------------------------------------------------------
-- Seal spots
------------------------------------------------------------------------

-- a mode at which the variable α may be sealed.  The relation and the
-- reduction rules read seals at any mode; a generated coercion's mode
-- only moves under `↦` (flipped) and `∀` (extended), so the lemmas
-- about generated coercions hold at every spot.
record Spot {Δ} (α : TyVar Δ) : Set where
  constructor spot
  field
    {spotᵐ} : Env∼ Δ
    spot‼ : spotᵐ ‼ α ≡ X♯

open Spot public

-- the generated reveal and conceal, the seal and the unseal at a spot
rev : ∀ {α : TyVar Δ} (s : Spot α) (R B : Ty Δ)
  → spotᵐ s ⊢ B ⇝ replaceTy α R B
rev {α = α} s R B = 〖 α , R ↑ B 〗 ⦃ spot‼ s ⦄

con : ∀ {α : TyVar Δ} (s : Spot α) (R B : Ty Δ)
  → spotᵐ s ⊢ replaceTy α R B ⇝ B
con {α = α} s R B = makeConceal α R B ⦃ spot‼ s ⦄

sealᶜ : ∀ {α : TyVar Δ} (s : Spot α) (R : Ty Δ) → spotᵐ s ⊢ R ⇝ ＇ α
sealᶜ {α = α} s R = _♯_ α R ⦃ spot‼ s ⦄

unsealᶜ : ∀ {α : TyVar Δ} (s : Spot α) (R : Ty Δ) → spotᵐ s ⊢ ＇ α ⇝ R
unsealᶜ {α = α} s R = _♭_ α R ⦃ spot‼ s ⦄

-- the spot of a function's domain, and of a `∀`'s body
flipₛ : ∀ {α : TyVar Δ} → Spot α → Spot α
flipₛ {α = α} s =
  spot {spotᵐ = flipᵐ (spotᵐ s)} (flip-X♯ (spotᵐ s) α (spot‼ s))

sucₛ : ∀ {α : TyVar Δ} → Spot α → Spot {sucℕ Δ} (suc α)
sucₛ s = spot {spotᵐ = extᵐ (spotᵐ s)} (spot‼ s)

-- a spot renamed
renₛ : ∀ (ρ : Δ ↪ᵗ Δ′) {α : TyVar Δ} → Spot α → Spot (toRenameᵗ ρ α)
renₛ ρ {α} s = spot {spotᵐ = renameEnv∼ ρ (spotᵐ s)}
  (trans (renameEnv∼-preserves ρ (spotᵐ s) α) (spot‼ s))

-- the spot of the generated reveal at the mode `sealᵐ`
sealₛ : (X : TyVar Δ) → Spot X
sealₛ X = spot {spotᵐ = sealᵐ} (sealᵐ-‼ X)

-- a spot along an equation of variables
moveₛ : ∀ {α α′ : TyVar Δ} → α ≡ α′ → Spot α → Spot α′
moveₛ refl s = s

-- the generated coercions at their own variable
rev-self : ∀ {α : TyVar Δ} (s : Spot α) R {T} → T ≡ ＇ α
  → rev s R T ≈ᶜ unsealᶜ s R
rev-self {α = α} s R = 〖〗-self α R (spot‼ s)

con-self : ∀ {α : TyVar Δ} (s : Spot α) R {T} → T ≡ ＇ α
  → con s R T ≈ᶜ sealᶜ s R
con-self {α = α} s R = makeConceal-self α R (spot‼ s)

-- the generated coercions at another variable
rev-other : ∀ {α Y : TyVar Δ} (s : Spot α) R {T} → T ≡ ＇ Y → Y ≢ α
  → rev s R T ≈ᶜ id {μ = spotᵐ s} (＇ Y)
rev-other s R = 〖〗-other R (spot‼ s)

con-other : ∀ {α Y : TyVar Δ} (s : Spot α) R {T} → T ≡ ＇ Y → Y ≢ α
  → con s R T ≈ᶜ id {μ = spotᵐ s} (＇ Y)
con-other s R = makeConceal-other R (spot‼ s)

-- a variable outside the renaming's image is not replaced
replaceTy-new : (ρ : Δ ⇒ʳ Δ′) {β : TyVar Δ′} (R : Ty Δ′)
  → (∀ X → ρ X ≢ β) → ∀ T → replaceTy β R (renameᵗ ρ T) ≡ renameᵗ ρ T
replaceTy-new ρ R nb (＇ X) = replaceTy-other R (nb X)
replaceTy-new ρ R nb (‵ ι) = refl
replaceTy-new ρ R nb ★ = refl
replaceTy-new ρ R nb (A ⇒ B) =
  cong₂ _⇒_ (replaceTy-new ρ R nb A) (replaceTy-new ρ R nb B)
replaceTy-new ρ {β} R nb (`∀ A) =
  cong `∀ (replaceTy-new (extᵗ ρ) (⇑ᵗ R) nb′ A)
  where
  nb′ : ∀ X → extᵗ ρ X ≢ suc β
  nb′ zero ()
  nb′ (suc X) eq = nb X (suc-injective eq)
