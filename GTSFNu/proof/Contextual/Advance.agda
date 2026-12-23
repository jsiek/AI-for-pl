module proof.Contextual.Advance where

-- File Charter:
--   * `Adv P j η M M′`: M takes j steps, M′ takes some, and the terms
--     reached satisfy P at names that extend η.
--   * Building one: from the end (`now`), by a step on either side
--     (`stepˡ`, `stepʳ`, `stepsʳ`), by an allocation on both (`alloc`), under
--     frames (`under`), and in sequence (`andThen`).

open import Data.List using ([])
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
  toRenameᵗ-∘)
open import CastTerms using (Term; Value; blame)
open import Reduction
open import proof.Reduction using (_++χ_; composeReduction)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq)
open import proof.LR.Steps
open import proof.LR.FrameProps using (embedᶜˢ-++; steps-++)
open import proof.LR.WorldProps using (∘↪-idʳ)
open import proof.LR.Observe using (Frames; plugs; renFs; plugs-steps;
  plugs-↠)
open import proof.Contextual.Related

private
  variable
    Δ Δ′ Δ₁ Δ₁′ : TyCtx

-- a value, or blame
Final : Term Δ → Set
Final M = Value M ⊎ M ≡ blame

-- what holds of the terms reached
Post : Set₁
Post = ∀ {Δ Δ′} → Nm Δ Δ′ → Term Δ → Term Δ′ → Set

record Adv (P : Post) (j : ℕ) (η : Nm Δ Δ′) (M : Term Δ) (M′ : Term Δ′)
    : Set where
  constructor adv
  field
    {Δᴺ Δᴺ′} : TyCtx
    {χsᴸ} : StoreChanges Δ Δᴺ
    {χsᴿ} : StoreChanges Δ′ Δᴺ′
    {N} : Term Δᴺ
    {N′} : Term Δᴺ′
    runˡ : M —→^ j [ χsᴸ ] N
    runʳ : M′ —↠[ χsᴿ ] N′
    {ηᴺ} : Nm Δᴺ Δᴺ′
    carry : Carry η ηᴺ (toRenameᵗ (embedᶜˢ χsᴸ)) (toRenameᵗ (embedᶜˢ χsᴿ))
    post : P ηᴺ N N′

open Adv public

module _ {P : Post} {η : Nm Δ Δ′} {M : Term Δ} {M′ : Term Δ′} where

  now : P η M M′ → Adv P 0 η M M′
  now p = adv none ↠-refl h p
    where
    h : Carry η η (toRenameᵗ id↪ᵗ) (toRenameᵗ id↪ᵗ)
    h {X} {Y} x rewrite toRename-id-eq X | toRename-id-eq Y = x

  stepˡ : ∀ {j M₁} → M —→[ keep ] M₁ → Adv P j η M₁ M′
    → Adv P (suc j) η M M′
  stepˡ s (adv {χsᴸ = χs} {χs′} r r′ {η₁} h p) =
    adv (more s r) r′
      (subst (λ ρ → Carry η η₁ (toRenameᵗ ρ) (toRenameᵗ (embedᶜˢ χs′)))
        (sym (∘↪-idʳ (embedᶜˢ χs))) h) p

  stepʳ : ∀ {j M₁′} → M′ —→[ keep ] M₁′ → Adv P j η M M₁′
    → Adv P j η M M′
  stepʳ s (adv {χsᴸ = χs} {χs′} r r′ {η₁} h p) =
    adv r (↠-step s r′)
      (subst (λ ρ → Carry η η₁ (toRenameᵗ (embedᶜˢ χs)) (toRenameᵗ ρ))
        (sym (∘↪-idʳ (embedᶜˢ χs′))) h) p

  alloc : ∀ {j A A′ M₁ M₁′} → M —→[ bind A ] M₁ → M′ —→[ bind A′ ] M₁′
    → Adv P j (both η) M₁ M₁′ → Adv P (suc j) η M M′
  alloc s s′ (adv {χsᴸ = χs} {χs′} r r′ {η₁} h p) =
    adv (more s r) (↠-step s′ r′) h′ p
    where
    old : ∀ {Δ₀ Δ₂} (ρ : suc Δ₀ ↪ᵗ Δ₂) X
      → toRenameᵗ ρ (suc X) ≡ toRenameᵗ (ρ ∘↪ wk↪ᵗ) X
    old ρ X = trans (cong (toRenameᵗ ρ) (sym (toRename-wk-eq X)))
      (sym (toRenameᵗ-∘ ρ wk↪ᵗ X))
    h′ : Carry η η₁ (toRenameᵗ (embedᶜˢ χs ∘↪ wk↪ᵗ))
      (toRenameᵗ (embedᶜˢ χs′ ∘↪ wk↪ᵗ))
    h′ {X} {Y} x = subst₂ (η₁ ∋_~_) (old (embedᶜˢ χs) X)
      (old (embedᶜˢ χs′) Y) (h (both↑ x))

  andThen : ∀ {i j} {Q : Post} (a : Adv P i η M M′)
    → Adv Q j (ηᴺ a) (N a) (N′ a) → Adv Q (i + j) η M M′
  andThen {Q = Q} (adv {χsᴸ = χs} {χs′} r r′ h p)
      (adv {χsᴸ = ψs} {ψs′} s s′ {η₂} g q) =
    adv (steps-++ r s) (composeReduction r′ s′) h′ q
    where
    eq : ∀ {Δ₀ Δ₁ Δ₂} (φs : StoreChanges Δ₀ Δ₁) (θs : StoreChanges Δ₁ Δ₂) X
      → toRenameᵗ (embedᶜˢ θs) (toRenameᵗ (embedᶜˢ φs) X)
        ≡ toRenameᵗ (embedᶜˢ (φs ++χ θs)) X
    eq φs θs X = trans (sym (toRenameᵗ-∘ (embedᶜˢ θs) (embedᶜˢ φs) X))
      (cong (λ ρ → toRenameᵗ ρ X) (sym (embedᶜˢ-++ φs θs)))
    h′ : Carry η η₂ (toRenameᵗ (embedᶜˢ (χs ++χ ψs)))
      (toRenameᵗ (embedᶜˢ (χs′ ++χ ψs′)))
    h′ {X} {Y} x = subst₂ (η₂ ∋_~_) (eq χs ψs X) (eq χs′ ψs′ Y) (g (h x))

  under : ∀ {j} {Q : Post} (Fs : Frames Δ) (Fs′ : Frames Δ′)
    → (∀ {Δ₁ Δ₁′} {η₁ : Nm Δ₁ Δ₁′} {ρ ρ′} {N N′}
         → Carry η η₁ (toRenameᵗ ρ) (toRenameᵗ ρ′) → P η₁ N N′
         → Q η₁ (plugs (renFs ρ Fs) N) (plugs (renFs ρ′ Fs′) N′))
    → Adv P j η M M′ → Adv Q j η (plugs Fs M) (plugs Fs′ M′)
  under Fs Fs′ f (adv r r′ h p) =
    adv (plugs-steps Fs r) (plugs-↠ Fs′ r′) h (f h p)

------------------------------------------------------------------------
-- Several steps that leave the store alone
------------------------------------------------------------------------

infix 2 _↠ᵏ_
infixr 5 _◅_

data _↠ᵏ_ {Δ} : Term Δ → Term Δ → Set where
  [] : ∀ {M} → M ↠ᵏ M
  _◅_ : ∀ {M N L} → M —→[ keep ] N → N ↠ᵏ L → M ↠ᵏ L

-- a context whose hole is in evaluation position
Cong : (Term Δ → Term Δ) → Set
Cong {Δ} C = ∀ {M N : Term Δ} → M —→[ keep ] N → C M —→[ keep ] C N

mapᵏ : ∀ {C : Term Δ → Term Δ} {M N} → Cong C → M ↠ᵏ N → C M ↠ᵏ C N
mapᵏ f [] = []
mapᵏ f (s ◅ r) = f s ◅ mapᵏ f r

_◅◅_ : ∀ {M N L : Term Δ} → M ↠ᵏ N → N ↠ᵏ L → M ↠ᵏ L
[] ◅◅ r = r
(s ◅ q) ◅◅ r = s ◅ (q ◅◅ r)

stepsʳ : ∀ {P : Post} {η : Nm Δ Δ′} {j M M′ M₁′}
  → M′ ↠ᵏ M₁′ → Adv P j η M M₁′ → Adv P j η M M′
stepsʳ [] a = a
stepsʳ (s ◅ r) a = stepʳ s (stepsʳ r a)

------------------------------------------------------------------------
-- Progress on the left
------------------------------------------------------------------------

Rel≍ : Holes → Post
Rel≍ H η M M′ = H ∣ η ⊢ M ≍ M′

Adv⁺ : Holes → Nm Δ Δ′ → Term Δ → Term Δ′ → Set
Adv⁺ H η M M′ = Σ[ j ∈ ℕ ] Adv (Rel≍ H) (suc j) η M M′
