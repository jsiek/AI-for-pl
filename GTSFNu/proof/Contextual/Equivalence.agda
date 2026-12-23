module proof.Contextual.Equivalence where

-- File Charter:
--   * Contextual equivalence of closed cast terms (`_≈ᶜᵗˣ_`): in every
--     context whose two instances have a base type, one instance
--     returns a constant if and only if the other returns the same
--     constant, and one ends in blame if and only if the other does.  So
--     one diverges if and only if the other does.
--   * Contexts (`Cxt`) range over all cast terms: the hole may be under
--     `ƛ`, `Λ`, `ν`, casts and seals.
--   * `Twins`: two closed programs that run to related values, the
--     relation of `proof.Contextual.Related` with no holes.
--   * `twins-≈` : twins are contextually equivalent.  The simulation of
--     `proof.Contextual.Simulation` runs the two instances, and at a hole
--     runs both programs in the store of the moment.

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([])
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_)
open import Primitives using (Prim)
open import CastTerms hiding (subst)
open import Reduction hiding (keep)
import Reduction as R
open import proof.Reduction.Determinism using (blame-no-step; det-steps)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeSafety.Preservation using (multi-preservation)
open import proof.TypeSafety.Progress using (canonical-ℕ; canonical-𝔹;
  nv-const; bv-const)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.LR.WorldProps using (∘↪-idˡ; ∘↪-idʳ; ∘↪-assoc)
open import proof.LR.FreeTheorems using (∅⊢_⦂_)
open import proof.LR.Guarantee using (↠→^)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.LR.Steps
open import proof.Contextual.Related
open import proof.Contextual.Advance
open import proof.Contextual.RenameRun
import proof.Contextual.Simulation as Sim

private
  variable
    Δ Δ′ m n : TyCtx

------------------------------------------------------------------------
-- Contexts
------------------------------------------------------------------------

infixl 7 _·ˡ_ _·ʳ_
infixl 6 _⊕ˡ[_]_ _⊕ʳ[_]_

data Cxt : TyCtx → Set where
  □ : ∀ {Δ} → Cxt Δ
  ƛ_ : ∀ {Δ} → Cxt Δ → Cxt Δ
  _·ˡ_ : ∀ {Δ} → Cxt Δ → Term Δ → Cxt Δ
  _·ʳ_ : ∀ {Δ} → Term Δ → Cxt Δ → Cxt Δ
  Λ_ : ∀ {Δ} → Cxt (suc Δ) → Cxt Δ
  ν:=_∙_⟨_⟩ : ∀ {Δ} (A : Ty Δ) → Cxt Δ → {μ : Env∼ (suc Δ)}
    {C B : Ty (suc Δ)} → μ ⊢ C ⇝ B → Cxt Δ
  _⊕ˡ[_]_ : ∀ {Δ} → Cxt Δ → Prim → Term Δ → Cxt Δ
  _⊕ʳ[_]_ : ∀ {Δ} → Term Δ → Prim → Cxt Δ → Cxt Δ
  _⟨_⟩ : ∀ {Δ} → Cxt Δ → {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Cxt Δ

infix 9 _⟪_⟫

-- C with the closed program Q in its hole
_⟪_⟫ : Cxt Δ → Term 0 → Term Δ
□ ⟪ Q ⟫ = renameᵗᵐ ε↪ᵗ Q
(ƛ C) ⟪ Q ⟫ = ƛ C ⟪ Q ⟫
(C ·ˡ M) ⟪ Q ⟫ = C ⟪ Q ⟫ · M
(L ·ʳ C) ⟪ Q ⟫ = L · C ⟪ Q ⟫
(Λ C) ⟪ Q ⟫ = Λ C ⟪ Q ⟫
(ν:= A ∙ C ⟨ c ⟩) ⟪ Q ⟫ = ν:= A ∙ C ⟪ Q ⟫ ⟨ c ⟩
(C ⊕ˡ[ op ] M) ⟪ Q ⟫ = C ⟪ Q ⟫ ⊕[ op ] M
(L ⊕ʳ[ op ] C) ⟪ Q ⟫ = L ⊕[ op ] C ⟪ Q ⟫
(C ⟨ c ⟩) ⟪ Q ⟫ = C ⟪ Q ⟫ ⟨ c ⟩

------------------------------------------------------------------------
-- Contextual equivalence
------------------------------------------------------------------------

infix 3 _⇓_

-- M ends in N
_⇓_ : Term 0 → (∀ {Δ} → Term Δ) → Set
M ⇓ N = Σ[ m ∈ TyCtx ] Σ[ χs ∈ StoreChanges 0 m ] (M —↠[ χs ] N {m})

infix 3 _≈ᶜᵗˣ_

_≈ᶜᵗˣ_ : Term 0 → Term 0 → Set
Q ≈ᶜᵗˣ Q′ = ∀ (C : Cxt 0) {ι}
  → ∅⊢ C ⟪ Q ⟫ ⦂ ‵ ι → ∅⊢ C ⟪ Q′ ⟫ ⦂ ‵ ι
  → (∀ κ → (C ⟪ Q ⟫ ⇓ $ κ) ⇔ (C ⟪ Q′ ⟫ ⇓ $ κ))
    × ((C ⟪ Q ⟫ ⇓ blame) ⇔ (C ⟪ Q′ ⟫ ⇓ blame))

------------------------------------------------------------------------
-- Twins
------------------------------------------------------------------------

NoHoles : Holes
NoHoles Q Q′ = ⊥

-- a program that returns V, in at least one step
record Returns (Q : Term 0) {m} (V : Term m) : Set where
  constructor returns
  field
    {steps} : ℕ
    {χs} : StoreChanges 0 m
    run : Q —→^ suc steps [ χs ] V
    value : Value V
open Returns

record Twins (Q Q′ : Term 0) : Set where
  constructor twins
  field
    {A A′} : Ty 0
    typed : ∅⊢ Q ⦂ A
    typed′ : ∅⊢ Q′ ⦂ A′
    {ΔV ΔV′} : TyCtx
    {V} : Term ΔV
    {V′} : Term ΔV′
    ret : Returns Q V
    ret′ : Returns Q′ V′
    {ν} : Nm ΔV ΔV′
    related : NoHoles ∣ ν ⊢ V ≍ V′
open Twins

twins-sym : ∀ {Q Q′} → Twins Q Q′ → Twins Q′ Q
twins-sym (twins t t′ r r′ v) =
  twins t′ t r′ r (≍-mapᴴ (λ ()) (≍-sym v))

------------------------------------------------------------------------
-- Running twins in a larger store
------------------------------------------------------------------------

-- the names of a run, on top of those of the store it runs in
_⊕ⁿ_ : Nm m n → Nm Δ Δ′ → Nm (m + Δ) (n + Δ′)
[] ⊕ⁿ η = η
both ν ⊕ⁿ η = both (ν ⊕ⁿ η)
left ν ⊕ⁿ η = left (ν ⊕ⁿ η)
right ν ⊕ⁿ η = right (ν ⊕ⁿ η)

raise : ∀ m Θ → Θ ↪ᵗ m + Θ
raise zero Θ = id↪ᵗ
raise (suc m) Θ = skip (raise m Θ)

new-names : (ν : Nm m n) (η : Nm Δ Δ′)
  → Carry ν (ν ⊕ⁿ η) (toRenameᵗ (up m Δ)) (toRenameᵗ (up n Δ′))
new-names (both ν) η here = here
new-names (both ν) η (both↑ x) = both↑ (new-names ν η x)
new-names (left ν) η (left↑ x) = left↑ (new-names ν η x)
new-names (right ν) η (right↑ x) = right↑ (new-names ν η x)

old-names : (ν : Nm m n) (η : Nm Δ Δ′)
  → Carry η (ν ⊕ⁿ η) (toRenameᵗ (raise m Δ)) (toRenameᵗ (raise n Δ′))
old-names [] η {X} {Y} x
    rewrite toRename-id-eq X | toRename-id-eq Y = x
old-names (both ν) η x = both↑ (old-names ν η x)
old-names (left ν) η x = left↑ (old-names ν η x)
old-names (right ν) η x = right↑ (old-names ν η x)

wk-∘ : (ρ : Δ ↪ᵗ Δ′) → wk↪ᵗ ∘↪ ρ ≡ skip ρ
wk-∘ empty = refl
wk-∘ (keep ρ) = cong skip (∘↪-idˡ (keep ρ))
wk-∘ (skip ρ) = cong skip (∘↪-idˡ (skip ρ))

raise-run : ∀ Θ (χs : StoreChanges m n)
  → embedᶜˢ (upχs Θ χs) ∘↪ raise m Θ ≡ raise n Θ
raise-run Θ [] = ∘↪-idˡ _
raise-run {m} Θ (χ ∷ χs) =
  trans (∘↪-assoc (embedᶜˢ (upχs Θ χs)) (embedᶜ (upχ Θ χ)) (raise m Θ))
    (trans (cong (embedᶜˢ (upχs Θ χs) ∘↪_) (one χ)) (raise-run Θ χs))
  where
  one : ∀ {m n} (χ : StoreChange m n)
    → embedᶜ (upχ Θ χ) ∘↪ raise m Θ ≡ raise n Θ
  one R.keep = ∘↪-idˡ _
  one (bind A) = wk-∘ _

------------------------------------------------------------------------
-- The instances of a context run in step
------------------------------------------------------------------------

closedᵀ : Typedᴴ Twins
closedᵀ q = _ , typed q , _ , typed′ q

activeᵀ : ∀ {Q Q′} → Twins Q Q′
  → ∀ {Δ} → Final (renameᵗᵐ (ε↪ᵗ {Δ}) Q) → ⊥
activeᵀ (twins _ _ (returns r _) _ _) {Δ} f = stuck f (run-in Δ r)
  where
  stuck : ∀ {Δ Δ′ k} {M : Term Δ} {χs : StoreChanges Δ Δ′} {N}
    → Final M → M —→^ suc k [ χs ] N → ⊥
  stuck (inj₁ v) (more s _) = value-no-step v s
  stuck (inj₂ refl) (more s _) = blame-no-step s

openᵀ : ∀ {Q Q′} → Twins Q Q′ → ∀ {Δ Δ′} (η : Nm Δ Δ′)
  → Adv⁺ Twins η (renameᵗᵐ ε↪ᵗ Q) (renameᵗᵐ ε↪ᵗ Q′)
openᵀ (twins _ _ {m} {n} (returns {χs = χs} r _)
    (returns {χs = χs′} r′ _) {ν} v) {Δ} {Δ′} η =
  _ , adv (run-in Δ r) (steps→↠ (run-in Δ′ r′)) old
    (≍-ren {ρ = up m Δ} {ρ′ = up n Δ′} (new-names ν η) (≍-mapᴴ (λ ()) v))
  where
  old : Carry η (ν ⊕ⁿ η) (toRenameᵗ (embedᶜˢ (upχs Δ χs)))
    (toRenameᵗ (embedᶜˢ (upχs Δ′ χs′)))
  old = carry≡ (trans (sym (∘↪-idʳ _)) (raise-run Δ χs))
      (trans (sym (∘↪-idʳ _)) (raise-run Δ′ χs′)) (old-names ν η)
    where
    carry≡ : ∀ {ρ ρ₁ : Δ ↪ᵗ m + Δ} {ρ′ ρ₁′ : Δ′ ↪ᵗ n + Δ′}
      → ρ ≡ ρ₁ → ρ′ ≡ ρ₁′
      → Carry η (ν ⊕ⁿ η) (toRenameᵗ ρ₁) (toRenameᵗ ρ₁′)
      → Carry η (ν ⊕ⁿ η) (toRenameᵗ ρ) (toRenameᵗ ρ′)
    carry≡ refl refl h = h

open Sim Twins closedᵀ activeᵀ openᵀ using (sim; const-inv)

-- the two instances of a context are related
instances : ∀ {Q Q′} {Γ} → Twins Q Q′ → (C : Cxt Δ) → ∀ {A}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ C ⟪ Q ⟫ ⦂ A
  → Twins ∣ idⁿ Δ ⊢ C ⟪ Q ⟫ ≍ C ⟪ Q′ ⟫
instances q □ t = ≍-hole q refl refl
instances q (ƛ C) (⊢ƛ t) = ≍-ƛ (instances q C t)
instances q (C ·ˡ M) (⊢· t u) = ≍-· (instances q C t) (≍-refl u)
instances q (L ·ʳ C) (⊢· t u) = ≍-· (≍-refl t) (instances q C u)
instances q (Λ C) (⊢Λ v t) = ≍-Λ (instances q C t)
instances q (ν:= A ∙ C ⟨ c ⟩) (⊢ν t _ _ _) =
  ≍-ν (≈-refl A) (instances q C t) (≈ᶜ-refl c)
instances q (C ⊕ˡ[ op ] M) (⊢⊕ _ t u) = ≍-⊕ (instances q C t) (≍-refl u)
instances q (L ⊕ʳ[ op ] C) (⊢⊕ _ t u) = ≍-⊕ (≍-refl t) (instances q C u)
instances q (C ⟨ c ⟩) (⊢⟨⟩ t _ _) = ≍-⟨⟩ (instances q C t) (≈ᶜ-refl c)

base-stays : ∀ {ι} (χs : StoreChanges Δ Δ′) → (χs ▶ᵗ (‵ ι)) ≡ ‵ ι
base-stays [] = refl
base-stays (R.keep ∷ χs) = base-stays χs
base-stays (bind A ∷ χs) = base-stays χs

-- related values of a base type are one constant
related-const : ∀ {η : Nm Δ Δ′} {κ ι} {W : Term Δ′} {Σ}
  → ⟨ Δ′ , Σ , [] ⟩ ⊢ W ⦂ ‵ ι → Value W → Twins ∣ η ⊢ $ κ ≍ W → W ≡ $ κ
related-const {ι = `ℕ} t w m with canonical-ℕ w t
related-const {ι = `ℕ} t w m | nv-const refl = cong $ (sym (const-inv m))
related-const {ι = `𝔹} t w m with canonical-𝔹 w t
related-const {ι = `𝔹} t w m | bv-const refl = cong $ (sym (const-inv m))

module _ {Q Q′ : Term 0} (q : Twins Q Q′) (C : Cxt 0) {ι}
    (t : ∅⊢ C ⟪ Q ⟫ ⦂ ‵ ι) (t′ : ∅⊢ C ⟪ Q′ ⟫ ⦂ ‵ ι) where

  const-too : ∀ κ → (C ⟪ Q ⟫ ⇓ $ κ) → (C ⟪ Q′ ⟫ ⇓ $ κ)
  const-too κ (m , χs , r) with ↠→^ r
  const-too κ (m , χs , r) | k , r₁
      with sim t t′ (instances q C t) r₁ (inj₁ ($ κ))
  const-too κ (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , f)
      with det-steps r₂ r₁
  const-too κ (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , inj₂ (() , _))
      | refl
  const-too κ (m , χs , r) | k , r₁ | adv {χsᴿ = χs′} r₂ r′ _
      (m′ , inj₁ (_ , w)) | refl
      with related-const
        (subst (λ T → ⟨ _ , _ , [] ⟩ ⊢ _ ⦂ T) (base-stays χs′)
          (multi-preservation t′ r′)) w m′
  const-too κ (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , inj₁ (_ , w))
      | refl | refl = _ , _ , r′

  blame-too : (C ⟪ Q ⟫ ⇓ blame) → (C ⟪ Q′ ⟫ ⇓ blame)
  blame-too (m , χs , r) with ↠→^ r
  blame-too (m , χs , r) | k , r₁
      with sim t t′ (instances q C t) r₁ (inj₂ refl)
  blame-too (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , f)
      with det-steps r₂ r₁
  blame-too (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , inj₁ (() , _))
      | refl
  blame-too (m , χs , r) | k , r₁ | adv r₂ r′ _ (m′ , inj₂ (_ , refl))
      | refl = _ , _ , r′

twins-≈ : ∀ {Q Q′} → Twins Q Q′ → Q ≈ᶜᵗˣ Q′
twins-≈ q C t t′ =
  (λ κ → mk⇔ (const-too q C t t′ κ) (const-too (twins-sym q) C t′ t κ))
  , mk⇔ (blame-too q C t t′) (blame-too (twins-sym q) C t′ t)
