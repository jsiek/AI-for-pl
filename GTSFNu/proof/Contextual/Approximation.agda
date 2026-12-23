module proof.Contextual.Approximation where

-- File Charter:
--   * The relation of the dynamic gradual guarantee is sound for
--     contextual approximation and equivalence (notes/one-relation.md).
--   * Contexts (`Ctx`) are compiled source contexts with one hole, given
--     with their typing.  The hole may be open: under `ƛ` and `Λ`, and at
--     any type.  `Fits`: the body of each `Λ` above the hole is a value.
--   * `congruence`: terms related at the reflexive precision of their type
--     stay so in every context, by the compatibility lemmas; the rest of
--     the context is related to itself (`refl⊑`, `fundamental`).
--   * `_⊢_≲_⦂_` (contextual approximation up to blame) and `_⊢_≃_⦂_`
--     (contextual equivalence), observed at base types.
--   * `⊨-≲`, `⊨-≃`: related terms approximate each other.
--   * `⊑ᴳ-≲`: closed source programs of one type related by precision do.

open import Data.Fin using (zero)
open import Data.List using ([]; _∷_)
open import Data.Nat using (zero; suc)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; mk⇔)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (refl)

open import Types
open import Primitives using (Prim; primArgTy; primResultTy; addℕ; and𝔹)
open import Consistency using (_∼_; symᶜ)
open import Coercion using (⌈_⌉)
open import TermCtx using (TermCtx; ⇑ᶜ)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
import Imprecision as I
open import Elaborate using (compileᴱ; tyApp; dynamic-function-cast)
open import EagerCast using (eager)
open import CastTerms using (Term; Value; blame; $; ƛ_; Λ_; _·_; _⟨_⟩;
  _⊕[_]_)
open import Reduction using (Divergesᶜ)
open import proof.LR.Precision
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.EagerCast using (eager-eager)
open import proof.LR.CastInduction using (castLemma)
open import proof.LR.CompatTerm using (compat-ƛ; compat-·; compat-⊕)
open import proof.LR.CompatCast using (compat-⟨⟩)
open import proof.LR.CompatLam using (compat-Λ⊑Λ)
open import proof.LR.CompatTyApp using (compat-•⊑•)
open import proof.LR.Semantic
open import proof.LR.Relation using (ℰ; closedI)
open import proof.LR.Fundamental using (fundamental)
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.Refl using (diag; reflᵖ; reflCtx; refl-lift; refl⊑)
open import proof.LR.Guarantee using (w₀; closed⊨; part1; part2; part3;
  blameOf)
open import proof.Contextual.Equivalence using (_⇓_)

private
  variable
    Δ Δ₀ : TyCtx

------------------------------------------------------------------------
-- Contexts
------------------------------------------------------------------------

infixl 7 _·ˡ⟨_⟩_ _·ʳ⟨_⟩_ _·★ˡ⟨_⟩_ _·★ʳ⟨_⟩_

-- a compiled source context of type B in Γ, whose hole has type A₀ in Γ₀
data Ctx {Δ₀} (Γ₀ : TermCtx Δ₀) (A₀ : Ty Δ₀) :
    ∀ {Δ} → TermCtx Δ → Ty Δ → Set where
  □ : Ctx Γ₀ A₀ Γ₀ A₀
  ƛ_ : ∀ {Δ} {Γ : TermCtx Δ} {A B}
    → Ctx Γ₀ A₀ (A ∷ Γ) B → Ctx Γ₀ A₀ Γ (A ⇒ B)
  _·ˡ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A A′ B M}
    → Ctx Γ₀ A₀ Γ (A ⇒ B) → A ∼ A′ → Δ ∣ Γ ⊢ M ⦂ A′ → Ctx Γ₀ A₀ Γ B
  _·ʳ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A A′ B L}
    → Δ ∣ Γ ⊢ L ⦂ A ⇒ B → A ∼ A′ → Ctx Γ₀ A₀ Γ A′ → Ctx Γ₀ A₀ Γ B
  _·★ˡ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A′ M}
    → Ctx Γ₀ A₀ Γ ★ → A′ ∼ ★ → Δ ∣ Γ ⊢ M ⦂ A′ → Ctx Γ₀ A₀ Γ ★
  _·★ʳ⟨_⟩_ : ∀ {Δ} {Γ : TermCtx Δ} {A′ L}
    → Δ ∣ Γ ⊢ L ⦂ ★ → A′ ∼ ★ → Ctx Γ₀ A₀ Γ A′ → Ctx Γ₀ A₀ Γ ★
  Λ_ : ∀ {Δ} {Γ : TermCtx Δ} {A} {zero∈A : zero ∈ᵗ A}
    → Ctx Γ₀ A₀ (⇑ᶜ Γ) A → Ctx Γ₀ A₀ Γ (`∀ A)
  _•_ : ∀ {Δ} {Γ : TermCtx Δ} {B}
    → Ctx Γ₀ A₀ Γ (`∀ B) → (T : Ty Δ) → Ctx Γ₀ A₀ Γ (B [ T ]ᵗ)
  ⊕ˡ : ∀ {Δ} {Γ : TermCtx Δ} {A B M} (op : Prim)
    → Ctx Γ₀ A₀ Γ A → A ∼ primArgTy op → Δ ∣ Γ ⊢ M ⦂ B
    → B ∼ primArgTy op → Ctx Γ₀ A₀ Γ (primResultTy op)
  ⊕ʳ : ∀ {Δ} {Γ : TermCtx Δ} {A B L} (op : Prim)
    → Δ ∣ Γ ⊢ L ⦂ A → A ∼ primArgTy op → Ctx Γ₀ A₀ Γ B
    → B ∼ primArgTy op → Ctx Γ₀ A₀ Γ (primResultTy op)

module _ {Γ₀ : TermCtx Δ₀} {A₀ : Ty Δ₀} where

  infix 9 _⟦_⟧

  -- the context with M in its hole, compiled as `compileᴱ` does
  _⟦_⟧ : ∀ {Γ : TermCtx Δ} {B} → Ctx Γ₀ A₀ Γ B → Term Δ₀ → Term Δ
  □ ⟦ M ⟧ = M
  (ƛ C) ⟦ M ⟧ = ƛ C ⟦ M ⟧
  (C ·ˡ⟨ e ⟩ N⊢) ⟦ M ⟧ = C ⟦ M ⟧ · (compileᴱ N⊢ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  (L⊢ ·ʳ⟨ e ⟩ C) ⟦ M ⟧ = compileᴱ L⊢ · (C ⟦ M ⟧ ⟨ ⌈ eager (symᶜ e) ⌉ ⟩)
  (C ·★ˡ⟨ e ⟩ N⊢) ⟦ M ⟧ =
    (C ⟦ M ⟧ ⟨ ⌈ dynamic-function-cast ⌉ ⟩)
      · (compileᴱ N⊢ ⟨ ⌈ eager e ⌉ ⟩)
  (L⊢ ·★ʳ⟨ e ⟩ C) ⟦ M ⟧ =
    (compileᴱ L⊢ ⟨ ⌈ dynamic-function-cast ⌉ ⟩)
      · (C ⟦ M ⟧ ⟨ ⌈ eager e ⌉ ⟩)
  (Λ C) ⟦ M ⟧ = Λ C ⟦ M ⟧
  (_•_ {B = B} C T) ⟦ M ⟧ = tyApp (C ⟦ M ⟧) B T
  ⊕ˡ op C e N⊢ e′ ⟦ M ⟧ =
    (C ⟦ M ⟧ ⟨ ⌈ eager e ⌉ ⟩) ⊕[ op ] (compileᴱ N⊢ ⟨ ⌈ eager e′ ⌉ ⟩)
  ⊕ʳ op L⊢ e C e′ ⟦ M ⟧ =
    (compileᴱ L⊢ ⟨ ⌈ eager e ⌉ ⟩) ⊕[ op ] (C ⟦ M ⟧ ⟨ ⌈ eager e′ ⌉ ⟩)

  -- with M in the hole, the body of every Λ is a value
  Fits : ∀ {Γ : TermCtx Δ} {B} → Ctx Γ₀ A₀ Γ B → Term Δ₀ → Set
  Fits □ M = ⊤
  Fits (ƛ C) M = Fits C M
  Fits (C ·ˡ⟨ e ⟩ N⊢) M = Fits C M
  Fits (L⊢ ·ʳ⟨ e ⟩ C) M = Fits C M
  Fits (C ·★ˡ⟨ e ⟩ N⊢) M = Fits C M
  Fits (L⊢ ·★ʳ⟨ e ⟩ C) M = Fits C M
  Fits (Λ C) M = Value (C ⟦ M ⟧) × Fits C M
  Fits (C • T) M = Fits C M
  Fits (⊕ˡ op C e N⊢ e′) M = Fits C M
  Fits (⊕ʳ op L⊢ e C e′) M = Fits C M

------------------------------------------------------------------------
-- Related terms stay related in every context
------------------------------------------------------------------------

diag-noRv : ∀ Δ → NoRv (diag Δ)
diag-noRv zero = tt
diag-noRv (suc Δ) = diag-noRv Δ

infix 4 _⊨_⊑_⦂_

-- related at the reflexive precision of one type, in one context
_⊨_⊑_⦂_ : TermCtx Δ → Term Δ → Term Δ → Ty Δ → Set₁
_⊨_⊑_⦂_ {Δ} Γ M M′ A = diag Δ ∣ reflCtx Γ ⊨ M ⊑ M′ ⦂ A ⊑ A ∶ reflᵖ A

refl⊨ : ∀ {Γ : TermCtx Δ} {M A} (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → Γ ⊨ compileᴱ M⊢ ⊑ compileᴱ M⊢ ⦂ A
refl⊨ {Δ} M⊢ = fundamental ⦃ diag-noRv Δ ⦄ (refl⊑ M⊢)

cast⊨ : ∀ {Γ : TermCtx Δ} {M M′ A B} (e : A ∼ B)
  → Γ ⊨ M ⊑ M′ ⦂ A
  → Γ ⊨ M ⟨ ⌈ eager e ⌉ ⟩ ⊑ M′ ⟨ ⌈ eager e ⌉ ⟩ ⦂ B
cast⊨ {Δ} {B = B} e h =
  compat-⟨⟩ castLemma ⦃ diag-noRv Δ ⦄ h _ _ (eager-eager e) (eager-eager e)
    (reflᵖ B)

fun⊨ : ∀ {Γ : TermCtx Δ} {M M′} → Γ ⊨ M ⊑ M′ ⦂ ★
  → Γ ⊨ M ⟨ ⌈ dynamic-function-cast ⌉ ⟩
      ⊑ M′ ⟨ ⌈ dynamic-function-cast ⌉ ⟩ ⦂ ★ ⇒ ★
fun⊨ {Δ} h =
  compat-⟨⟩ castLemma ⦃ diag-noRv Δ ⦄ h _ _
    (eager-eager dynamic-function-cast) (eager-eager dynamic-function-cast)
    (⇒⊑⇒ ★⊑★ ★⊑★)

prim⊨ : ∀ {Γ : TermCtx Δ} {L L′ M M′} (op : Prim)
  → Γ ⊨ L ⊑ L′ ⦂ primArgTy op → Γ ⊨ M ⊑ M′ ⦂ primArgTy op
  → Γ ⊨ L ⊕[ op ] M ⊑ L′ ⊕[ op ] M′ ⦂ primResultTy op
prim⊨ addℕ hL hM = compat-⊕ addℕ hL hM
prim⊨ and𝔹 hL hM = compat-⊕ and𝔹 hL hM

module _ {Γ₀ : TermCtx Δ₀} {A₀ : Ty Δ₀} {M M′ : Term Δ₀}
    (h : Γ₀ ⊨ M ⊑ M′ ⦂ A₀) where

  congruence : ∀ {Γ : TermCtx Δ} {B} (C : Ctx Γ₀ A₀ Γ B)
    → Fits C M → Fits C M′ → Γ ⊨ C ⟦ M ⟧ ⊑ C ⟦ M′ ⟧ ⦂ B
  congruence □ f f′ = h
  congruence (ƛ C) f f′ = compat-ƛ (congruence C f f′)
  congruence (C ·ˡ⟨ e ⟩ N⊢) f f′ =
    compat-· (congruence C f f′) (cast⊨ (symᶜ e) (refl⊨ N⊢))
  congruence (L⊢ ·ʳ⟨ e ⟩ C) f f′ =
    compat-· (refl⊨ L⊢) (cast⊨ (symᶜ e) (congruence C f f′))
  congruence (C ·★ˡ⟨ e ⟩ N⊢) f f′ =
    compat-· (fun⊨ (congruence C f f′)) (cast⊨ e (refl⊨ N⊢))
  congruence (L⊢ ·★ʳ⟨ e ⟩ C) f f′ =
    compat-· (fun⊨ (refl⊨ L⊢)) (cast⊨ e (congruence C f f′))
  congruence {Γ = Γ} (Λ C) (v , f) (v′ , f′) =
    compat-Λ⊑Λ (refl-lift Γ) v v′ (congruence C f f′)
  congruence {Δ} (_•_ {B = B} C T) f f′ =
    compat-•⊑• ⦃ diag-noRv Δ ⦄ (congruence C f f′) (reflᵖ T)
      (reflᵖ (B [ T ]ᵗ))
  congruence (⊕ˡ op C e N⊢ e′) f f′ =
    prim⊨ op (cast⊨ e (congruence C f f′)) (cast⊨ e′ (refl⊨ N⊢))
  congruence (⊕ʳ op L⊢ e C e′) f f′ =
    prim⊨ op (cast⊨ e (refl⊨ L⊢)) (cast⊨ e′ (congruence C f f′))

------------------------------------------------------------------------
-- Contextual approximation and equivalence
------------------------------------------------------------------------

-- what two closed programs show, when the first may blame more
record Obs≲ (P P′ : Term 0) : Set where
  constructor obs≲
  field
    const→ : ∀ κ → P ⇓ $ κ → P′ ⇓ $ κ
    const← : ∀ κ → P′ ⇓ $ κ → (P ⇓ $ κ) ⊎ (P ⇓ blame)
    blame← : P′ ⇓ blame → P ⇓ blame
    diverges→ : Divergesᶜ P → Divergesᶜ P′

-- what two closed programs show, when they show the same
record Obs≃ (P P′ : Term 0) : Set where
  constructor obs≃
  field
    const⇔ : ∀ κ → (P ⇓ $ κ) ⇔ (P′ ⇓ $ κ)
    blame⇔ : (P ⇓ blame) ⇔ (P′ ⇓ blame)
    diverges⇔ : Divergesᶜ P ⇔ Divergesᶜ P′

infix 4 _⊢_≲_⦂_ _⊢_≃_⦂_

_⊢_≲_⦂_ : TermCtx Δ → Term Δ → Term Δ → Ty Δ → Set
Γ ⊢ M ≲ M′ ⦂ A = ∀ {ι} (C : Ctx Γ A [] (‵ ι)) → Fits C M → Fits C M′
  → Obs≲ (C ⟦ M ⟧) (C ⟦ M′ ⟧)

_⊢_≃_⦂_ : TermCtx Δ → Term Δ → Term Δ → Ty Δ → Set
Γ ⊢ M ≃ M′ ⦂ A = ∀ {ι} (C : Ctx Γ A [] (‵ ι)) → Fits C M → Fits C M′
  → Obs≃ (C ⟦ M ⟧) (C ⟦ M′ ⟧)

------------------------------------------------------------------------
-- Soundness
------------------------------------------------------------------------

-- closed programs of a base type, related at every stage
adequate : ∀ {ι} {P P′ : Term 0}
  → (∀ d n → ℰ d n (ι⊑ι {ι = ι}) w₀ closedI P P′) → Obs≲ P P′
adequate {ι} {P} {P′} E = obs≲ to from (λ (_ , _ , r) → blameOf E r) (part2 E)
  where
  to : ∀ κ → P ⇓ $ κ → P′ ⇓ $ κ
  to κ (_ , _ , r) with part1 E _ _ r ($ κ)
  to κ (_ , _ , r) | _ , _ , _ , r′ , _ , rel
      with proj₂ (proj₂ (proj₂ (proj₂ (rel 0))))
  to κ (_ , _ , r) | _ , _ , _ , r′ , _ , rel | lift (_ , refl , refl) =
    _ , _ , r′

  from : ∀ κ → P′ ⇓ $ κ → (P ⇓ $ κ) ⊎ (P ⇓ blame)
  from κ (_ , _ , r) with part3 E _ _ r ($ κ)
  from κ (_ , _ , r) | inj₂ b = inj₂ b
  from κ (_ , _ , r) | inj₁ (_ , _ , _ , r′ , _ , rel)
      with proj₂ (proj₂ (proj₂ (proj₂ (rel 0))))
  from κ (_ , _ , r) | inj₁ (_ , _ , _ , r′ , _ , rel)
      | lift (_ , refl , refl) = inj₁ (_ , _ , r′)

⊨-≲ : ∀ {Γ : TermCtx Δ} {M M′ A} → Γ ⊨ M ⊑ M′ ⦂ A → Γ ⊢ M ≲ M′ ⦂ A
⊨-≲ h C f f′ = adequate (closed⊨ (congruence h C f f′))

≲-both : ∀ {P P′ : Term 0} → Obs≲ P P′ → Obs≲ P′ P → Obs≃ P P′
≲-both (obs≲ c _ b d) (obs≲ c′ _ b′ d′) =
  obs≃ (λ κ → mk⇔ (c κ) (c′ κ)) (mk⇔ b′ b) (mk⇔ d d′)

⊨-≃ : ∀ {Γ : TermCtx Δ} {M M′ A}
  → Γ ⊨ M ⊑ M′ ⦂ A → Γ ⊨ M′ ⊑ M ⦂ A → Γ ⊢ M ≃ M′ ⦂ A
⊨-≃ h h′ C f f′ = ≲-both (⊨-≲ h C f f′) (⊨-≲ h′ C f′ f)

-- closed source programs of one type related by precision
⊑ᴳ-≲ : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero} {A} {p : μ I.⊢ A ⊑ A}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ A ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ A)
  → [] ⊢ compileᴱ M⊢ ≲ compileᴱ M′⊢ ⦂ A
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ with elaboration-preserves-precision M⊑ M⊢ M′⊢
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ | q , C⊑ with ⊑-unique q (reflᵖ A)
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ | q , C⊑ | refl = ⊨-≲ (fundamental C⊑)
