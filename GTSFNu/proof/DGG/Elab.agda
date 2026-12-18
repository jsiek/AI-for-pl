module proof.DGG.Elab where

-- File Charter:
--   * The elaboration relation `Elab` of the gradual-to-cast compiler
--     (`Elaborate.compileᴱ`): its shape, abstracting over the chosen
--     consistency evidence, with every inserted cast in eager normal
--     form (`Eager`).  `compileᴱ` produces an `Elab` (`compileᴱ-elab`).
--   * Projections to source typing and to cast typing (in every store:
--     an eager cast is valid in every store, `proof.Coercion.⌈⌉-valid`).
--   * Embedding-directed renaming of source terms (`Grenameᵐ`) and the
--     renaming of source typing along it (`rename-typingᴳ`).
--   * Does not depend on either version of the cast-term imprecision
--     relation.

open import Data.Fin using (zero)
open import Data.List using (_∷_)
import Data.Fin as Fin
import Data.Nat as Nat
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Types
open import TyStore using (TyStore; store-lift)
open import TermCtx using (TermCtx; ⇑ᶜ)
import TermCtx as T
open import Consistency
  using (Env∼; _⊢_∼_; _∼_; symᶜ; renameᶜ;
         _↪ᵗ_; keep; skip; toRenameᵗ; id↪ᵗ)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
import GradualTerms as G
open import Primitives
  using (Prim; constTy; primArgTy; primResultTy;
         constTy-renameᵗ; addℕ; and𝔹)
import CastTerms as C
open C using ()
  renaming (`_ to `ᵀ_; ƛ_ to ƛᵀ_; _·_ to _·ᵀ_; Λ_ to Λᵀ_; $ to $ᵀ;
            _⊕[_]_ to _⊕ᵀ[_]_; _⟨_⟩ to _⟨ᵀ_⟩)
open import Coercion using (⌈_⌉)
open import EagerCast using (eager)
open import Elaborate using (compileᴱ; dynamic-function-cast; tyApp)
open import proof.Coercion using (⌈⌉-valid)
open import proof.LR.EagerCast using (Eager; eager-eager)
open import proof.CompileTyping
  using (⊢tyApp; compileᴱ-value; dynamic-function-cast-eager)
open import proof.ImprecisionConsistency
  using (toRenameᵗ-injective; ty-all-injective)
open import TypeRenaming using (rename-occurs)
open import proof.TypeInTermSubst
  using (renameCtx-keep-shift; rename-openᵗ; toRename-keep-eq;
         renameᵗ-pointwise-id; toRename-id-eq)

lookup-uniqueᴳ : ∀ {Δ} {Γ : TermCtx Δ} {x A B}
  → Γ T.∋ x ⦂ A
  → Γ T.∋ x ⦂ B
  → A ≡ B
lookup-uniqueᴳ T.Z T.Z = refl
lookup-uniqueᴳ (T.S x∈) (T.S x∈′) =
  lookup-uniqueᴳ x∈ x∈′

typing-uniqueᴳ : ∀ {Δ} {Γ : TermCtx Δ} {M A B}
  → Δ ∣ Γ ⊢ M ⦂ A
  → Δ ∣ Γ ⊢ M ⦂ B
  → A ≡ B
typing-uniqueᴳ (G.⊢` x∈) (G.⊢` x∈′) =
  lookup-uniqueᴳ x∈ x∈′
typing-uniqueᴳ (G.⊢ƛ M⊢) (G.⊢ƛ M⊢′) =
  cong (_ ⇒_) (typing-uniqueᴳ M⊢ M⊢′)
typing-uniqueᴳ (G.⊢· L⊢ M⊢ A∼C)
    (G.⊢· L⊢′ M⊢′ B∼D)
    with typing-uniqueᴳ L⊢ L⊢′
typing-uniqueᴳ (G.⊢· L⊢ M⊢ A∼C)
    (G.⊢· L⊢′ M⊢′ B∼D)
    | refl =
  refl
typing-uniqueᴳ (G.⊢· L⊢ M⊢ A∼C)
    (G.⊢·★ L⊢′ M⊢′ B∼★)
    with typing-uniqueᴳ L⊢ L⊢′
typing-uniqueᴳ (G.⊢· L⊢ M⊢ A∼C)
    (G.⊢·★ L⊢′ M⊢′ B∼★)
    | ()
typing-uniqueᴳ (G.⊢·★ L⊢ M⊢ A∼★)
    (G.⊢· L⊢′ M⊢′ B∼D)
    with typing-uniqueᴳ L⊢ L⊢′
typing-uniqueᴳ (G.⊢·★ L⊢ M⊢ A∼★)
    (G.⊢· L⊢′ M⊢′ B∼D)
    | ()
typing-uniqueᴳ (G.⊢·★ L⊢ M⊢ A∼★)
    (G.⊢·★ L⊢′ M⊢′ B∼★) =
  refl
typing-uniqueᴳ (G.⊢Λ vM M⊢) (G.⊢Λ vM′ M⊢′) =
  cong `∀ (typing-uniqueᴳ M⊢ M⊢′)
typing-uniqueᴳ (G.⊢• {A = A} M⊢) (G.⊢• M⊢′) =
  cong (λ B → B [ A ]ᵗ)
    (ty-all-injective (typing-uniqueᴳ M⊢ M⊢′))
typing-uniqueᴳ (G.⊢$ κ) (G.⊢$ κ′) = refl
typing-uniqueᴳ (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg)
    (G.⊢⊕ op′ L⊢′ A′∼arg M⊢′ B′∼arg) =
  refl

-- the compiled term does not depend on the typing context's proof
compileᴱ-context-subst : ∀ {Δ} {Γ Γ′ : TermCtx Δ} {M : GTerm Δ}
    {A : Ty Δ}
  → (Γ≡Γ′ : Γ ≡ Γ′)
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A)
  → compileᴱ (subst (λ Γ₀ → Δ ∣ Γ₀ ⊢ M ⦂ A) Γ≡Γ′ M⊢)
    ≡ compileᴱ M⊢
compileᴱ-context-subst refl M⊢ = refl

------------------------------------------------------------------------
-- Embedding-directed renaming of source terms
------------------------------------------------------------------------

-- Embedding-directed renaming follows cast-term renaming under binders.
Grenameᵐ : ∀ {Δ Δ′} → Δ ↪ᵗ Δ′ → GTerm Δ → GTerm Δ′
Grenameᵐ η (G.` x) = G.` x
Grenameᵐ η (G.ƛ A ⇒ M) =
  G.ƛ renameᵗ (toRenameᵗ η) A ⇒ Grenameᵐ η M
Grenameᵐ η (L G.·[ ℓ ] M) =
  Grenameᵐ η L G.·[ ℓ ] Grenameᵐ η M
Grenameᵐ η (G.Λ M) = G.Λ (Grenameᵐ (keep η) M)
Grenameᵐ η (M G.`[ A ]) =
  Grenameᵐ η M G.`[ renameᵗ (toRenameᵗ η) A ]
Grenameᵐ η (G.$ κ) = G.$ κ
Grenameᵐ η (L G.⊕[ op at ℓ ] M) =
  Grenameᵐ η L G.⊕[ op at ℓ ] Grenameᵐ η M

rename-valueᵐᴳ : ∀ {Δ Δ′} (η : Δ ↪ᵗ Δ′) {V}
  → G.Value V
  → G.Value (Grenameᵐ η V)
rename-valueᵐᴳ η (G.ƛ A ⇒ N) =
  G.ƛ renameᵗ (toRenameᵗ η) A ⇒ Grenameᵐ η N
rename-valueᵐᴳ η (G.$ κ) = G.$ κ
rename-valueᵐᴳ η (G.Λ N) =
  G.Λ (Grenameᵐ (keep η) N)

renameᵗ-id↪ᵗ : ∀ {Δ} (A : Ty Δ)
  → renameᵗ (toRenameᵗ id↪ᵗ) A ≡ A
renameᵗ-id↪ᵗ A =
  renameᵗ-pointwise-id (toRenameᵗ id↪ᵗ) A toRename-id-eq

Grenameᵐ-rename : ∀ {Δ₀ Δ Δ′} (ρ : Δ ⇒ʳ Δ′)
    (η : Δ₀ ↪ᵗ Δ) (η′ : Δ₀ ↪ᵗ Δ′)
  → (∀ X → ρ (toRenameᵗ η X) ≡ toRenameᵗ η′ X)
  → (M : GTerm Δ₀)
  → G.renameᵗᴳ ρ (Grenameᵐ η M) ≡ Grenameᵐ η′ M
Grenameᵐ-rename ρ η η′ eq (G.` x) = refl
Grenameᵐ-rename ρ η η′ eq (G.ƛ A ⇒ M) =
  cong₂ G.ƛ_⇒_ A-eq (Grenameᵐ-rename ρ η η′ eq M)
  where
  A-eq =
    trans (renameᵗ-comp (toRenameᵗ η) ρ A)
      (renameᵗ-cong A eq)
Grenameᵐ-rename ρ η η′ eq (L G.·[ ℓ ] M) =
  cong₂ (λ L′ M′ → L′ G.·[ ℓ ] M′)
    (Grenameᵐ-rename ρ η η′ eq L)
    (Grenameᵐ-rename ρ η η′ eq M)
Grenameᵐ-rename ρ η η′ eq (G.Λ M) =
  cong G.Λ_ (Grenameᵐ-rename (extᵗ ρ) (keep η) (keep η′) ext-eq M)
  where
  ext-eq : ∀ X
    → extᵗ ρ (toRenameᵗ (keep η) X) ≡ toRenameᵗ (keep η′) X
  ext-eq Fin.zero = refl
  ext-eq (Fin.suc X) = cong Fin.suc (eq X)
Grenameᵐ-rename ρ η η′ eq (M G.`[ A ]) =
  cong₂ G._`[_] (Grenameᵐ-rename ρ η η′ eq M) A-eq
  where
  A-eq =
    trans (renameᵗ-comp (toRenameᵗ η) ρ A)
      (renameᵗ-cong A eq)
Grenameᵐ-rename ρ η η′ eq (G.$ κ) = refl
Grenameᵐ-rename ρ η η′ eq (L G.⊕[ op at ℓ ] M) =
  cong₂ (λ L′ M′ → L′ G.⊕[ op at ℓ ] M′)
    (Grenameᵐ-rename ρ η η′ eq L)
    (Grenameᵐ-rename ρ η η′ eq M)

Grenameᵐ-skip : ∀ {Δᴿ Δ} (η : Δᴿ ↪ᵗ Δ) (M : GTerm Δᴿ)
  → G.⇑ᵗᴳ (Grenameᵐ η M) ≡ Grenameᵐ (skip η) M
Grenameᵐ-skip η M =
  Grenameᵐ-rename Fin.suc η (skip η) (λ X → refl) M

Grenameᵐ-id : ∀ {Δ} (M : GTerm Δ)
  → Grenameᵐ id↪ᵗ M ≡ M
Grenameᵐ-id (G.` x) = refl
Grenameᵐ-id (G.ƛ A ⇒ M) =
  cong₂ G.ƛ_⇒_ (renameᵗ-id↪ᵗ A) (Grenameᵐ-id M)
Grenameᵐ-id (L G.·[ ℓ ] M) =
  cong₂ (λ L′ M′ → L′ G.·[ ℓ ] M′)
    (Grenameᵐ-id L) (Grenameᵐ-id M)
Grenameᵐ-id (G.Λ M) =
  cong G.Λ_ (Grenameᵐ-id M)
Grenameᵐ-id (M G.`[ A ]) =
  cong₂ G._`[_] (Grenameᵐ-id M) (renameᵗ-id↪ᵗ A)
Grenameᵐ-id (G.$ κ) = refl
Grenameᵐ-id (L G.⊕[ op at ℓ ] M) =
  cong₂ (λ L′ M′ → L′ G.⊕[ op at ℓ ] M′)
    (Grenameᵐ-id L) (Grenameᵐ-id M)

-- source typing is preserved by embedding-directed renaming
rename-typingᴳ : ∀ {Δ Δ′} {Γ : TermCtx Δ} {M : GTerm Δ} {A : Ty Δ}
    (η : Δ ↪ᵗ Δ′)
  → Δ ∣ Γ ⊢ M ⦂ A
  → Δ′ ∣ T.renameCtx (toRenameᵗ η) Γ ⊢ Grenameᵐ η M
      ⦂ renameᵗ (toRenameᵗ η) A
rename-typingᴳ η (G.⊢` x∈) =
  G.⊢` (T.renameᵗ-∋ (toRenameᵗ η) x∈)
rename-typingᴳ η (G.⊢ƛ M⊢) = G.⊢ƛ (rename-typingᴳ η M⊢)
rename-typingᴳ η (G.⊢· L⊢ M⊢ A∼D) =
  G.⊢· (rename-typingᴳ η L⊢) (rename-typingᴳ η M⊢)
    (renameᶜ (toRenameᵗ η) A∼D)
rename-typingᴳ η (G.⊢·★ L⊢ M⊢ A∼★) =
  G.⊢·★ (rename-typingᴳ η L⊢) (rename-typingᴳ η M⊢)
    (renameᶜ (toRenameᵗ η) A∼★)
rename-typingᴳ {Δ′ = Δ′} {Γ = Γ} η
    (G.⊢Λ {M = M} {A = A} {zero∈A = zero∈A} vM M⊢) =
  subst (λ T′ → Δ′ ∣ T.renameCtx (toRenameᵗ η) Γ
          ⊢ G.Λ (Grenameᵐ (keep η) M) ⦂ T′)
    (cong `∀ (renameᵗ-cong A (toRename-keep-eq η)))
    (G.⊢Λ
      {zero∈A = rename-occurs (toRenameᵗ (keep η))
        (toRenameᵗ-injective (keep η)) zero∈A}
      (rename-valueᵐᴳ (keep η) vM)
      (subst (λ Γ′ → Nat.suc Δ′ ∣ Γ′ ⊢ Grenameᵐ (keep η) M
               ⦂ renameᵗ (toRenameᵗ (keep η)) A)
        (renameCtx-keep-shift η Γ)
        (rename-typingᴳ (keep η) M⊢)))
rename-typingᴳ {Δ′ = Δ′} {Γ = Γ} η (G.⊢• {M = M} {B = B} {A = A} M⊢) =
  subst (λ T′ → Δ′ ∣ T.renameCtx (toRenameᵗ η) Γ
          ⊢ Grenameᵐ η M G.`[ renameᵗ (toRenameᵗ η) A ] ⦂ T′)
    (sym (rename-openᵗ (toRenameᵗ η) B A))
    (G.⊢• (rename-typingᴳ η M⊢))
rename-typingᴳ {Δ′ = Δ′} {Γ = Γ} η (G.⊢$ κ) =
  subst (λ T′ → Δ′ ∣ T.renameCtx (toRenameᵗ η) Γ ⊢ G.$ κ ⦂ T′)
    (constTy-renameᵗ (toRenameᵗ η) κ) (G.⊢$ κ)
rename-typingᴳ η (G.⊢⊕ addℕ L⊢ A∼arg M⊢ B∼arg) =
  G.⊢⊕ addℕ (rename-typingᴳ η L⊢) (renameᶜ (toRenameᵗ η) A∼arg)
    (rename-typingᴳ η M⊢) (renameᶜ (toRenameᵗ η) B∼arg)
rename-typingᴳ η (G.⊢⊕ and𝔹 L⊢ A∼arg M⊢ B∼arg) =
  G.⊢⊕ and𝔹 (rename-typingᴳ η L⊢) (renameᶜ (toRenameᵗ η) A∼arg)
    (rename-typingᴳ η M⊢) (renameᶜ (toRenameᵗ η) B∼arg)

------------------------------------------------------------------------
-- The elaboration relation
------------------------------------------------------------------------

data Elab {Δ : TyCtx} (Γ : TermCtx Δ) :
    GTerm Δ → C.Term Δ → Ty Δ → Set where
  E-` : ∀ {x A}
    → Γ T.∋ x ⦂ A
    → Elab Γ (G.` x) (`ᵀ x) A

  E-ƛ : ∀ {M N A B}
    → Elab (A ∷ Γ) M N B
    → Elab Γ (G.ƛ A ⇒ M) (ƛᵀ N) (A ⇒ B)

  E-· : ∀ {L Lᶜ M Mᶜ A B D ℓ} {ν : Env∼ Δ}
    → Elab Γ L Lᶜ (A ⇒ B)
    → Elab Γ M Mᶜ D
    → A ∼ D
    → (c : ν ⊢ D ∼ A)
    → Eager c
    → Elab Γ (L G.·[ ℓ ] M) (Lᶜ ·ᵀ (Mᶜ ⟨ᵀ ⌈ c ⌉ ⟩)) B

  E-·★ : ∀ {L Lᶜ M Mᶜ A ℓ} {ν′ : Env∼ Δ}
    → Elab Γ L Lᶜ ★
    → Elab Γ M Mᶜ A
    → A ∼ ★
    → (d : ν′ ⊢ A ∼ ★)
    → Eager d
    → Elab Γ (L G.·[ ℓ ] M)
        ((Lᶜ ⟨ᵀ ⌈ dynamic-function-cast ⌉ ⟩) ·ᵀ (Mᶜ ⟨ᵀ ⌈ d ⌉ ⟩)) ★

  E-Λ : ∀ {M N A}
    → (zero∈A : zero ∈ᵗ A)
    → G.Value M
    → C.Value N
    → Elab (⇑ᶜ Γ) M N A
    → Elab Γ (G.Λ M) (Λᵀ N) (`∀ A)

  E-[] : ∀ {M N B A C}
    → Elab Γ M N (`∀ B)
    → B [ A ]ᵗ ≡ C
    → Elab Γ (M G.`[ A ]) (tyApp N B A) C

  E-$ : ∀ κ
    → Elab Γ (G.$ κ) ($ᵀ κ) (constTy κ)

  E-⊕ : ∀ {L Lᶜ M Mᶜ A B ℓ} {ν ν′ : Env∼ Δ}
    → (op : Prim)
    → Elab Γ L Lᶜ A
    → A ∼ primArgTy op
    → (c : ν ⊢ A ∼ primArgTy op)
    → Eager c
    → Elab Γ M Mᶜ B
    → B ∼ primArgTy op
    → (d : ν′ ⊢ B ∼ primArgTy op)
    → Eager d
    → Elab Γ (L G.⊕[ op at ℓ ] M)
        ((Lᶜ ⟨ᵀ ⌈ c ⌉ ⟩) ⊕ᵀ[ op ] (Mᶜ ⟨ᵀ ⌈ d ⌉ ⟩)) (primResultTy op)

compileᴱ-elab : ∀ {Δ} {Γ : TermCtx Δ} {M : GTerm Δ} {A : Ty Δ}
  → (M⊢ : Δ ∣ Γ ⊢ M ⦂ A) → Elab Γ M (compileᴱ M⊢) A
compileᴱ-elab (G.⊢` x∈) = E-` x∈
compileᴱ-elab (G.⊢ƛ M⊢) = E-ƛ (compileᴱ-elab M⊢)
compileᴱ-elab (G.⊢· L⊢ M⊢ A∼D) =
  E-· (compileᴱ-elab L⊢) (compileᴱ-elab M⊢) A∼D
    (eager (symᶜ A∼D)) (eager-eager (symᶜ A∼D))
compileᴱ-elab (G.⊢·★ L⊢ M⊢ A∼★) =
  E-·★ (compileᴱ-elab L⊢) (compileᴱ-elab M⊢) A∼★
    (eager A∼★) (eager-eager A∼★)
compileᴱ-elab (G.⊢Λ {zero∈A = z} vM M⊢) =
  E-Λ z vM (compileᴱ-value vM M⊢) (compileᴱ-elab M⊢)
compileᴱ-elab (G.⊢• M⊢) = E-[] (compileᴱ-elab M⊢) refl
compileᴱ-elab (G.⊢$ κ) = E-$ κ
compileᴱ-elab (G.⊢⊕ op L⊢ A∼arg M⊢ B∼arg) =
  E-⊕ op (compileᴱ-elab L⊢) A∼arg (eager A∼arg) (eager-eager A∼arg)
    (compileᴱ-elab M⊢) B∼arg (eager B∼arg) (eager-eager B∼arg)

elab-gradual-typing : ∀ {Δ} {Γ : TermCtx Δ}
    {M : GTerm Δ} {N : C.Term Δ} {A : Ty Δ}
  → Elab Γ M N A
  → Δ ∣ Γ ⊢ M ⦂ A
elab-gradual-typing (E-` x∈) = G.⊢` x∈
elab-gradual-typing (E-ƛ Mᴱ) =
  G.⊢ƛ (elab-gradual-typing Mᴱ)
elab-gradual-typing (E-· Lᴱ Mᴱ A∼D c ec) =
  G.⊢· (elab-gradual-typing Lᴱ)
    (elab-gradual-typing Mᴱ) A∼D
elab-gradual-typing (E-·★ Lᴱ Mᴱ A∼★ d ed) =
  G.⊢·★ (elab-gradual-typing Lᴱ)
    (elab-gradual-typing Mᴱ) A∼★
elab-gradual-typing (E-Λ zero∈A vM vN Mᴱ) =
  G.⊢Λ {zero∈A = zero∈A} vM (elab-gradual-typing Mᴱ)
elab-gradual-typing (E-[] Mᴱ eq) =
  subst (λ T → _ ∣ _ ⊢ _ ⦂ T) eq
    (G.⊢• (elab-gradual-typing Mᴱ))
elab-gradual-typing (E-$ κ) = G.⊢$ κ
elab-gradual-typing (E-⊕ op Lᴱ A∼arg c ec Mᴱ B∼arg d ed) =
  G.⊢⊕ op (elab-gradual-typing Lᴱ) A∼arg
    (elab-gradual-typing Mᴱ) B∼arg

elab-cast-typing : ∀ {Δ} {Σ : TyStore Δ} {Γ : TermCtx Δ}
    {M : GTerm Δ} {N : C.Term Δ} {A : Ty Δ}
  → Elab Γ M N A
  → C.⟨ Δ , Σ , Γ ⟩ C.⊢ N ⦂ A
elab-cast-typing (E-` x∈) = C.⊢` x∈
elab-cast-typing (E-ƛ Mᴱ) =
  C.⊢ƛ (elab-cast-typing Mᴱ)
elab-cast-typing (E-· Lᴱ Mᴱ A∼D c ec) =
  C.⊢· (elab-cast-typing Lᴱ)
    (C.⊢⟨⟩ (elab-cast-typing Mᴱ) ⌈ c ⌉ (⌈⌉-valid c ec))
elab-cast-typing (E-·★ Lᴱ Mᴱ A∼★ d ed) =
  C.⊢· (C.⊢⟨⟩ (elab-cast-typing Lᴱ) ⌈ dynamic-function-cast ⌉
         (⌈⌉-valid dynamic-function-cast dynamic-function-cast-eager))
    (C.⊢⟨⟩ (elab-cast-typing Mᴱ) ⌈ d ⌉ (⌈⌉-valid d ed))
elab-cast-typing {Σ = Σ} (E-Λ zero∈A vM vN Mᴱ) =
  C.⊢Λ vN (elab-cast-typing {Σ = store-lift Σ} Mᴱ)
elab-cast-typing (E-[] Mᴱ eq) =
  subst (λ T → C.⟨ _ , _ , _ ⟩ C.⊢ _ ⦂ T) eq
    (⊢tyApp (elab-cast-typing Mᴱ))
elab-cast-typing (E-$ κ) = C.⊢$ κ
elab-cast-typing (E-⊕ op Lᴱ A∼arg c ec Mᴱ B∼arg d ed) =
  C.⊢⊕ op (C.⊢⟨⟩ (elab-cast-typing Lᴱ) ⌈ c ⌉ (⌈⌉-valid c ec))
    (C.⊢⟨⟩ (elab-cast-typing Mᴱ) ⌈ d ⌉ (⌈⌉-valid d ed))
