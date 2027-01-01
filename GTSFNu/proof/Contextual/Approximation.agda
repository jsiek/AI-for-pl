module proof.Contextual.Approximation where

-- File Charter:
--   * The relation of the dynamic gradual guarantee is sound for
--     contextual approximation and equivalence (notes/one-relation.md).
--   * `congruence`: terms related at the reflexive precision of their type
--     stay so in every context, by the compatibility lemmas; the rest of
--     the context is related to itself (`refl⊨`).
--   * `⊨-≲`, `⊨-≃`: related terms approximate each other.
--   * `closed-⊨`: related closed programs are related under any binders.
--   * `⊑ᴳ-≲`: closed source programs of one type related by precision
--     approximate each other.

open import Data.List using ([]; _∷_)
open import Data.Nat using (zero; suc)
open import Data.Product using (_,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong;
  subst; subst₂; trans)
open import Types
open import Primitives using (Prim; primArgTy; primResultTy; addℕ; and𝔹)
open import Consistency using (_∼_; symᶜ; _↪ᵗ_; toRenameᵗ; ε↪ᵗ)
open import Coercion using (⌈_⌉)
open import TermCtx using (TermCtx)
open import GradualTerms using (GTerm; _∣_⊢_⦂_)
open import GradualTermImprecision using (_∣_⊢ᴳ_⊑_⦂_⊑_∶_)
import Imprecision as I
open import Elaborate using (compileᴱ; dynamic-function-cast)
open import EagerCast using (eager)
open import CastTerms using (Term; blame; $; `_; _⟨_⟩; _⊕[_]_; renameᵗᵐ;
  ⟨_,_,_⟩; _⊢_⦂_; Subst)
import CastTerms as CT
open import ContextualEquivalence
open import proof.CompileTyping using (compileᴱ-typing)
open import Data.Unit using (tt)
open import Function using (mk⇔)
open import TyStore using (TyStore)
open import proof.TermInTermSubst using (typing-rename)
open import proof.LR.Precision
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.PrecisionSubst
open import proof.LR.EagerCast using (eager-eager)
open import proof.LR.CompatSubst using (subst-id)
open import proof.LR.Semantic
open import proof.LR.Meta using (elaboration-preserves-precision)
open import proof.LR.Refl using (diag; reflᵖ; reflCtx; refl-lift; refl⊑)
open import proof.LR.FreeTheorems using (∅⊢_⦂_)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.SubstLemma using (RenI; rr≡; rleaf; 𝒱-ren)
open import proof.LR.CastLemma using (ℰ-conv)
open import proof.LR.CastInduction using (castLemma)
open import proof.LR.CompatTerm using (compat-ƛ; compat-·; compat-⊕)
open import proof.LR.CompatCast using (compat-⟨⟩)
open import proof.LR.CompatLam using (compat-Λ⊑Λ)
open import proof.LR.CompatTyApp using (compat-•⊑•)
open import proof.LR.Fundamental using (fundamental)
open import proof.LR.Guarantee using (w₀; closed⊨; part1; part2; part3;
  blameOf)
import proof.LR.Iff as Iff
open import proof.Contextual.Related using (rename-closed; subst-closed; ren-ε;
  ∅⊢-ren)

private
  variable
    Δ Δ₀ : TyCtx

------------------------------------------------------------------------
-- Related terms stay related in every context
------------------------------------------------------------------------

diag-noRv : ∀ Δ → NoRv (diag Δ)
diag-noRv zero = tt
diag-noRv (suc Δ) = diag-noRv Δ

≲-both : ∀ {P P′ : Term 0} → Obs≲ P P′ → Obs≲ P′ P → Obs≃ P P′
≲-both (obs≲ c _ b d) (obs≲ c′ _ b′ d′) =
  obs≃ (λ κ → mk⇔ (c κ) (c′ κ)) (mk⇔ b′ b) (mk⇔ d d′)

------------------------------------------------------------------------
-- Closed programs, under any binders
------------------------------------------------------------------------

-- the empty correspondence, inside any other
noneᴿ : CRen [] (diag Δ)
ρl noneᴿ = toRenameᵗ ε↪ᵗ
ρr noneᴿ = toRenameᵗ ε↪ᵗ
ren↔ noneᴿ ()
renOnly noneᴿ ()
renRv noneᴿ ()

∅⊢-weaken : ∀ {M A} {Σ : TyStore Δ} (Γ : TermCtx Δ) → ∅⊢ M ⦂ A
  → ⟨ Δ , Σ , Γ ⟩ ⊢ renameᵗᵐ ε↪ᵗ M ⦂ renameᵗ (toRenameᵗ ε↪ᵗ) A
∅⊢-weaken {A = A} Γ t =
  subst₂ (λ N B → ⟨ _ , _ , Γ ⟩ ⊢ N ⦂ B)
    (rename-closed (λ x → x) (λ ()) t′) (renameᵗ-cong A (λ ()))
    (typing-rename (λ ()) t′)
  where
  t′ = ∅⊢-ren {Σ = _} t

close-closed : ∀ {Θ M A} (η : Δ ↪ᵗ Θ) (σ : Subst Θ) → ∅⊢ M ⦂ A
  → close η σ (renameᵗᵐ ε↪ᵗ M) ≡ renameᵗᵐ ε↪ᵗ M
close-closed {M = M} η σ t =
  trans (cong (CT.subst σ) (ren-ε η M))
    (subst-closed σ (λ ()) (∅⊢-ren {Σ = liftsᵗ _} t))

------------------------------------------------------------------------
-- Related terms stay related in every context
------------------------------------------------------------------------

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

  congruence : ∀ {Γ : TermCtx Δ} {B} (C : SrcCxt Γ₀ A₀ Γ B)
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
-- Soundness
------------------------------------------------------------------------

-- closed programs of a base type, related at every stage
adequate : ∀ {ι} {P P′ : Term 0}
  → (∀ d n → ℰ d n (ι⊑ι {Φ = []} {ι}) w₀ closedI P P′) → Obs≲ P P′
adequate {ι} {P} {P′} E =
  obs≲ to from (λ (_ , _ , r) → blameOf q E r) (part2 q E)
  where
  q : [] ⊢ ‵ ι ⊑ ‵ ι
  q = ι⊑ι

  to : ∀ κ → P ⇓ $ κ → P′ ⇓ $ κ
  to κ (_ , _ , r) with part1 q E _ _ r ($ κ)
  to κ (_ , _ , r) | _ , _ , _ , r′ , _ , rel
      with proj₂ (proj₂ (proj₂ (proj₂ (rel 0))))
  to κ (_ , _ , r) | _ , _ , _ , r′ , _ , rel | lift (_ , refl , refl) =
    _ , _ , r′

  from : ∀ κ → P′ ⇓ $ κ → (P ⇓ $ κ) ⊎ (P ⇓ blame)
  from κ (_ , _ , r) with part3 q E _ _ r ($ κ)
  from κ (_ , _ , r) | inj₂ b = inj₂ b
  from κ (_ , _ , r) | inj₁ (_ , _ , _ , r′ , _ , rel)
      with proj₂ (proj₂ (proj₂ (proj₂ (rel 0))))
  from κ (_ , _ , r) | inj₁ (_ , _ , _ , r′ , _ , rel)
      | lift (_ , refl , refl) = inj₁ (_ , _ , r′)

⊨-≲ : ∀ {Γ : TermCtx Δ} {M M′ A} → Γ ⊨ M ⊑ M′ ⦂ A → Γ ⊢ M ≲ M′ ⦂ A
⊨-≲ h {ι} C f f′ = adequate {ι} (closed⊨ (congruence h C f f′))

⊨-≃ : ∀ {Γ : TermCtx Δ} {M M′ A}
  → Γ ⊨ M ⊑ M′ ⦂ A → Γ ⊨ M′ ⊑ M ⦂ A → Γ ⊢ M ≃ M′ ⦂ A
⊨-≃ h h′ C f f′ = ≲-both (⊨-≲ h C f f′) (⊨-≲ h′ C f′ f)

------------------------------------------------------------------------
-- Closed programs, under any binders
------------------------------------------------------------------------

noneᴵ : ∀ {ΘL ΘR} {δ₀ : Interp 0 0 ΘL ΘR} {δ : Interp Δ Δ ΘL ΘR}
  → RenI (noneᴿ {Δ}) δ₀ δ
rr≡ noneᴵ ()
rleaf noneᴵ ()

fund-closed : ∀ {w ηL ηR} {δ : Interp 0 0 (ΔL w) (ΔR w)}
  → FundI [] w ηL ηR δ
δl≡ fund-closed ()
δr≡ fund-closed ()
tagP fund-closed ()
tagO fund-closed ()
pairs (ok fund-closed) ()
onlys (ok fund-closed) ()

module _ {M M′ : Term 0} {A} (h : [] ⊨ M ⊑ M′ ⦂ A) where

  at-world : ∀ d n w (δ : Interp 0 0 (ΔL w) (ΔR w))
    → ℰ d n (reflᵖ A) w δ (renameᵗᵐ ε↪ᵗ M) (renameᵗᵐ ε↪ᵗ M′)
  at-world d n w δ =
    subst₂ (ℰ d n (reflᵖ A) w δ) (subst-id `_ (λ x → refl) _)
      (subst-id `_ (λ x → refl) _)
      (run h d n w ε↪ᵗ ε↪ᵗ δ fund-closed `_ `_ (λ ()))

  closed-⊨ : ∅⊢ M ⦂ A → ∅⊢ M′ ⦂ A → ∀ {Δ} (Γ : TermCtx Δ)
    → Γ ⊨ renameᵗᵐ ε↪ᵗ M ⊑ renameᵗᵐ ε↪ᵗ M′ ⦂ renameᵗ (toRenameᵗ ε↪ᵗ) A
  typedR (closed-⊨ t t′ Γ) =
    subst (λ Γ′ → ⟨ _ , _ , Γ′ ⟩ ⊢ _ ⦂ _) (sym (right-refl Γ))
      (∅⊢-weaken Γ t′)
    where
    right-refl : ∀ {Δ} (Γ : TermCtx Δ) → rightCtx (reflCtx Γ) ≡ Γ
    right-refl [] = refl
    right-refl (B ∷ Γ) = cong (B ∷_) (right-refl Γ)
  run (closed-⊨ t t′ {Δ} Γ) d n w ηL ηR δ f σL σR G =
    subst₂ (ℰ d n r w δ) (sym (close-closed ηL σL t))
      (sym (close-closed ηR σR t′))
      (ℰ-conv d n (reflᵖ A) r w into (at-world d n w δ₀))
    where
    r = reflᵖ (renameᵗ (toRenameᵗ (ε↪ᵗ {Δ})) A)
    δ₀ : Interp 0 0 (ΔL w) (ΔR w)
    δ₀ = closedI

    into : ∀ {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (reflᵖ A) w′ (δ₀ ↑ᴵ e) V V′ → 𝒱 d m r w′ (δ ↑ᴵ e) V V′
    into {m} w′ e {V} {V′} a =
      subst (λ q → 𝒱 d m q w′ (δ ↑ᴵ e) V V′)
        (⊑-unique (renᵖ noneᴿ (reflᵖ A)) r)
        (Iff.to (𝒱-ren d m noneᴿ (reflᵖ A) w′ noneᴵ) a)

-- closed source programs of one type related by precision
⊑ᴳ-≲ : ∀ {μ : I.ImpEnv zero} {M M′ : GTerm zero} {A} {p : μ I.⊢ A ⊑ A}
  → μ ∣ [] ⊢ᴳ M ⊑ M′ ⦂ A ⊑ A ∶ p
  → (M⊢ : zero ∣ [] ⊢ M ⦂ A) (M′⊢ : zero ∣ [] ⊢ M′ ⦂ A)
  → compileᴱ M⊢ ≲ᶜ compileᴱ M′⊢ ⦂ A
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ with elaboration-preserves-precision M⊑ M⊢ M′⊢
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ | q , C⊑ with ⊑-unique q (reflᵖ A)
⊑ᴳ-≲ {A = A} M⊑ M⊢ M′⊢ | q , C⊑ | refl = λ Γ →
  ⊨-≲ (closed-⊨ (fundamental C⊑) (compileᴱ-typing M⊢) (compileᴱ-typing M′⊢) Γ)
