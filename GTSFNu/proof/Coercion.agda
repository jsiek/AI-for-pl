module proof.Coercion where

-- File Charter:
--   * The embedding `⌈_⌉` of consistency evidence into coercions
--     commutes with renaming and with the substitutions the cast
--     calculus performs (`Coercion`).
--   * Inversion of store validity (`Σ ⊢♯ c`): the body of a valid
--     evidence constructor is embedded evidence.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)

open import Data.Product using (∃-syntax; _×_; _,_)
open import Types
open import TyStore
open import Consistency
open import Coercion

private
  variable
    Δ Δ′ : TyCtx

⌈⌉-subst-right : ∀ {μ : Env∼ Δ} {A B B′ : Ty Δ}
  → (eq : B ≡ B′)
  → (c : μ ⊢ A ∼ B)
  → ⌈ subst-right-∼ eq c ⌉ ≡ subst-right-⇝ eq ⌈ c ⌉
⌈⌉-subst-right refl c = refl

⌈⌉-subst-left : ∀ {μ : Env∼ Δ} {A A′ B : Ty Δ}
  → (eq : A ≡ A′)
  → (c : μ ⊢ A ∼ B)
  → ⌈ subst-left-∼ eq c ⌉ ≡ subst-left-⇝ eq ⌈ c ⌉
⌈⌉-subst-left refl c = refl

!-≡ : ∀ {μ : Env∼ Δ} {A G} {g : Ground G} {G∼★ : μ ⊢ G ∼★}
    {c c′ : μ ⊢ A ⇝ G} {p q : NonStar A}
  → c ≡ c′
  → _! ⦃ g ⦄ ⦃ G∼★ ⦄ c ⦃ p ⦄ ≡ _! ⦃ g ⦄ ⦃ G∼★ ⦄ c′ ⦃ q ⦄
!-≡ {p = p} {q} refl rewrite nonStar-unique p q = refl

？-≡ : ∀ {μ : Env∼ Δ} {G B} {g : Ground G} {★∼G : μ ⊢★∼ G}
    {c c′ : μ ⊢ G ⇝ B} {p q : NonStar B}
  → c ≡ c′
  → ？_ ⦃ g ⦄ ⦃ ★∼G ⦄ c ⦃ p ⦄ ≡ ？_ ⦃ g ⦄ ⦃ ★∼G ⦄ c′ ⦃ q ⦄
？-≡ {p = p} {q} refl rewrite nonStar-unique p q = refl

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

⌈⌉-rename : ∀ {μ : Env∼ Δ} (μ′ : Env∼ Δ′) {A B : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X)
  → (c : μ ⊢ A ∼ B)
  → rename⇝ {μ′ = μ′} ρ eq ⌈ c ⌉ ≡ ⌈ rename∼ {μ′ = μ′} ρ eq c ⌉
⌈⌉-rename μ′ ρ eq (id ★) = refl
⌈⌉-rename μ′ ρ eq (id (‵ ι)) = refl
⌈⌉-rename μ′ ρ eq (id (＇ X)) = refl
⌈⌉-rename {μ = μ} μ′ ρ eq (c ↦ d) =
  cong₂ _↦_
    (⌈⌉-rename (flipᵐ μ′) ρ (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) c)
    (⌈⌉-rename μ′ ρ eq d)
⌈⌉-rename μ′ ρ eq (∀ᶜ c) =
  cong ∀ᶜ_ (⌈⌉-rename (extᵐ μ′) (extᵗ ρ) (extᵐ-rename ρ eq) c)
⌈⌉-rename μ′ ρ eq (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄) =
  !-≡ (⌈⌉-rename μ′ ρ eq c)
⌈⌉-rename μ′ ρ eq (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄) =
  ？-≡ (⌈⌉-rename μ′ ρ eq c)
⌈⌉-rename μ′ ρ eq (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) =
  cong (λ x → inst_ ⦃ renameNonVar (extᵗ ρ) Anv ⦄
         ⦃ rename-∈ᵗ (extᵗ ρ) z∈A ⦄ x (rename-≢★ ρ B≢★))
    (trans (cong (subst-right-⇝ (renameᵗ-shift ρ B))
             (⌈⌉-rename (instᵐ μ′) (extᵗ ρ) (instᵐ-rename ρ eq) c))
      (sym (⌈⌉-subst-right (renameᵗ-shift ρ B)
        (rename∼ {μ′ = instᵐ μ′} (extᵗ ρ) (instᵐ-rename ρ eq) c))))
⌈⌉-rename μ′ ρ eq (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) =
  cong (λ x → gen_ ⦃ renameNonVar (extᵗ ρ) Bnv ⦄
         ⦃ rename-∈ᵗ (extᵗ ρ) z∈B ⦄ x (rename-≢★ ρ A≢★))
    (trans (cong (subst-left-⇝ (renameᵗ-shift ρ A))
             (⌈⌉-rename (genᵐ μ′) (extᵗ ρ) (genᵐ-rename ρ eq) c))
      (sym (⌈⌉-subst-left (renameᵗ-shift ρ A)
        (rename∼ {μ′ = genᵐ μ′} (extᵗ ρ) (genᵐ-rename ρ eq) c))))
⌈⌉-rename μ′ ρ eq bot-elim = refl
⌈⌉-rename μ′ ρ eq bot-intro = refl

⌈⌉-renameᵐ : ∀ {μ : Env∼ Δ} {A B : Ty Δ}
  → (ρ : Δ ↪ᵗ Δ′)
  → (c : μ ⊢ A ∼ B)
  → renameᵐ⇝ ρ ⌈ c ⌉ ≡ ⌈ renameᵐᶜ ρ c ⌉
⌈⌉-renameᵐ {μ = μ} ρ c =
  ⌈⌉-rename (renameEnv∼ ρ μ) (toRenameᵗ ρ) (renameEnv∼-preserves ρ μ) c

⌈⌉-↑ : ∀ {μ : Env∼ Δ} {A B : Ty Δ}
  → (c : μ ⊢ A ∼ B)
  → ↑⇝ ⌈ c ⌉ ≡ ⌈ ↑ᶜ c ⌉
⌈⌉-↑ c = ⌈⌉-renameᵐ wk↪ᵗ c

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

open SubstEnv⇝

⌈⌉-to-star-var : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → (s : SubstEnv⇝ μ ν σ)
  → (c : μ ⊢ A ∼ ＇ X)
  → (eq : μ ‼ X ≡ X∼★)
  → (Ans : NonStar A)
  → subst-to-star-var⇝ s ⌈ c ⌉ eq Ans
    ≡ ⌈ subst-to-star-var (base s) c eq Ans ⌉
⌈⌉-to-star-var s (id (＇ X)) eq Ans = refl
⌈⌉-to-star-var s (？_ c) eq ()
⌈⌉-to-star-var s c@(inst_ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)

⌈⌉-cross-to-star-var : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {A : Ty Δ} {X}
  → (s : SubstEnv⇝ μ ν σ)
  → (c : μ ⊢ A ∼ ＇ X)
  → (eq : μ ‼ X ≡ ★∼X∼★)
  → (Ans : NonStar A)
  → subst-cross-to-star-var⇝ s ⌈ c ⌉ eq Ans
    ≡ ⌈ subst-cross-to-star-var (base s) c eq Ans ⌉
⌈⌉-cross-to-star-var s (id (＇ X)) eq Ans = refl
⌈⌉-cross-to-star-var s (？_ c) eq ()
⌈⌉-cross-to-star-var s c@(inst_ d B≢★) eq Ans =
  ⊥-elim (nonstar-nonvar-to-var-impossible c nonvar-all Ans)

⌈⌉-from-star-var : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → (s : SubstEnv⇝ μ ν σ)
  → (c : μ ⊢ ＇ X ∼ B)
  → (eq : μ ‼ X ≡ ★∼X)
  → (Bns : NonStar B)
  → subst-from-star-var⇝ s ⌈ c ⌉ eq Bns
    ≡ ⌈ subst-from-star-var (base s) c eq Bns ⌉
⌈⌉-from-star-var s (id (＇ X)) eq Bns = refl
⌈⌉-from-star-var s (_! c) eq ()
⌈⌉-from-star-var s c@(gen_ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)

⌈⌉-cross-from-star-var : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′}
    {σ : Δ ⇒ˢ Δ′} {B : Ty Δ} {X}
  → (s : SubstEnv⇝ μ ν σ)
  → (c : μ ⊢ ＇ X ∼ B)
  → (eq : μ ‼ X ≡ ★∼X∼★)
  → (Bns : NonStar B)
  → subst-cross-from-star-var⇝ s ⌈ c ⌉ eq Bns
    ≡ ⌈ subst-cross-from-star-var (base s) c eq Bns ⌉
⌈⌉-cross-from-star-var s (id (＇ X)) eq Bns = refl
⌈⌉-cross-from-star-var s (_! c) eq ()
⌈⌉-cross-from-star-var s c@(gen_ d A≢★) eq Bns =
  ⊥-elim (var-to-nonstar-nonvar-impossible c nonvar-all Bns)

⌈⌉-factor-inst : ∀ {μ : Env∼ Δ} {A : Ty (suc Δ)}
  → (c : instᵐ μ ⊢ A ∼ ★)
  → (Anv : NonVar A)
  → (z∈A : zero ∈ᵗ A)
  → factor-inst-star⇝ ⌈ c ⌉ Anv z∈A ≡ ⌈ factor-inst-star c Anv z∈A ⌉
⌈⌉-factor-inst (id ★) Anv ()
⌈⌉-factor-inst (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) Anv z∈A = refl
⌈⌉-factor-inst (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) Anv z∈A = refl
⌈⌉-factor-inst (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A =
  ⊥-elim (inst-to-var-occurs-impossible c eq Anv z∈A)
⌈⌉-factor-inst (_! ⦃ Gᵍ = ＇ zero ⦄ ⦃ G∼★ = X∼★ᶜ () ⦄ c ⦃ Ans ⦄)
    Anv z∈A
⌈⌉-factor-inst (_! ⦃ Gᵍ = ＇ suc X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A = refl
⌈⌉-factor-inst (_! ⦃ Gᵍ = ＇ suc X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄)
    Anv z∈A = refl
⌈⌉-factor-inst (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) Anv z∈A = refl
⌈⌉-factor-inst (？_ c) Anv ()
⌈⌉-factor-inst (inst_ c ★≢★) Anv z∈A = ⊥-elim (★≢★ refl)

⌈⌉-factor-gen : ∀ {μ : Env∼ Δ} {B : Ty (suc Δ)}
  → (c : genᵐ μ ⊢ ★ ∼ B)
  → (Bnv : NonVar B)
  → (z∈B : zero ∈ᵗ B)
  → factor-gen-star⇝ ⌈ c ⌉ Bnv z∈B ≡ ⌈ factor-gen-star c Bnv z∈B ⌉
⌈⌉-factor-gen (id ★) Bnv ()
⌈⌉-factor-gen (_! c ⦃ () ⦄) Bnv z∈B
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) Bnv z∈B = refl
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) Bnv z∈B = refl
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ＇ zero ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B =
  ⊥-elim (gen-from-var-occurs-impossible c eq Bnv z∈B)
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ＇ zero ⦄ ⦃ ★∼G = ★∼Xᶜ () ⦄ c ⦃ Bns ⦄)
    Bnv z∈B
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ＇ suc X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B = refl
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ＇ suc X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄)
    Bnv z∈B = refl
⌈⌉-factor-gen (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) Bnv z∈B = refl
⌈⌉-factor-gen (gen_ c ★≢★) Bnv z∈B = ⊥-elim (★≢★ refl)

⌈⌉-subst : ∀ {μ : Env∼ Δ} {ν : Env∼ Δ′} {σ : Δ ⇒ˢ Δ′} {A B : Ty Δ}
  → (s : SubstEnv⇝ μ ν σ)
  → (c : μ ⊢ A ∼ B)
  → subst⇝ s ⌈ c ⌉ ≡ ⌈ subst∼ (base s) c ⌉
⌈⌉-subst s (id ★) = refl
⌈⌉-subst s (id (‵ ι)) = refl
⌈⌉-subst s (id (＇ X)) = refl
⌈⌉-subst s (c ↦ d) = cong₂ _↦_ (⌈⌉-subst (flip⇝ s) c) (⌈⌉-subst s d)
⌈⌉-subst s (∀ᶜ c) = cong ∀ᶜ_ (⌈⌉-subst (ext⇝ s) c)
⌈⌉-subst s (_! ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Ans ⦄) = !-≡ (⌈⌉-subst s c)
⌈⌉-subst s (_! ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Ans ⦄) = !-≡ (⌈⌉-subst s c)
⌈⌉-subst s (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ eq ⦄ c ⦃ Ans ⦄) =
  ⌈⌉-to-star-var s c eq Ans
⌈⌉-subst s (_! ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ eq ⦄ c ⦃ Ans ⦄) =
  ⌈⌉-cross-to-star-var s c eq Ans
⌈⌉-subst s (_! ⦃ Gᵍ = ∀★ ⦄ c ⦃ Ans ⦄) = !-≡ (⌈⌉-subst s c)
⌈⌉-subst s (？_ ⦃ Gᵍ = ★⇒★ ⦄ c ⦃ Bns ⦄) = ？-≡ (⌈⌉-subst s c)
⌈⌉-subst s (？_ ⦃ Gᵍ = ‵ ι ⦄ c ⦃ Bns ⦄) = ？-≡ (⌈⌉-subst s c)
⌈⌉-subst s (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ eq ⦄ c ⦃ Bns ⦄) =
  ⌈⌉-from-star-var s c eq Bns
⌈⌉-subst s (？_ ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ eq ⦄ c ⦃ Bns ⦄) =
  ⌈⌉-cross-from-star-var s c eq Bns
⌈⌉-subst s (？_ ⦃ Gᵍ = ∀★ ⦄ c ⦃ Bns ⦄) = ？-≡ (⌈⌉-subst s c)
⌈⌉-subst {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    with substᵗ σ B ≟Ty ★
⌈⌉-subst {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    | no Bσ≢★ =
  cong (λ x → inst_ ⦃ substNonVar (extsᵗ σ) Anv ⦄ ⦃ subst-∈ᵗ z∈A var-∈ ⦄
         x Bσ≢★)
    (trans (cong (subst-right-⇝ (substᵗ-shift σ B)) (⌈⌉-subst (inst⇝ s) c))
      (sym (⌈⌉-subst-right (substᵗ-shift σ B)
        (subst∼ (inst-SubstEnv∼ (base s)) c))))
⌈⌉-subst {σ = σ} s (inst_ {B = B} ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★)
    | yes Bσ≡★ =
  trans
    (cong (λ x → subst-right-⇝ (sym Bσ≡★)
            (factor-inst-star⇝ x (substNonVar (extsᵗ σ) Anv)
              (subst-∈ᵗ z∈A var-∈)))
      (trans (cong (subst-right-⇝ eq′) (⌈⌉-subst (inst⇝ s) c))
        (sym (⌈⌉-subst-right eq′ d))))
    (trans (cong (subst-right-⇝ (sym Bσ≡★))
             (⌈⌉-factor-inst (subst-right-∼ eq′ d)
               (substNonVar (extsᵗ σ) Anv) (subst-∈ᵗ z∈A var-∈)))
      (sym (⌈⌉-subst-right (sym Bσ≡★) _)))
  where
  eq′ = trans (substᵗ-shift σ B) (cong (renameᵗ suc) Bσ≡★)
  d = subst∼ (inst-SubstEnv∼ (base s)) c
⌈⌉-subst {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    with substᵗ σ A ≟Ty ★
⌈⌉-subst {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    | no Aσ≢★ =
  cong (λ x → gen_ ⦃ substNonVar (extsᵗ σ) Bnv ⦄ ⦃ subst-∈ᵗ z∈B var-∈ ⦄
         x Aσ≢★)
    (trans (cong (subst-left-⇝ (substᵗ-shift σ A)) (⌈⌉-subst (gen⇝ s) c))
      (sym (⌈⌉-subst-left (substᵗ-shift σ A)
        (subst∼ (gen-SubstEnv∼ (base s)) c))))
⌈⌉-subst {σ = σ} s (gen_ {A = A} ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★)
    | yes Aσ≡★ =
  trans
    (cong (λ x → subst-left-⇝ (sym Aσ≡★)
            (factor-gen-star⇝ x (substNonVar (extsᵗ σ) Bnv)
              (subst-∈ᵗ z∈B var-∈)))
      (trans (cong (subst-left-⇝ eq′) (⌈⌉-subst (gen⇝ s) c))
        (sym (⌈⌉-subst-left eq′ d))))
    (trans (cong (subst-left-⇝ (sym Aσ≡★))
             (⌈⌉-factor-gen (subst-left-∼ eq′ d)
               (substNonVar (extsᵗ σ) Bnv) (subst-∈ᵗ z∈B var-∈)))
      (sym (⌈⌉-subst-left (sym Aσ≡★) _)))
  where
  eq′ = trans (substᵗ-shift σ A) (cong (renameᵗ suc) Aσ≡★)
  d = subst∼ (gen-SubstEnv∼ (base s)) c
⌈⌉-subst s bot-elim = refl
⌈⌉-subst s bot-intro = refl

⌈⌉-[] : ∀ {μ : Env∼ Δ} {A B : Ty (suc Δ)}
  → (c : extᵐ μ ⊢ A ∼ B)
  → (C : Ty Δ)
  → ⌈ c ⌉ [ C ]⇝ ≡ ⌈ c [ C ]ᶜ ⌉
⌈⌉-[] c C = ⌈⌉-subst (open-env⇝ C) c

⌈⌉-close-inst : ∀ {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
  → (c : instᵐ μ ⊢ A ∼ ⇑ᵗ B)
  → ⌈ c ⌉ [ ★/0 ]⇝ ≡ ⌈ c [ ★/0 ]ᶜ ⌉
⌈⌉-close-inst {B = B} c =
  trans (cong (subst-right-⇝ (shift-openᵗ B ★))
          (⌈⌉-subst close-inst-env⇝ c))
    (sym (⌈⌉-subst-right (shift-openᵗ B ★) (subst∼ close-inst-env c)))

------------------------------------------------------------------------
-- Inverting store validity
------------------------------------------------------------------------

-- the coercion is embedded evidence
Embedded : ∀ {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set
Embedded {μ = μ} {A} {B} c = ∃[ e ] (_≡_ {A = μ ⊢ A ⇝ B} c ⌈ e ⌉)

⊢♯-seal-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {X R} {m : μ ‼ X ≡ X♯}
  → Σ ⊢♯ _♯_ {μ = μ} X R ⦃ m ⦄
  → Σ ∋ X ⦂ R
⊢♯-seal-inv (♯-seal X∈) = X∈
⊢♯-seal-inv (♯-⌈⌉ (id a) ())
⊢♯-seal-inv (♯-⌈⌉ (？ e) ())
⊢♯-seal-inv (♯-⌈⌉ (inst_ e B≢★) ())

⊢♯-unseal-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {X R} {m : μ ‼ X ≡ X♯}
  → Σ ⊢♯ _♭_ {μ = μ} X R ⦃ m ⦄
  → Σ ∋ X ⦂ R
⊢♯-unseal-inv (♯-unseal X∈) = X∈
⊢♯-unseal-inv (♯-⌈⌉ (id a) ())
⊢♯-unseal-inv (♯-⌈⌉ (e !) ())
⊢♯-unseal-inv (♯-⌈⌉ (gen_ e A≢★) ())

⊢♯-↦-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A A′ B B′}
    {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
  → Σ ⊢♯ c ↦ d
  → Σ ⊢♯ c × Σ ⊢♯ d
⊢♯-↦-inv (♯-↦ c⊢ d⊢) = c⊢ , d⊢
⊢♯-↦-inv (♯-⌈⌉ (e ↦ f) refl) = ♯-⌈⌉ e refl , ♯-⌈⌉ f refl

⊢♯-∀♯-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : extᵐ μ ⊢ A ⇝ B}
  → Σ ⊢♯ ∀♯ c
  → store-lift Σ ⊢♯ c
⊢♯-∀♯-inv (♯-∀♯ c⊢) = c⊢
⊢♯-∀♯-inv (♯-⌈⌉ (∀ᶜ e) ())
⊢♯-∀♯-inv (♯-⌈⌉ (inst_ e B≢★) ())
⊢♯-∀♯-inv (♯-⌈⌉ (gen_ e A≢★) ())
⊢♯-∀♯-inv (♯-⌈⌉ bot-elim ())
⊢♯-∀♯-inv (♯-⌈⌉ bot-intro ())

⊢♯-∀-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {c : extᵐ μ ⊢ A ⇝ B}
  → Σ ⊢♯ ∀ᶜ c
  → Embedded c
⊢♯-∀-inv (♯-⌈⌉ (∀ᶜ e) refl) = e , refl
⊢♯-∀-inv (♯-⌈⌉ (inst_ e B≢★) ())
⊢♯-∀-inv (♯-⌈⌉ (gen_ e A≢★) ())
⊢♯-∀-inv (♯-⌈⌉ bot-elim ())
⊢♯-∀-inv (♯-⌈⌉ bot-intro ())

⊢♯-!-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A G}
    {g : Ground G} {G∼★ : μ ⊢ G ∼★} {c : μ ⊢ A ⇝ G} {Ans : NonStar A}
  → Σ ⊢♯ _! ⦃ g ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄
  → Embedded c
⊢♯-!-inv (♯-⌈⌉ (e !) refl) = e , refl
⊢♯-!-inv (♯-⌈⌉ (id a) ())
⊢♯-!-inv (♯-⌈⌉ (inst_ e B≢★) ())

⊢♯-？-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {G B}
    {g : Ground G} {★∼G : μ ⊢★∼ G} {c : μ ⊢ G ⇝ B} {Bns : NonStar B}
  → Σ ⊢♯ ？_ ⦃ g ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄
  → Embedded c
⊢♯-？-inv (♯-⌈⌉ (？ e) refl) = e , refl
⊢♯-？-inv (♯-⌈⌉ (id a) ())
⊢♯-？-inv (♯-⌈⌉ (gen_ e A≢★) ())

⊢♯-inst-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {Anv : NonVar A} {z∈A : zero ∈ᵗ A}
    {c : instᵐ μ ⊢ A ⇝ ⇑ᵗ B} {B≢★ : B ≢ ★}
  → Σ ⊢♯ inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★
  → Embedded c
⊢♯-inst-inv (♯-⌈⌉ (inst_ e B≢★) refl) = e , refl
⊢♯-inst-inv (♯-⌈⌉ (e !) ())
⊢♯-inst-inv (♯-⌈⌉ (∀ᶜ e) ())
⊢♯-inst-inv (♯-⌈⌉ (gen_ e A≢★) ())
⊢♯-inst-inv (♯-⌈⌉ bot-elim ())
⊢♯-inst-inv (♯-⌈⌉ bot-intro ())

⊢♯-gen-inv : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
    {Bnv : NonVar B} {z∈B : zero ∈ᵗ B}
    {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {A≢★ : A ≢ ★}
  → Σ ⊢♯ gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★
  → Embedded c
⊢♯-gen-inv (♯-⌈⌉ (gen_ e A≢★) refl) = e , refl
⊢♯-gen-inv (♯-⌈⌉ (？ e) ())
⊢♯-gen-inv (♯-⌈⌉ (∀ᶜ e) ())
⊢♯-gen-inv (♯-⌈⌉ (inst_ e B≢★) ())
⊢♯-gen-inv (♯-⌈⌉ bot-elim ())
⊢♯-gen-inv (♯-⌈⌉ bot-intro ())
