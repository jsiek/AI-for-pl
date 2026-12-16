module proof.Coercion where

-- File Charter:
--   * The embedding `⌈_⌉` of eager consistency evidence is valid in
--     every store (`⌈⌉-valid`): its seals (tags at a variable bound by
--     an `inst`) have that variable's representation `★`, and its `ν`
--     bodies are `GenSafe` (`⌈⌉-gen-safe`), because an eager `gen` body
--     does not start with `inst` (`proof.LR.EagerCast`).
--   * `⌈_⌉` commutes with renaming on the identity at a ground type.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)

open import Types
open import TyStore
open import Consistency
open import Coercion
open import proof.Consistency using (zero-not-shift; shift-star-injective)
open import proof.LR.EagerCast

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

------------------------------------------------------------------------
-- Renaming the identity at a ground type
------------------------------------------------------------------------

⌈idᵍ⌉-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {G : Ty Δ}
  → (ρ : Δ ⇒ʳ Δ′)
  → (eq : ∀ X → μ′ ‼ ρ X ≡ μ ‼ X)
  → (Gᵍ : Ground G)
  → rename⇝ {μ′ = μ′} ρ eq ⌈ idᵍ {μ = μ} Gᵍ ⌉
    ≡ ⌈ idᵍ (renameGround ρ Gᵍ) ⌉
⌈idᵍ⌉-rename ρ eq ★⇒★ = refl
⌈idᵍ⌉-rename ρ eq (‵ ι) = refl
⌈idᵍ⌉-rename ρ eq (＇ X) = refl
⌈idᵍ⌉-rename ρ eq ∀★ = refl

------------------------------------------------------------------------
-- Seal environments whose sealed variables are bound to `★`
------------------------------------------------------------------------

IsSealed : ∀ {u v} → Sealed u v → Set
IsSealed kept = ⊥
IsSealed sealed⁺ = ⊤
IsSealed sealed⁻ = ⊤

record SealOK {μ ν : Env∼ Δ} (Σ : TyStore Δ) (s : SealEnv μ ν) : Set where
  constructor sealok
  field okAt : ∀ X → IsSealed (s ‼ˢ X) → Σ ∋ X ⦂ ★
open SealOK

flip-sealed : ∀ {u v} (x : Sealed u v)
  → IsSealed (flipSealed x) → IsSealed x
flip-sealed kept ()
flip-sealed sealed⁺ tt = tt
flip-sealed sealed⁻ tt = tt

flipˢ-‼ : ∀ {μ ν : Env∼ Δ} (s : SealEnv μ ν) X
  → IsSealed (flipˢ s ‼ˢ X) → IsSealed (s ‼ˢ X)
flipˢ-‼ none X ()
flipˢ-‼ (x ∷ s) zero p = flip-sealed x p
flipˢ-‼ (x ∷ s) (suc X) p = flipˢ-‼ s X p

sealok-flip : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {s : SealEnv μ ν}
  → SealOK Σ s → SealOK Σ (flipˢ s)
sealok-flip {s = s} ok = sealok (λ X p → okAt ok X (flipˢ-‼ s X p))

sealok-keep : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {v} {s : SealEnv μ ν}
  → SealOK Σ s → SealOK (store-lift Σ) (keepˢ {v = v} s)
sealok-keep {s = none} ok = sealok (λ X ())
sealok-keep {s = x ∷ s} ok = sealok at
  where
  at : ∀ X → IsSealed ((kept ∷ (x ∷ s)) ‼ˢ X) → _ ∋ X ⦂ ★
  at zero ()
  at (suc X) p = S-lift∋ (okAt ok X p) refl

sealok-inst : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {s : SealEnv μ ν}
  → SealOK Σ s → SealOK (store-bind Σ ★) (sealed⁺ ∷ s)
sealok-inst ok = sealok at
  where
  at : ∀ X → IsSealed ((sealed⁺ ∷ _) ‼ˢ X) → _ ∋ X ⦂ ★
  at zero tt = Z∋ refl
  at (suc X) p = S-bind∋ (okAt ok X p) refl

------------------------------------------------------------------------
-- An eager `gen` body embeds as a `GenSafe` coercion
------------------------------------------------------------------------

⌈⌉-gen-safe′ : ∀ {μ ν : Env∼ (suc Δ)} {A : Ty Δ} {C B : Ty (suc Δ)}
  → (s : SealEnv μ ν)
  → (c : μ ⊢ C ∼ B)
  → C ≡ ⇑ᵗ A
  → A ≢ ★
  → zero ∈ᵗ B
  → Eager c
  → NotInst c
  → GenSafe (⌈ c ⌉ˢ s)
⌈⌉-gen-safe′ s (id a) refl A≢★ z∈B ec ni = ⊥-elim (zero-not-shift z∈B)
⌈⌉-gen-safe′ s (c ↦ d) eq A≢★ z∈B ec ni = safe-⇒
⌈⌉-gen-safe′ s (∀ᶜ c) eq A≢★ z∈B ec ni = safe-∀
⌈⌉-gen-safe′ s (c !) eq A≢★ () ec ni
⌈⌉-gen-safe′ s (？ c) eq A≢★ z∈B ec ni =
  ⊥-elim (A≢★ (shift-star-injective (sym eq)))
⌈⌉-gen-safe′ s ((inst c) B≢★) eq A≢★ z∈B ec ()
⌈⌉-gen-safe′ s ((gen_ ⦃ Bnv ⦄ ⦃ z∈C ⦄ c) C≢★) eq A≢★ z∈B
    (e-gen ec ni) ni′ =
  safe-ν (⌈⌉-gen-safe′ (keepˢ s) c refl C≢★ z∈C ec ni)
⌈⌉-gen-safe′ s bot-elim eq A≢★ (∈-all ()) ec ni
⌈⌉-gen-safe′ s bot-intro eq A≢★ (∈-all ()) ec ni

⌈⌉-gen-safe : ∀ {μ : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
  → (c : genᵐ μ ⊢ ⇑ᵗ A ∼ B)
  → A ≢ ★
  → zero ∈ᵗ B
  → Eager c
  → NotInst c
  → GenSafe ⌈ c ⌉
⌈⌉-gen-safe c A≢★ z∈B ec ni = ⌈⌉-gen-safe′ none c refl A≢★ z∈B ec ni

------------------------------------------------------------------------
-- Validity of embedded eager evidence
------------------------------------------------------------------------

mutual
  ⌈⌉ˢ-valid : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {A B}
    → (s : SealEnv μ ν)
    → SealOK Σ s
    → (c : μ ⊢ A ∼ B)
    → Eager c
    → Σ ⊢♯ ⌈ c ⌉ˢ s
  ⌈⌉ˢ-valid s ok (id a) ec = ♯-id
  ⌈⌉ˢ-valid s ok (c ↦ d) (e-↦ ec ed) =
    ♯-↦ (⌈⌉ˢ-valid (flipˢ s) (sealok-flip ok) c ec)
      (⌈⌉ˢ-valid s ok d ed)
  ⌈⌉ˢ-valid s ok (∀ᶜ c) (e-∀ ec) =
    ♯-∀ (⌈⌉ˢ-valid (keepˢ s) (sealok-keep ok) c ec)
  ⌈⌉ˢ-valid s ok (_! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ c ⦃ Ans ⦄) (e-! ec) =
    ♯-! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ ⦃ Ans ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (_! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ c ⦃ Ans ⦄) (e-! ec) =
    ♯-! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ ⦃ Ans ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (_! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ c ⦃ Ans ⦄) (e-! ec) =
    ♯-! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ ⦃ Ans ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ {X = X} eq ⦄ c ⦃ Ans ⦄) (e-! ec) =
    ♯-! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ (sealed-cross (s ‼ˢ X) eq) ⦄ ⦃ Ans ⦄
      (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᵍ {X = X} eq ⦄ c ⦃ Ans ⦄) (e-! ec) =
    tagVar-valid s ok (s ‼ˢ X) (okAt ok X) eq refl c Ans ec
  ⌈⌉ˢ-valid s ok (？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ c ⦃ Bns ⦄) (e-？ ec) =
    ♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ ⦃ Bns ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ c ⦃ Bns ⦄) (e-？ ec) =
    ♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ ⦃ Bns ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ c ⦃ Bns ⦄) (e-？ ec) =
    ♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ ⦃ Bns ⦄ (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ {X = X} eq ⦄ c ⦃ Bns ⦄) (e-？ ec) =
    ♯-？ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ (sealed-cross (s ‼ˢ X) eq) ⦄ ⦃ Bns ⦄
      (⌈⌉ˢ-valid s ok c ec)
  ⌈⌉ˢ-valid s ok (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᵍ {X = X} eq ⦄ c ⦃ Bns ⦄) (e-？ ec) =
    projVar-valid s ok (s ‼ˢ X) (okAt ok X) eq refl c Bns ec
  ⌈⌉ˢ-valid s ok ((inst c) B≢★) (e-inst ec) =
    ♯-ν̅ (⌈⌉ˢ-valid (sealed⁺ ∷ s) (sealok-inst ok) c ec)
  ⌈⌉ˢ-valid s ok ((gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c) A≢★) (e-gen ec ni) =
    ♯-ν (⌈⌉-gen-safe′ (keepˢ s) c refl A≢★ z∈B ec ni)
      (⌈⌉ˢ-valid (keepˢ s) (sealok-keep ok) c ec)
  ⌈⌉ˢ-valid s ok bot-elim ec = ♯-bot-elim
  ⌈⌉ˢ-valid s ok bot-intro ec = ♯-bot-intro

  tagVar-valid : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {A X u v}
    → (s : SealEnv μ ν)
    → SealOK Σ s
    → (x : Sealed u v)
    → (IsSealed x → Σ ∋ X ⦂ ★)
    → (eq : u ≡ X∼★)
    → (νX : ν ‼ X ≡ v)
    → (c : μ ⊢ A ∼ ＇ X)
    → (Ans : NonStar A)
    → Eager c
    → Σ ⊢♯ tagVar s x eq νX c Ans
  tagVar-valid {X = X} s ok kept okX eq νX c Ans ec =
    ♯-! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (trans νX eq) ⦄ ⦃ Ans ⦄ (⌈⌉ˢ-valid s ok c ec)
  tagVar-valid s ok sealed⁺ okX eq νX (id (＇ X)) Ans ec =
    ♯-unseal (okX tt)
  tagVar-valid s ok sealed⁺ okX eq νX (？ c) () ec
  tagVar-valid s ok sealed⁺ okX eq νX ((inst d) B≢★) Ans ec =
    ⊥-elim (ev-var-target ((inst d) B≢★) Ans nonvar-all)
  tagVar-valid s ok sealed⁻ okX () νX c Ans ec

  projVar-valid : ∀ {Σ : TyStore Δ} {μ ν : Env∼ Δ} {B X u v}
    → (s : SealEnv μ ν)
    → SealOK Σ s
    → (x : Sealed u v)
    → (IsSealed x → Σ ∋ X ⦂ ★)
    → (eq : u ≡ ★∼X)
    → (νX : ν ‼ X ≡ v)
    → (c : μ ⊢ ＇ X ∼ B)
    → (Bns : NonStar B)
    → Eager c
    → Σ ⊢♯ projVar s x eq νX c Bns
  projVar-valid {X = X} s ok kept okX eq νX c Bns ec =
    ♯-？ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ (trans νX eq) ⦄ ⦃ Bns ⦄ (⌈⌉ˢ-valid s ok c ec)
  projVar-valid s ok sealed⁻ okX eq νX (id (＇ X)) Bns ec =
    ♯-seal (okX tt)
  projVar-valid s ok sealed⁻ okX eq νX (c !) () ec
  projVar-valid s ok sealed⁻ okX eq νX ((gen d) A≢★) Bns ec =
    ⊥-elim (ev-var-source ((gen d) A≢★) Bns nonvar-all)
  projVar-valid s ok sealed⁺ okX () νX c Bns ec

⌈⌉-valid : ∀ {Σ : TyStore Δ} {μ : Env∼ Δ} {A B}
  → (c : μ ⊢ A ∼ B)
  → Eager c
  → Σ ⊢♯ ⌈ c ⌉
⌈⌉-valid c ec = ⌈⌉ˢ-valid none (sealok (λ X ())) c ec
