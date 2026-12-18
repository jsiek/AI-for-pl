module proof.LR.F3Rows where

-- File Charter:
--   * The shapes of the cast induction's obligations
--     (`proof.LR.CastInduction`): `Below k`, the cast lemma at every
--     pair of eager casts whose sizes sum below k (the induction
--     hypothesis); `CaseAt c c′ p r`, the lemma at given casts and
--     given derivations.
--   * `F3Rows`: the two rows of the cast induction that have no Step 2
--     proof (notes/step2-design.md, Finding F3, open).  They are
--     premises of `castLemma`, of the fundamental lemma and of the
--     dynamic gradual guarantee, not postulates.  In both rows the
--     right's run is
--     `Vr ⟨ν̅β. c₁′⟩ —→ νβ:=★. Vr β ⟨c₁′⟩ —→[β₁:=★] (Vr β₁) ⟨c₁′⟩ —↠ U`
--     and the goal is the target's pair clause of the left value
--     against U; Step 1a's route related the left value to
--     `Vr ⟨c₁′[★/0]⟩`, a term Step 2's reduction never forms.
--       - `∀instOnly`: left `∀ᶜ c₁` against right `inst c₁′`, from a
--         source `∀⊑` (X left-only) to a target `∀⊑∀`;
--       - `genInstPair`: left `gen c` against right `inst c₁′`, into a
--         target `∀⊑∀`.
--     Each row is stated with the induction hypothesis below the two
--     casts' sizes, as the induction would use it.
--   * Option Q's rows that are not yet proved (Step 2, stage 1 of Q,
--     notes/step2-q-check.md): every row whose source or target
--     derivation has head `∀⊑ᴸ` (`linkRow`), and the left cast alone
--     with both bodies linked (`linkLL`).  Q's lemma L and its rows
--     are to replace them.
--   * In both rows the right's `inst` body is not `∀ᶜ` (`NotAllᶜ`):
--     that shape is empty by positions (`notAllInst`, `notAllGen`, from
--     `proof.LR.Positions.instAllOP`, `genAllOP`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Types
open import Consistency
open import CastTerms using (Value)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.EagerCast using (Eager)
open import proof.LR.CastInductionL using (LinkLL)
open import proof.Consistency using (castSize)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; eL; eR;
  σR; srcI; castˢ)
open import proof.LR.Positions using (instAllOP; genAllOP)

-- the lemma at every pair of eager casts whose sizes sum below k
Below : ℕ → Set₁
Below k = ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c → Eager c′ → castSize c + castSize c′ < k → CastCase c c′

-- the lemma at two given casts and two given derivations
CaseAt : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′
  → {Φs Φt : Corr Δ Δ′} → Φs ⊢ C ⊑ C′ → Φt ⊢ A ⊑ A′ → Set₁
CaseAt {Δ} {Δ′} {ν} {ν′} {C} {A} {C′} {A′} c c′ {Φs} {Φt} p r =
  ∀ d n w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′) Vr)

-- the head of a cast is not `∀ᶜ`
NotAllᶜ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
NotAllᶜ (id a) = ⊤
NotAllᶜ (c ↦ d) = ⊤
NotAllᶜ (∀ᶜ c) = ⊥
NotAllᶜ (c !) = ⊤
NotAllᶜ (？ c) = ⊤
NotAllᶜ ((inst c) B≢★) = ⊤
NotAllᶜ ((gen c) A≢★) = ⊤
NotAllᶜ bot-elim = ⊤
NotAllᶜ bot-intro = ⊤

-- a cast whose `∀ᶜ` shape is impossible is not `∀ᶜ`
notAllᶜ : ∀ {Δ} {μ : Env∼ Δ} {C T : Ty Δ} (c : μ ⊢ C ∼ T)
  → (∀ {D B₀} → extᵐ μ ⊢ D ∼ B₀ → C ≡ `∀ D → T ≡ `∀ B₀ → ⊥)
  → NotAllᶜ c
notAllᶜ (id a) f = tt
notAllᶜ (c ↦ d) f = tt
notAllᶜ (∀ᶜ d) f = f d refl refl
notAllᶜ (c !) f = tt
notAllᶜ (？ c) f = tt
notAllᶜ ((inst c) B≢★) f = tt
notAllᶜ ((gen c) A≢★) f = tt
notAllᶜ bot-elim f = tt
notAllᶜ bot-intro f = tt

-- in both rows the right's `inst` body does not keep its `∀`
-- (`instAllOP`, `genAllOP`)
notAllInst : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
    {C₁′ B″ : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ C₁ ∼ A₁ → (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″))
  → zero ∈ᵗ C₁ → only Φs ⊢ C₁ ⊑ `∀ C₁′ → pair Φt ⊢ A₁ ⊑ B″
  → NotAllᶜ c₁′
notAllInst c₁ c₁′ z q r₁ =
  notAllᶜ c₁′ (λ { d refl refl → instAllOP c₁ d z q r₁ })

notAllGen : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
    {B : Ty (suc Δ)} {C₁′ B″ : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → genᵐ ν ⊢ ⇑ᵗ A ∼ B → (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″))
  → zero ∈ᵗ B → Φs ⊢ A ⊑ `∀ C₁′ → pair Φt ⊢ B ⊑ B″
  → NotAllᶜ c₁′
notAllGen c c₁′ zB p r₁ =
  notAllᶜ c₁′ (λ { d refl refl → genAllOP c d zB p r₁ })

-- Finding F3's two open rows
-- a derivation whose head is `∀⊑ᴸ`
data IsLink {Δ Δ′} {Φ : Corr Δ Δ′} : ∀ {A B} → Φ ⊢ A ⊑ B → Set where
  isLink : ∀ {A B Y} {y : Φ ∋ Y rv} {a : NonVar A} {z : zero ∈ᵗ A}
    {p : link Y Φ ⊢ A ⊑ B} → IsLink (∀⊑ᴸ y a z p)

record F3Rows : Set₁ where
  field
    linkLL : LinkLL
    linkRow : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
        {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
      → Eager c → Eager c′ → Below (castSize c + castSize c′)
      → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ A′)
      → IsLink p ⊎ IsLink r → CaseAt c c′ p r
    ∀instOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C₁ A₁ : Ty (suc Δ)}
        {C₁′ B″ : Ty (suc Δ′)} (c₁ : extᵐ ν ⊢ C₁ ∼ A₁)
        ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
        (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
      → NotAllᶜ c₁′
      → Eager (∀ᶜ c₁) → Eager ((inst c₁′) B≢★)
      → Below (castSize (∀ᶜ c₁) + castSize ((inst c₁′) B≢★))
      → ∀ {Φs Φt : Corr Δ Δ′} (Cnv : NonVar C₁) (z : zero ∈ᵗ C₁)
          (q : only Φs ⊢ C₁ ⊑ `∀ C₁′) (r₁ : pair Φt ⊢ A₁ ⊑ B″)
      → CaseAt (∀ᶜ c₁) ((inst c₁′) B≢★) (∀⊑ Cnv z q) (∀⊑∀ r₁)
    genInstPair : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A : Ty Δ}
        {B : Ty (suc Δ)} {C₁′ B″ : Ty (suc Δ′)} ⦃ Bnv : NonVar B ⦄
        ⦃ z∈B : zero ∈ᵗ B ⦄ (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★)
        ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
        (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ (`∀ B″)) (B≢★ : `∀ B″ ≢ ★)
      → NotAllᶜ c₁′
      → Eager ((gen c) A≢★) → Eager ((inst c₁′) B≢★)
      → Below (castSize ((gen c) A≢★) + castSize ((inst c₁′) B≢★))
      → ∀ {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ `∀ C₁′)
          (r₁ : pair Φt ⊢ B ⊑ B″)
      → CaseAt ((gen c) A≢★) ((inst c₁′) B≢★) p (∀⊑∀ r₁)
