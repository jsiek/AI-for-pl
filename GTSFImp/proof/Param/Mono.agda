{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Mono (res : Resizing) where

-- File Charter:
--   * Kripke monotonicity of the parametricity value relation
--     (notes/parametricity.md, Section 6): a value pair related in a
--     world is related, weakened, in every extension (`mono𝒱`).
--   * Helpers: interpretations weaken compositionally (`↑ᴵ-trans`);
--     the shapes of values (injections, seals), pairs, reflexive casts,
--     seal-free conversions and identity wrappers are preserved by
--     weakening; transporting `𝒱` and `ℰ` along equations
--     (`𝒱-cong`, `ℰ-cong`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import Consistency
open import Conversion
open import CastTerms
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.TypeInTermSubst using (toRename-id-eq)

open Resizing.Resizing res

private
  variable
    Δ k : ℕ
    x₁ x₂ x₃ y₁ y₂ y₃ m n m′ n′ m″ n″ : ℕ

------------------------------------------------------------------------
-- Transport along equations
------------------------------------------------------------------------

substₚ : ∀ {ℓ ℓ′} {A : Set ℓ} (P : A → Prop ℓ′) {x y : A}
  → x ≡ y → P x → P y
substₚ P refl p = p

𝒱-cong : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {A V V′ X X′}
  → ρ ≡ ρ′ → V ≡ X → V′ ≡ X′
  → 𝒱 k w ρ A V V′ → 𝒱 k w ρ′ A X X′
𝒱-cong refl refl refl h = h

ℰ-cong : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {A M M′ N N′}
  → ρ ≡ ρ′ → M ≡ N → M′ ≡ N′
  → ℰ k w ρ A M M′ → ℰ k w ρ′ A N N′
ℰ-cong refl refl refl h = h

------------------------------------------------------------------------
-- Interpretations weaken compositionally
------------------------------------------------------------------------

wkEntry-trans : (p : x₁ ≼ x₂) (q : x₂ ≼ x₃) (p′ : y₁ ≼ y₂) (q′ : y₂ ≼ y₃)
  (E : Entry x₁ y₁)
  → wkEntry q q′ (wkEntry p p′ E)
    ≡ wkEntry (≼-trans p q) (≼-trans p′ q′) E
wkEntry-trans p q p′ q′ (sem T T′ R κ) =
  cong₂ (λ X Y → sem X Y R κ) (wkTy-trans p q T) (wkTy-trans p′ q′ T′)

wkᴵ-trans : (p : x₁ ≼ x₂) (q : x₂ ≼ x₃) (p′ : y₁ ≼ y₂) (q′ : y₂ ≼ y₃)
  (ρ : Interp Δ x₁ y₁)
  → wkᴵ q q′ (wkᴵ p p′ ρ) ≡ wkᴵ (≼-trans p q) (≼-trans p′ q′) ρ
wkᴵ-trans p q p′ q′ [] = refl
wkᴵ-trans p q p′ q′ (E ∷ ρ) =
  cong₂ _∷_ (wkEntry-trans p q p′ q′ E) (wkᴵ-trans p q p′ q′ ρ)

wkᴵ-≡ : (p q : x₁ ≼ x₂) (p′ q′ : y₁ ≼ y₂) (ρ : Interp Δ x₁ y₁)
  → wkᴵ p p′ ρ ≡ wkᴵ q q′ ρ
wkᴵ-≡ p q p′ q′ ρ = cong₂ (λ x y → wkᴵ x y ρ) (≼-unique p q) (≼-unique p′ q′)

↑ᴵ-trans : ∀ {E} {w″ : WorldOf E m″ n″} {w′ : WorldOf E m′ n′}
  {w : WorldOf E m n}
  (e′ : w″ ⊒ w′) (e : w′ ⊒ w) (ρ : Interp Δ m n)
  → (ρ ↑ᴵ e) ↑ᴵ e′ ≡ ρ ↑ᴵ ⊒-trans e′ e
↑ᴵ-trans e′ e ρ =
  trans (wkᴵ-trans (leL e) (leL e′) (leR e) (leR e′) ρ)
    (wkᴵ-≡ (≼-trans (leL e) (leL e′)) (leL (⊒-trans e′ e))
      (≼-trans (leR e) (leR e′)) (leR (⊒-trans e′ e)) ρ)

wkTm-∘ : (p : x₁ ≼ x₂) (q : x₂ ≼ x₃) (r : x₁ ≼ x₃) (M : Term x₁)
  → wkTm q (wkTm p M) ≡ wkTm r M
wkTm-∘ p q r M = trans (wkTm-trans p q M) (wkTm-≡ (≼-trans p q) r M)

------------------------------------------------------------------------
-- Shapes are preserved by renaming
------------------------------------------------------------------------

Refl-ren : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
  (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) {c : μ ⊢ A ∼ B}
  → Refl c → Refl (rename∼ {μ = μ} {μ′ = μ′} ρ eq c)
Refl-ren ρ eq (refl-id {a = ＇ X}) = refl-id
Refl-ren ρ eq (refl-id {a = ‵ ι}) = refl-id
Refl-ren ρ eq (refl-id {a = ★}) = refl-id
Refl-ren {μ = μ} {μ′} ρ eq (refl-↦ rc rd) =
  refl-↦ (Refl-ren {μ′ = flipᵐ μ′} ρ
    (flip-rename-env {μ = μ} {μ′ = μ′} ρ eq) rc)
    (Refl-ren {μ′ = μ′} ρ eq rd)
Refl-ren {μ′ = μ′} ρ eq (refl-∀ rc) =
  refl-∀ (Refl-ren {μ′ = extᵐ μ′} (extᵗ ρ) (extᵐ-rename ρ eq) rc)

mutual
  SealFree↑-ren : ∀ {Δ Δ′} {A B : Ty Δ} (ρ : Δ ⇒ʳ Δ′) {c : Conv↑ Δ A B}
    → SealFree↑ c → SealFree↑ (rename↑ ρ c)
  SealFree↑-ren ρ sf-id↑ = sf-id↑
  SealFree↑-ren ρ (sf-↦↑ c d) = sf-↦↑ (SealFree↓-ren ρ c) (SealFree↑-ren ρ d)
  SealFree↑-ren ρ (sf-∀↑ c) = sf-∀↑ (SealFree↑-ren (extᵗ ρ) c)

  SealFree↓-ren : ∀ {Δ Δ′} {A B : Ty Δ} (ρ : Δ ⇒ʳ Δ′) {c : Conv↓ Δ A B}
    → SealFree↓ c → SealFree↓ (rename↓ ρ c)
  SealFree↓-ren ρ sf-id↓ = sf-id↓
  SealFree↓-ren ρ (sf-↦↓ c d) = sf-↦↓ (SealFree↑-ren ρ c) (SealFree↓-ren ρ d)
  SealFree↓-ren ρ (sf-∀↓ c) = sf-∀↓ (SealFree↓-ren (extᵗ ρ) c)

IdStep-wk : (p : m ≼ m′) {T : Ty m} {V W : Term m}
  → IdStep T V W → IdStep (wkTy p T) (wkTm p V) (wkTm p W)
IdStep-wk p (id-↦ {μ = μ} refl rc rd) =
  id-↦ refl
    (Refl-ren {μ′ = flipᵐ (renameEnv∼ (emb p) μ)} (wkFin p)
      (flip-rename-env {μ = μ} {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
        (renameEnv∼-preserves (emb p) μ)) rc)
    (Refl-ren {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) rd)
IdStep-wk p (id-∀ {μ = μ} refl rc) =
  id-∀ refl
    (Refl-ren {μ′ = extᵐ (renameEnv∼ (emb p) μ)} (extᵗ (wkFin p))
      (extᵐ-rename (wkFin p) (renameEnv∼-preserves (emb p) μ)) rc)
IdStep-wk p (id-↦↑ refl c d) =
  id-↦↑ refl (SealFree↓-ren (wkFin p) c) (SealFree↑-ren (wkFin p) d)
IdStep-wk p (id-∀↑ refl c) =
  id-∀↑ refl (SealFree↑-ren (extᵗ (wkFin p)) c)
IdStep-wk p (id-↦↓ refl c d) =
  id-↦↓ refl (SealFree↑-ren (wkFin p) c) (SealFree↓-ren (wkFin p) d)
IdStep-wk p (id-∀↓ refl c) =
  id-∀↓ refl (SealFree↓-ren (extᵗ (wkFin p)) c)

Inj-wk : (p : m ≼ m′) {V : Term m} → Inj V → Inj (wkTm p V)
Inj-wk p (inj-view {μ = μ} (＇ X) g a W refl) =
  inj-view (＇ wkFin p X)
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} (‵ ι) g a W refl) =
  inj-view (‵ ι)
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} ★⇒★ g a W refl) =
  inj-view ★⇒★
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl
Inj-wk p (inj-view {μ = μ} ∀★ g a W refl) =
  inj-view ∀★
    (rename∼★ {μ′ = renameEnv∼ (emb p) μ} (wkFin p)
      (renameEnv∼-preserves (emb p) μ) g)
    (renameNonStar (wkFin p) a) (wkTm p W) refl

SealAt-wk : (p : m ≼ m′) {α : Fin m} {V : Term m}
  → (s : SealAt α V) → SealAt (wkFin p α) (wkTm p V)
SealAt-wk p (seal-view T U refl) = seal-view (wkTy p T) (wkTm p U) refl

subst₂ₚ : ∀ {ℓ ℓ′ ℓ″} {A : Set ℓ} {B : Set ℓ′} (P : A → B → Prop ℓ″)
  {x x′ : A} {y y′ : B} → x ≡ x′ → y ≡ y′ → P x y → P x′ y′
subst₂ₚ P refl refl p = p

------------------------------------------------------------------------
-- Seals, closures and variables are preserved by extension
------------------------------------------------------------------------

Sealed-wk : ∀ {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
  (e : w′ ⊒ w) {α α′ V V′}
  → Sealed w α α′ V V′
  → Sealed w′ (wkFin (leL e) α) (wkFin (leR e) α′)
      (wkTm (leL e) V) (wkTm (leR e) V′)
Sealed-wk {k = k} {w = w} {w′} e h = up (go (down h))
  where
  go : ∀ {α α′ V V′}
    → ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
        ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′))
    → ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w′ (wkFin (leL e) α)
          (wkFin (leR e) α′) r ∥
        ∧ ∃ₚ[ s ∈ SealAt (wkFin (leL e) α) (wkTm (leL e) V) ]
          ∃ₚ[ s′ ∈ SealAt (wkFin (leR e) α′) (wkTm (leR e) V′) ]
            it (proj₂ r) ⌊ w′ ⌋ (T s) (T s′) (U s) (U s′))
  go (r , (∣ pin ∣ ,
        (seal-view T₀ U₀ refl , (seal-view T₀′ U₀′ refl , rel)))) =
    r , (∣ PairIn-wk e pin ∣ ,
      (seal-view (wkTy (leL e) T₀) (wkTm (leL e) U₀) refl ,
        (seal-view (wkTy (leR e) T₀′) (wkTm (leR e) U₀′) refl ,
          ok (proj₂ r) ⌊ e ⌋ᵉ rel)))

Close-wk : ∀ {j} {w : World j m n} {w′ : World j m′ n′} (e : w′ ⊒ w)
  {R : SemRel} (κ : Kripke R) {T T′ V V′}
  → Close T T′ (R j w T T′) V V′
  → Close (wkTy (leL e) T) (wkTy (leR e) T′)
      (R j w′ (wkTy (leL e) T) (wkTy (leR e) T′))
      (wkTm (leL e) V) (wkTm (leR e) V′)
Close-wk e κ (base h) = base (κ _ e h)
Close-wk e κ (wrapL s h) = wrapL (IdStep-wk (leL e) s) (Close-wk e κ h)
Close-wk e κ (wrapR s h) = wrapR (IdStep-wk (leR e) s) (Close-wk e κ h)

var-wk : ∀ {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
  (e : w′ ⊒ w) (E : Entry m n) {V V′}
  → var k w E V V′
  → var k w′ (wkEntry (leL e) (leR e) E) (wkTm (leL e) V) (wkTm (leR e) V′)
var-wk e (sem T T′ R κ) h = Close-wk e κ h

------------------------------------------------------------------------
-- Monotonicity
------------------------------------------------------------------------

mutual
  mono𝒱 : ∀ k {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
    (ρ : Interp Δ m n) (A : Ty Δ) {V V′}
    → 𝒱 k w ρ A V V′
    → 𝒱 k w′ (ρ ↑ᴵ e) A (wkTm (leL e) V) (wkTm (leR e) V′)
  mono𝒱 zero e ρ A h = tt
  mono𝒱 (suc k) e ρ (‵ ι) (h₀ , (κ , (refl , (refl , t)))) =
    lower k e ρ (‵ ι) h₀ , (κ , (refl , (refl , t)))
  mono𝒱 (suc k) e ρ ★ (h₀ , (i , (i′ , pl))) =
    lower k e ρ ★ h₀ ,
      (Inj-wk (leL e) i , (Inj-wk (leR e) i′ , payload-wk k e i i′ pl))
  mono𝒱 (suc k) {w′ = w′} e ρ (＇ X) (h₀ , hv) =
    lower k e ρ (＇ X) h₀ ,
      substₚ (λ E → var k w′ E _ _) (sym (lookup-map X _ ρ))
        (var-wk e (lookup ρ X) hv)
  mono𝒱 (suc k) {w′ = w′} e ρ (A ⇒ B) {V} {V′} (h₀ , hf) =
    lower k e ρ (A ⇒ B) h₀ , up (λ {m″} {n″} → fun′ {m″} {n″})
    where
    fun′ : ∀ {m″ n″} (w″ : World (suc k) m″ n″) (e′ : w″ ⊒ w′)
      (W : Term m″) (W′ : Term n″) → Value W → Value W′
      → 𝒱 (suc k) w″ ((ρ ↑ᴵ e) ↑ᴵ e′) A W W′
      → ℰ (suc k) w″ ((ρ ↑ᴵ e) ↑ᴵ e′) B
          (wkTm (leL e′) (wkTm (leL e) V) · W)
          (wkTm (leR e′) (wkTm (leR e) V′) · W′)
    fun′ w″ e′ W W′ v v′ hW =
      ℰ-cong (sym (↑ᴵ-trans e′ e ρ))
        (cong (_· W) (sym (wkTm-∘ (leL e) (leL e′) (leL (⊒-trans e′ e)) V)))
        (cong (_· W′) (sym (wkTm-∘ (leR e) (leR e′) (leR (⊒-trans e′ e)) V′)))
        (down hf w″ (⊒-trans e′ e) W W′ v v′
          (𝒱-cong (↑ᴵ-trans e′ e ρ) refl refl hW))
  mono𝒱 (suc k) {w′ = w′} e ρ (`∀ B) {V} {V′} (h₀ , hf) =
    lower k e ρ (`∀ B) h₀ , up (λ {m″} {n″} → all′ {m″} {n″})
    where
    J : ∀ {m″ n″} (w″ : World (suc k) m″ n″) (T : Ty m″) (T′ : Ty n″)
      (R : SemRel) (κ : Kripke R) → Interp _ m″ n″
      → Term m″ → Term n″ → Prop
    J w″ T T′ R κ ρ′ X X′ =
      ℰ (suc k) w″ (ρ′ ,ᴵ sem T T′ R κ) B
        (X ⦂∀ substᵗ (extsᵗ (σL ρ′)) B [ T ])
        (X′ ⦂∀ substᵗ (extsᵗ (σR ρ′)) B [ T′ ])
    all′ : ∀ {m″ n″} (w″ : World (suc k) m″ n″) (e′ : w″ ⊒ w′)
      (T : Ty m″) (T′ : Ty n″) (R : SemRel) (κ : Kripke R)
      → J w″ T T′ R κ ((ρ ↑ᴵ e) ↑ᴵ e′)
          (wkTm (leL e′) (wkTm (leL e) V))
          (wkTm (leR e′) (wkTm (leR e) V′))
    all′ w″ e′ T T′ R κ =
      substₚ (λ ρ′ → J w″ T T′ R κ ρ′ _ _) (sym (↑ᴵ-trans e′ e ρ))
        (subst₂ₚ (J w″ T T′ R κ (ρ ↑ᴵ ⊒-trans e′ e))
          (sym (wkTm-∘ (leL e) (leL e′) (leL (⊒-trans e′ e)) V))
          (sym (wkTm-∘ (leR e) (leR e′) (leR (⊒-trans e′ e)) V′))
          (down hf w″ (⊒-trans e′ e) T T′ R κ))

  -- the lower stages, at the truncated worlds
  lower : ∀ k {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
    (e : w′ ⊒ w) (ρ : Interp Δ m n) (A : Ty Δ) {V V′}
    → 𝒱 k ⌊ w ⌋ ρ A V V′
    → 𝒱 k ⌊ w′ ⌋ (ρ ↑ᴵ e) A (wkTm (leL e) V) (wkTm (leR e) V′)
  lower k e ρ A h =
    mono𝒱 k ⌊ e ⌋ᵉ ρ A h

  payload-wk : ∀ k {w : World (suc k) m n} {w′ : World (suc k) m′ n′}
    (e : w′ ⊒ w) {V : Term m} {V′ : Term n} (i : Inj V) (i′ : Inj V′)
    → payload k w (Gᵍ i) (Gᵍ i′) (W i) (W i′)
    → payload k w′ (Gᵍ (Inj-wk (leL e) i)) (Gᵍ (Inj-wk (leR e) i′))
        (W (Inj-wk (leL e) i)) (W (Inj-wk (leR e) i′))
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) h = Sealed-wk e h
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (＇ X) g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) (eq , (κ , (refl , (refl , t)))) =
    eq , (κ , (refl , (refl , t)))
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view (‵ ι) g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) h = lower k e ∅ᴵ (★ ⇒ ★) h
  payload-wk k e (inj-view ★⇒★ g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view (＇ X′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view (‵ ι′) g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view ★⇒★ g′ a′ U′ refl) ()
  payload-wk k e (inj-view ∀★ g a U refl)
    (inj-view ∀★ g′ a′ U′ refl) h = lower k e ∅ᴵ (`∀ ★) h

------------------------------------------------------------------------
-- Downward closure: stage k + 1 includes stage k
------------------------------------------------------------------------

𝒱-down : ∀ {w : World (suc k) m n} {ρ : Interp Δ m n} (A : Ty Δ) {V V′}
  → 𝒱 (suc k) w ρ A V V′ → 𝒱 k ⌊ w ⌋ ρ A V V′
𝒱-down (＇ X) (h₀ , h) = h₀
𝒱-down (‵ ι) (h₀ , h) = h₀
𝒱-down ★ (h₀ , h) = h₀
𝒱-down (A ⇒ B) (h₀ , h) = h₀
𝒱-down (`∀ B) (h₀ , h) = h₀

------------------------------------------------------------------------
-- Name pairs as semantic relations
------------------------------------------------------------------------

≡-≐ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≐ z → x ≐ z
≡-≐ refl refl = refl

SealedS-kripke : ∀ ℓ ℓ′ → Kripke (SealedS ℓ ℓ′)
SealedS-kripke ℓ ℓ′ zero e h = tt
SealedS-kripke ℓ ℓ′ (suc k) e
    (α , (α′ , (l , (l′ , (refl , (refl , s)))))) =
  wkFin (leL e) α , (wkFin (leR e) α′ ,
    (≡-≐ (lvl-wk (leL e) α) l , (≡-≐ (lvl-wk (leR e) α′) l′ ,
      (refl , (refl , Sealed-wk e s)))))

-- the closure adds nothing at a type variable
Close-var : ∀ {α : Fin m} {α′ : Fin n} {P V V′}
  → Close (＇ α) (＇ α′) P V V′ → P V V′
Close-var (base h) = h
Close-var (wrapL (id-↦ () rc rd) h)
Close-var (wrapL (id-∀ () rc) h)
Close-var (wrapL (id-↦↑ () c d) h)
Close-var (wrapL (id-∀↑ () c) h)
Close-var (wrapL (id-↦↓ () c d) h)
Close-var (wrapL (id-∀↓ () c) h)
Close-var (wrapR (id-↦ () rc rd) h)
Close-var (wrapR (id-∀ () rc) h)
Close-var (wrapR (id-↦↑ () c d) h)
Close-var (wrapR (id-∀↑ () c) h)
Close-var (wrapR (id-↦↓ () c d) h)
Close-var (wrapR (id-∀↓ () c) h)
