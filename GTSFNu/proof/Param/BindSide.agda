{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.BindSide (res : Resizing) where

-- File Charter:
--   * One-sided bind lemmas (notes/idwrap-paper-check.md, Sections 6
--     and 7), for a proxy that wraps one side only: `ℰ-bind` cannot be
--     used there, since `Frame` has no empty frame.  Ported from
--     GTSFImp's `proof/Param/BindSide.agda`, at one interpretation.
--   * `ℰ-bindL`: a frame on the left program only.  If `M` and `M′` are
--     related, and `F` takes a left value related to a right value `V′`
--     to an expression related to `V′` itself (`ContL`), then `plug F M`
--     and `M′` are related.
--   * `ℰ-bindR`: a frame on the right program only, the mirror image
--     (`ContR`).
--   * `ℰ-bindG`: frames on both sides, where the continuation reads a
--     fact `G` about the left value instead of the relation at the
--     hole's type (`ContG`).  `G` holds of every value the left program
--     reaches (`Reach`).  The hole's relation only says when the right
--     program returns or blames, so it may be at another interpretation:
--     the composition theorem's `f · a` is related at the closed type B
--     and plugged into a seal at the variable Y.

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)

open import Types
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (wkF; plug-wkF-∘; plug-wkF-refl;
  stepW⊒; stepW⊒-ρ)
open import proof.Param.PlugInv
open import proof.LR.Frame using (Frame; plug; renameFrame)
open import proof.LR.FrameProps using (frame-step; frame-blame; frame-↠)
open import proof.LR.Steps using (embedᶜ; embedᶜˢ)
open import Determinism using (det)
open import proof.Reduction using (_++χ_; composeReduction)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

-- the frame's weakenings agree with its renaming along one left step
plug-step-∘ : ∀ {m₁} (χ : StoreChange m m₁) {m₂} (p : m₁ ≼ m₂)
  (F : Frame m) (V : Term m₂)
  → plug (wkF (≼-trans (stepLe χ) p) F) V
    ≡ plug (wkF p (renameFrame (embedᶜ χ) F)) V
plug-step-∘ χ p F V =
  sym (trans (cong (λ η → plug (wkF p (renameFrame η F)) V) (embedᶜ-emb χ))
    (plug-wkF-∘ (stepLe χ) p (≼-trans (stepLe χ) p) F V))

-- the right program run in a frame, to the frame weakened along the run
frameRun : ∀ {n′} (F : Frame n) {M′ : Term n} {χs : StoreChanges n n′}
  {V′ : Term n′} (q : n ≼ n′)
  → M′ —↠[ χs ] V′ → plug F M′ —↠[ χs ] plug (wkF q F) V′
frameRun F {χs = χs} {V′ = V′} q run =
  subst↠ (trans (cong (λ η → plug (renameFrame η F) V′) (embedᶜˢ-emb χs))
           (cong (λ p → plug (wkF p F) V′) (≼-unique (stepsLe χs) q)))
    (frame-↠ F run)
  where
  subst↠ : ∀ {X Y} → X ≡ Y → plug F _ —↠[ χs ] X → plug F _ —↠[ χs ] Y
  subst↠ refl r = r

------------------------------------------------------------------------
-- A frame on the left
------------------------------------------------------------------------

ContL : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ → Ty Δ
  → Frame m → Prop
ContL zero w ρ A B F = ⊤ₚ
ContL (suc k) w ρ A B F =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) A V V′
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) B (plug (wkF (leL e) F) V) V′)
  ∧ ContL k ⌊ w ⌋ ρ A B F

ContL-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {A B F}
  → ContL k w ρ A B F → ContL k w₂ (ρ ↑ᴵ e) A B (wkF (leL e) F)
ContL-mono zero e c = tt
ContL-mono (suc k) e {ρ} {A} {B} {F} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ h →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ))
         (sym (plug-wkF-∘ (leL e) (leL e₁) (leL (⊒-trans e₁ e)) F V))
         refl
         (down c w₁ (⊒-trans e₁ e) V V′ v v′
           (𝒱-cong (↑ᴵ-trans e₁ e ρ) refl refl h)))
  , ContL-mono k ⌊ e ⌋ᵉ c₀

-- frames are only read through plug
ContL-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A B}
  {F₁ F₂ : Frame m}
  → (∀ {m₁} (p : m ≼ m₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → ContL k w ρ A B F₁ → ContL k w ρ A B F₂
ContL-cong zero eq c = tt
ContL-cong (suc k) eq (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl (eq (leL e) V) refl (down c w₁ e V V′ v v′ h))
  , ContL-cong k eq c₀

ContL-ρ : ∀ k {w : World k m n} {ρ ρ₁ : Interp Δ m n} {A B F}
  → ρ ≡ ρ₁ → ContL k w ρ A B F → ContL k w ρ₁ A B F
ContL-ρ k refl c = c

ContL-step : ∀ k {m₁} {w : World k m n} {ρ : Interp Δ m n} {A B F}
  (χ : StoreChange m m₁)
  → ContL k w ρ A B F
  → ContL k (stepW χ w) (stepᴵ χ ρ) A B (renameFrame (embedᶜ χ) F)
ContL-step k {w = w} {ρ} {F = F} χ c =
  ContL-ρ k (stepW⊒-ρ χ w ρ)
    (ContL-cong k
      (λ p V → trans (plug-wkF-∘ (leL (stepW⊒ χ w)) p
                        (≼-trans (stepLe χ) p) F V)
                 (plug-step-∘ χ p F V))
      (ContL-mono k (stepW⊒ χ w) c))

ℰ-bindL : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} {A B}
  (F : Frame m) {M : Term m} {M′ : Term n}
  → ℰ k w ρ A M M′ → ContL k w ρ A B F → ℰ k w ρ B (plug F M) M′
ℰ-bindL zero F h c = tt
ℰ-bindL (suc k) {m} {n} {w} {ρ} {A} {B} F {M} {M′}
    (val , (bl , st)) (c , c₀) =
  (λ v → fst (atValue (plug-value F v)) v)
  , (λ eq → absurdₚ (plug≢blame F eq))
  , stepCase
  where
  atValue : Value M → ℰ (suc k) w ρ B (plug F M) M′
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ B (plug F M) M′
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e run
        (ℰ-cong refl (plug-wkF-refl (leL e) F M) refl
          (down c w′ e M V′ vM v′ rel))

  P : Σ ℕ (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
  P (Δ₁ , (χ′ , N′)) = ℰ k (stepW χ′ ⌊ w ⌋) (stepᴵ χ′ ρ) B N′ M′

  stepCase : ∀ {m₁} (χ : StoreChange m m₁) (N : Term m₁)
    → plug F M —→[ χ ] N → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) B N M′
  stepCase χ N s with plug-inv F s
  stepCase χ N s | plug-val vM = snd (snd (atValue vM)) χ N s
  stepCase χ N s | plug-blame refl =
    substₚ P (det (frame-blame F) s) (blameCase (bl refl))
    where
    blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                  ∥ M′ —↠[ χs ] blame ∥
      → ℰ k ⌊ w ⌋ ρ B blame M′
    blameCase (n′ , (χs , ∣ run ∣)) = ℰ-blame k run
  stepCase χ N s | plug-step {χ = χ₀} {M₁ = M₁} sM =
    substₚ P (det (frame-step F sM) s)
      (ℰ-bindL k (renameFrame (embedᶜ χ₀) F) (st χ₀ M₁ sM)
        (ContL-step k χ₀ c₀))

------------------------------------------------------------------------
-- A frame on the right
------------------------------------------------------------------------

ContR : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ → Ty Δ
  → Frame n → Prop
ContR zero w ρ A B F′ = ⊤ₚ
ContR (suc k) w ρ A B F′ =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) A V V′
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) B V (plug (wkF (leR e) F′) V′))
  ∧ ContR k ⌊ w ⌋ ρ A B F′

ContR-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {A B F′}
  → ContR k w ρ A B F′ → ContR k w₂ (ρ ↑ᴵ e) A B (wkF (leR e) F′)
ContR-mono zero e c = tt
ContR-mono (suc k) e {ρ} {A} {B} {F′} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ h →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ)) refl
         (sym (plug-wkF-∘ (leR e) (leR e₁) (leR (⊒-trans e₁ e)) F′ V′))
         (down c w₁ (⊒-trans e₁ e) V V′ v v′
           (𝒱-cong (↑ᴵ-trans e₁ e ρ) refl refl h)))
  , ContR-mono k ⌊ e ⌋ᵉ c₀

ContR-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A B}
  {F₁ F₂ : Frame n}
  → (∀ {n₁} (p : n ≼ n₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → ContR k w ρ A B F₁ → ContR k w ρ A B F₂
ContR-cong zero eq c = tt
ContR-cong (suc k) eq (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl refl (eq (leR e) V′) (down c w₁ e V V′ v v′ h))
  , ContR-cong k eq c₀

ContR-ρ : ∀ k {w : World k m n} {ρ ρ₁ : Interp Δ m n} {A B F′}
  → ρ ≡ ρ₁ → ContR k w ρ A B F′ → ContR k w ρ₁ A B F′
ContR-ρ k refl c = c

-- after a left step, the right frame is weakened by the identity
ContR-step : ∀ k {m₁} {w : World k m n} {ρ : Interp Δ m n} {A B F′}
  (χ : StoreChange m m₁)
  → ContR k w ρ A B F′ → ContR k (stepW χ w) (stepᴵ χ ρ) A B F′
ContR-step k {w = w} {ρ} {F′ = F′} χ c =
  ContR-ρ k (stepW⊒-ρ χ w ρ)
    (ContR-cong k (λ p V′ → plug-wkF-∘ (leR (stepW⊒ χ w)) p p F′ V′)
      (ContR-mono k (stepW⊒ χ w) c))

ℰ-bindR : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} {A B}
  (F′ : Frame n) {M : Term m} {M′ : Term n}
  → ℰ k w ρ A M M′ → ContR k w ρ A B F′ → ℰ k w ρ B M (plug F′ M′)
ℰ-bindR zero F′ h c = tt
ℰ-bindR (suc k) {m} {n} {w} {ρ} {A} {B} F′ {M} {M′}
    (val , (bl , st)) (c , c₀) =
  (λ v → fst (atValue v) v)
  , (λ eq → blameCase (bl eq))
  , (λ χ N s → ℰ-bindR k F′ (st χ N s) (ContR-step k χ c₀))
  where
  atValue : Value M → ℰ (suc k) w ρ B M (plug F′ M′)
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ B M (plug F′ M′)
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e (frameRun F′ (leR e) run)
        (down c w′ e M V′ vM v′ rel)

  blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                ∥ M′ —↠[ χs ] blame ∥
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
        ∥ plug F′ M′ —↠[ χs ] blame ∥
  blameCase (n′ , (χs , ∣ run ∣)) =
    n′ , (χs ++χ (keep ∷ []) , ∣ composeReduction (frame-↠ F′ run)
      (↠-step (frame-blame _) ↠-refl) ∣)

------------------------------------------------------------------------
-- Frames on both sides, reading a fact about the left value
------------------------------------------------------------------------

-- G holds of every value M reaches
Reach : (∀ {ℓ} → Term ℓ → Prop) → Term m → Prop
Reach {m} G M = ∀ {m₁} {χs : StoreChanges m m₁} {U : Term m₁}
  → M —↠[ χs ] U → Value U → G U

ContG : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ
  → (∀ {ℓ} → Term ℓ → Prop) → Frame m → Frame n → Prop
ContG zero w ρ B G F F′ = ⊤ₚ
ContG (suc k) w ρ B G F F′ =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′ → G V
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) B (plug (wkF (leL e) F) V)
        (plug (wkF (leR e) F′) V′))
  ∧ ContG k ⌊ w ⌋ ρ B G F F′

ContG-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {B} {G : ∀ {ℓ} → Term ℓ → Prop} {F F′}
  → ContG k w ρ B G F F′
  → ContG k w₂ (ρ ↑ᴵ e) B G (wkF (leL e) F) (wkF (leR e) F′)
ContG-mono zero e c = tt
ContG-mono (suc k) e {ρ} {B} {G} {F} {F′} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ g →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ))
         (sym (plug-wkF-∘ (leL e) (leL e₁) (leL (⊒-trans e₁ e)) F V))
         (sym (plug-wkF-∘ (leR e) (leR e₁) (leR (⊒-trans e₁ e)) F′ V′))
         (down c w₁ (⊒-trans e₁ e) V V′ v v′ g))
  , ContG-mono k ⌊ e ⌋ᵉ c₀

ContG-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n} {B}
  {G : ∀ {ℓ} → Term ℓ → Prop}
  {F₁ F₂ : Frame m} {F₁′ F₂′ : Frame n}
  → (∀ {m₁} (p : m ≼ m₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → (∀ {n₁} (p : n ≼ n₁) N → plug (wkF p F₁′) N ≡ plug (wkF p F₂′) N)
  → ContG k w ρ B G F₁ F₁′ → ContG k w ρ B G F₂ F₂′
ContG-cong zero eq eq′ c = tt
ContG-cong (suc k) eq eq′ (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ g →
       ℰ-cong refl (eq (leL e) V) (eq′ (leR e) V′)
         (down c w₁ e V V′ v v′ g))
  , ContG-cong k eq eq′ c₀

ContG-ρ : ∀ k {w : World k m n} {ρ ρ₁ : Interp Δ m n} {B}
  {G : ∀ {ℓ} → Term ℓ → Prop} {F F′}
  → ρ ≡ ρ₁ → ContG k w ρ B G F F′ → ContG k w ρ₁ B G F F′
ContG-ρ k refl c = c

ℰ-bindG : ∀ k {Δ₁ m n} {w : World k m n} {ρ₁ : Interp Δ₁ m n}
  {ρ : Interp Δ m n} {A B} (G : ∀ {ℓ} → Term ℓ → Prop)
  (F : Frame m) (F′ : Frame n) {M : Term m} {M′ : Term n}
  → ℰ k w ρ₁ A M M′ → Reach G M → ContG k w ρ B G F F′
  → ℰ k w ρ B (plug F M) (plug F′ M′)
ℰ-bindG zero G F F′ h g c = tt
ℰ-bindG (suc k) {m = m} {n} {w} {ρ₁} {ρ} {A} {B} G F F′ {M} {M′}
    (val , (bl , st)) g (c , c₀) =
  (λ v → fst (atValue (plug-value F v)) v)
  , (λ eq → absurdₚ (plug≢blame F eq))
  , stepCase
  where
  atValue : Value M → ℰ (suc k) w ρ B (plug F M) (plug F′ M′)
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ₁ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ B (plug F M) (plug F′ M′)
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e (frameRun F′ (leR e) run)
        (ℰ-cong refl (plug-wkF-refl (leL e) F M) refl
          (down c w′ e M V′ vM v′ (g ↠-refl vM)))

  P : Σ ℕ (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
  P (Δ′ , (χ′ , N′)) = ℰ k (stepW χ′ ⌊ w ⌋) (stepᴵ χ′ ρ) B N′ (plug F′ M′)

  stepCase : ∀ {m₁} (χ : StoreChange m m₁) (N : Term m₁)
    → plug F M —→[ χ ] N
    → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) B N (plug F′ M′)
  stepCase χ N s with plug-inv F s
  stepCase χ N s | plug-val vM = snd (snd (atValue vM)) χ N s
  stepCase χ N s | plug-blame refl =
    substₚ P (det (frame-blame F) s) (blameCase (bl refl))
    where
    blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                  ∥ M′ —↠[ χs ] blame ∥
      → ℰ k ⌊ w ⌋ ρ B blame (plug F′ M′)
    blameCase (n′ , (χs , ∣ run ∣)) =
      ℰ-blame k (composeReduction (frame-↠ F′ run)
        (↠-step (frame-blame _) ↠-refl))
  stepCase χ N s | plug-step {χ = χ₀} {M₁ = M₁} sM =
    substₚ P (det (frame-step F sM) s)
      (ℰ-bindG k G (renameFrame (embedᶜ χ₀) F) F′ (st χ₀ M₁ sM)
        (λ r v → g (↠-step sM r) v)
        (ContG-ρ k (stepW⊒-ρ χ₀ ⌊ w ⌋ ρ)
          (ContG-cong k
            (λ p V → trans (plug-wkF-∘ (leL (stepW⊒ χ₀ ⌊ w ⌋)) p
                              (≼-trans (stepLe χ₀) p) F V)
                       (plug-step-∘ χ₀ p F V))
            (λ p V → plug-wkF-∘ (leR (stepW⊒ χ₀ ⌊ w ⌋)) p p F′ V)
            (ContG-mono k (stepW⊒ χ₀ ⌊ w ⌋) c₀))))
