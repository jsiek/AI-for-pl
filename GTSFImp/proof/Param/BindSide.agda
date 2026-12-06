{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.BindSide (res : Resizing) where

-- File Charter:
--   * One-sided bind lemmas of the parametricity relation, for the
--     reveal and conceal lemmas (notes/parametricity.md, Section 6),
--     where a conversion wraps one side only.
--   * `ℰ-bindL`: a frame on the left program only.  If `M` and `M′` are
--     related, and `F` takes a left value related to a right value
--     `V′` to an expression related to `V′` itself (`ContL`), then
--     `plug F M` and `M′` are related.
--   * `ℰ-bindR`: a frame on the right program only, the mirror image
--     (`ContR`).

open import Data.Nat using (ℕ; zero; suc)
import Data.List as L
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
    Δ Δ′ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- A frame on the left
------------------------------------------------------------------------

ContL : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ
  → Interp Δ′ m n → Ty Δ′ → Frame m → Prop
ContL zero w ρ A ρ′ B F = ⊤ₚ
ContL (suc k) w ρ A ρ′ B F =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) A V V′
    → ℰ (suc k) w₁ (ρ′ ↑ᴵ e) B (plug (wkF (leL e) F) V) V′)
  ∧ ContL k ⌊ w ⌋ ρ A ρ′ B F

ContL-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {A B} {F₁ F₂ : Frame m}
  → (∀ {m₁} (p : m ≼ m₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → ContL k w ρ A ρ′ B F₁ → ContL k w ρ A ρ′ B F₂
ContL-cong zero eq c = tt
ContL-cong (suc k) eq (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl (eq (leL e) V) refl (down c w₁ e V V′ v v′ h))
  , ContL-cong k eq c₀

ContL-ρ : ∀ k {w : World k m n} {ρ ρ₁ : Interp Δ m n}
  {ρ′ ρ₁′ : Interp Δ′ m n} {A B F}
  → ρ ≡ ρ₁ → ρ′ ≡ ρ₁′ → ContL k w ρ A ρ′ B F → ContL k w ρ₁ A ρ₁′ B F
ContL-ρ k refl refl c = c

ContL-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n} {A B F}
  → ContL k w ρ A ρ′ B F
  → ContL k w₂ (ρ ↑ᴵ e) A (ρ′ ↑ᴵ e) B (wkF (leL e) F)
ContL-mono zero e c = tt
ContL-mono (suc k) e {ρ} {ρ′} {A} {B} {F} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ h →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ′))
         (sym (plug-wkF-∘ (leL e) (leL e₁) (leL (⊒-trans e₁ e)) F V))
         refl
         (down c w₁ (⊒-trans e₁ e) V V′ v v′
           (𝒱-cong (↑ᴵ-trans e₁ e ρ) refl refl h)))
  , ContL-mono k ⌊ e ⌋ᵉ c₀

ℰ-bindL : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {A B} (F : Frame m) {M : Term m} {M′ : Term n}
  → ℰ k w ρ A M M′ → ContL k w ρ A ρ′ B F
  → ℰ k w ρ′ B (plug F M) M′
ℰ-bindL zero F h c = tt
ℰ-bindL (suc k) {m} {n} {w} {ρ} {ρ′} {A} {B} F {M} {M′}
    (val , (bl , st)) (c , c₀) =
  (λ v → fst (atValue (plug-value F v)) v)
  , (λ eq → absurdₚ (plug≢blame F eq))
  , stepCase
  where
  atValue : Value M → ℰ (suc k) w ρ′ B (plug F M) M′
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ′ B (plug F M) M′
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e run
        (ℰ-cong refl (plug-wkF-refl (leL e) F M) refl
          (down c w′ e M V′ vM v′ rel))

  P : Σ ℕ (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
  P (Δ₁ , (χ′ , N′)) = ℰ k (stepW χ′ ⌊ w ⌋) (stepᴵ χ′ ρ′) B N′ M′

  stepCase : ∀ {m₁} (χ : StoreChange m m₁) (N : Term m₁)
    → plug F M —→[ χ ] N
    → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ′) B N M′
  stepCase χ N s with plug-inv F s
  stepCase χ N s | plug-val vM = snd (snd (atValue vM)) χ N s
  stepCase χ N s | plug-blame refl =
    substₚ P (det (frame-blame F) s) (blameCase (bl refl))
    where
    blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                  ∥ M′ —↠[ χs ] blame ∥
      → ℰ k ⌊ w ⌋ ρ′ B blame M′
    blameCase (n′ , (χs , ∣ run ∣)) = ℰ-blame k run
  stepCase χ N s | plug-step {χ = χ₀} {M₁ = M₁} sM =
    substₚ P (det (frame-step F sM) s)
      (ℰ-bindL k (renameFrame (embedᶜ χ₀) F) (st χ₀ M₁ sM) cont)
    where
    e₀ = stepW⊒ χ₀ ⌊ w ⌋
    cont : ContL k (stepW χ₀ ⌊ w ⌋) (stepᴵ χ₀ ρ) A (stepᴵ χ₀ ρ′) B
      (renameFrame (embedᶜ χ₀) F)
    cont =
      ContL-ρ k (stepW⊒-ρ χ₀ ⌊ w ⌋ ρ) (stepW⊒-ρ χ₀ ⌊ w ⌋ ρ′)
        (ContL-cong k
          (λ p V →
             trans (plug-wkF-∘ (leL e₀) p (≼-trans (stepLe χ₀) p) F V)
               (sym (trans
                 (cong (λ η → plug (wkF p (renameFrame η F)) V)
                   (embedᶜ-emb χ₀))
                 (plug-wkF-∘ (stepLe χ₀) p (≼-trans (stepLe χ₀) p) F V))))
          (ContL-mono k e₀ c₀))

------------------------------------------------------------------------
-- A frame on the right
------------------------------------------------------------------------

ContR : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ
  → Interp Δ′ m n → Ty Δ′ → Frame n → Prop
ContR zero w ρ A ρ′ B F′ = ⊤ₚ
ContR (suc k) w ρ A ρ′ B F′ =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) A V V′
    → ℰ (suc k) w₁ (ρ′ ↑ᴵ e) B V (plug (wkF (leR e) F′) V′))
  ∧ ContR k ⌊ w ⌋ ρ A ρ′ B F′

ContR-ρ : ∀ k {w : World k m n} {ρ ρ₁ : Interp Δ m n}
  {ρ′ ρ₁′ : Interp Δ′ m n} {A B F′}
  → ρ ≡ ρ₁ → ρ′ ≡ ρ₁′ → ContR k w ρ A ρ′ B F′ → ContR k w ρ₁ A ρ₁′ B F′
ContR-ρ k refl refl c = c

ContR-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {A B} {F₁ F₂ : Frame n}
  → (∀ {n₁} (p : n ≼ n₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → ContR k w ρ A ρ′ B F₁ → ContR k w ρ A ρ′ B F₂
ContR-cong zero eq c = tt
ContR-cong (suc k) eq (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl refl (eq (leR e) V′) (down c w₁ e V V′ v v′ h))
  , ContR-cong k eq c₀

ContR-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {ρ′ : Interp Δ′ m n} {A B F′}
  → ContR k w ρ A ρ′ B F′
  → ContR k w₂ (ρ ↑ᴵ e) A (ρ′ ↑ᴵ e) B (wkF (leR e) F′)
ContR-mono zero e c = tt
ContR-mono (suc k) e {ρ} {ρ′} {A} {B} {F′} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ h →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ′)) refl
         (sym (plug-wkF-∘ (leR e) (leR e₁) (leR (⊒-trans e₁ e)) F′ V′))
         (down c w₁ (⊒-trans e₁ e) V V′ v v′
           (𝒱-cong (↑ᴵ-trans e₁ e ρ) refl refl h)))
  , ContR-mono k ⌊ e ⌋ᵉ c₀

ℰ-bindR : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
  {ρ′ : Interp Δ′ m n} {A B} (F′ : Frame n) {M : Term m} {M′ : Term n}
  → ℰ k w ρ A M M′ → ContR k w ρ A ρ′ B F′
  → ℰ k w ρ′ B M (plug F′ M′)
ℰ-bindR zero F′ h c = tt
ℰ-bindR (suc k) {m} {n} {w} {ρ} {ρ′} {A} {B} F′ {M} {M′}
    (val , (bl , st)) (c , c₀) =
  (λ v → fst (atValue v) v)
  , (λ eq → blameCase (bl eq))
  , (λ χ N s → ℰ-bindR k F′ (st χ N s) (cont χ))
  where
  atValue : Value M → ℰ (suc k) w ρ′ B M (plug F′ M′)
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ′ B M (plug F′ M′)
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e frun (down c w′ e M V′ vM v′ rel)
      where
      frun : plug F′ M′ —↠[ χs ] plug (wkF (leR e) F′) V′
      frun = subst↠ (trans (cong (λ η → plug (renameFrame η F′) V′)
                        (embedᶜˢ-emb χs))
                      (cong (λ p → plug (wkF p F′) V′)
                        (≼-unique (stepsLe χs) (leR e))))
               (frame-↠ F′ run)
        where
        subst↠ : ∀ {X Y : Term n′} → X ≡ Y
          → plug F′ M′ —↠[ χs ] X → plug F′ M′ —↠[ χs ] Y
        subst↠ refl r = r

  blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                ∥ M′ —↠[ χs ] blame ∥
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
        ∥ plug F′ M′ —↠[ χs ] blame ∥
  blameCase (n′ , (χs , ∣ run ∣)) =
    n′ , (χs ++χ (keep ∷ []) , ∣ composeBlame (frame-↠ F′ run) ∣)
    where
    composeBlame : ∀ {F″ : Frame n′}
      → plug F′ M′ —↠[ χs ] plug F″ blame
      → plug F′ M′ —↠[ χs ++χ (keep ∷ []) ] blame
    composeBlame {F″} r =
      composeReduction r (↠-step (frame-blame F″) ↠-refl)

  cont : ∀ {m₁} (χ : StoreChange m m₁)
    → ContR k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) A (stepᴵ χ ρ′) B F′
  cont keep =
    ContR-ρ k (stepW⊒-ρ keep ⌊ w ⌋ ρ) (stepW⊒-ρ keep ⌊ w ⌋ ρ′)
      (ContR-cong k (λ p V′ → plug-wkF-∘ ≼-refl p p F′ V′)
        (ContR-mono k (stepW⊒ keep ⌊ w ⌋) c₀))
  cont (bind C) =
    ContR-ρ k (stepW⊒-ρ (bind C) ⌊ w ⌋ ρ)
      (stepW⊒-ρ (bind C) ⌊ w ⌋ ρ′)
      (ContR-cong k (λ p V′ → plug-wkF-∘ ≼-refl p p F′ V′)
        (ContR-mono k (stepW⊒ (bind C) ⌊ w ⌋) c₀))
