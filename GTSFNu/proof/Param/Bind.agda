{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Bind (res : Resizing) where

-- File Charter:
--   * The bind lemma of the parametricity relation
--     (notes/parametricity.md, Section 6): if `M` and `M′` are related
--     expressions, and the frames `F`, `F′` take related values to
--     related expressions in every future world and at every lower
--     stage (`Cont`), then `plug F M` and `plug F′ M′` are related
--     (`ℰ-bind`).
--   * `Cont` is preserved by world extension (`Cont-mono`), and only
--     reads its frames through `plug` (`Cont-cong`).

open import Data.Nat using (ℕ; zero; suc)
import Data.List as L
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)

open import Types
open import Consistency using (_↪ᵗ_; id↪ᵗ)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.PlugInv
open import proof.LR.Frame using (Frame; plug; renameFrame)
open import proof.LR.FrameProps using (plug-rename-id; plug-rename-∘;
  frame-step; frame-blame; frame-↠)
open import proof.LR.Steps using (embedᶜ; embedᶜˢ)
open import Determinism using (det)
open import proof.Reduction using (_++χ_; composeReduction)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

wkF : m ≼ m′ → Frame m → Frame m′
wkF p = renameFrame (emb p)

-- weakening a frame twice is weakening it once
plug-wkF-∘ : ∀ {a b c} (p : a ≼ b) (q : b ≼ c) (r : a ≼ c) (F : Frame a)
  (N : Term c) → plug (wkF q (wkF p F)) N ≡ plug (wkF r F) N
plug-wkF-∘ p q r F N =
  trans (plug-rename-∘ (emb q) (emb p) F N)
    (cong (λ η → plug (renameFrame η F) N)
      (trans (emb-trans p q) (cong emb (≼-unique (≼-trans p q) r))))

-- the identity weakening
plug-wkF-refl : (p : m ≼ m) (F : Frame m) (N : Term m)
  → plug (wkF p F) N ≡ plug F N
plug-wkF-refl p F N =
  trans (cong (λ q → plug (wkF q F) N) (≼-unique p ≼-refl))
    (plug-rename-id F N)

------------------------------------------------------------------------
-- Continuations
------------------------------------------------------------------------

Cont : (k : ℕ) {m n : ℕ} → World k m n → Interp Δ m n → Ty Δ → Ty Δ
  → Frame m → Frame n → Prop
Cont zero w ρ A B F F′ = ⊤ₚ
Cont (suc k) w ρ A B F F′ =
  resize (∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w)
    (V : Term m₁) (V′ : Term n₁) → Value V → Value V′
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) A V V′
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) B (plug (wkF (leL e) F) V)
        (plug (wkF (leR e) F′) V′))
  ∧ Cont k ⌊ w ⌋ ρ A B F F′

-- frames are only read through plug
Cont-cong : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A B}
  {F₁ F₂ : Frame m} {F₁′ F₂′ : Frame n}
  → (∀ {m₁} (p : m ≼ m₁) N → plug (wkF p F₁) N ≡ plug (wkF p F₂) N)
  → (∀ {n₁} (p : n ≼ n₁) N → plug (wkF p F₁′) N ≡ plug (wkF p F₂′) N)
  → Cont k w ρ A B F₁ F₁′ → Cont k w ρ A B F₂ F₂′
Cont-cong zero eq eq′ c = tt
Cont-cong (suc k) eq eq′ (c , c₀) =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl (eq (leL e) V) (eq′ (leR e) V′)
         (down c w₁ e V V′ v v′ h))
  , Cont-cong k eq eq′ c₀

Cont-ρ : ∀ k {w : World k m n} {ρ ρ′ : Interp Δ m n} {A B F F′}
  → ρ ≡ ρ′ → Cont k w ρ A B F F′ → Cont k w ρ′ A B F F′
Cont-ρ k refl c = c

Cont-mono : ∀ k {w : World k m n} {w₂ : World k m′ n′} (e : w₂ ⊒ w)
  {ρ : Interp Δ m n} {A B F F′}
  → Cont k w ρ A B F F′
  → Cont k w₂ (ρ ↑ᴵ e) A B (wkF (leL e) F) (wkF (leR e) F′)
Cont-mono zero e c = tt
Cont-mono (suc k) e {ρ} {A} {B} {F} {F′} (c , c₀) =
  up (λ {m₁} {n₁} w₁ e₁ V V′ v v′ h →
       ℰ-cong (sym (↑ᴵ-trans e₁ e ρ))
         (sym (plug-wkF-∘ (leL e) (leL e₁) (leL (⊒-trans e₁ e)) F V))
         (sym (plug-wkF-∘ (leR e) (leR e₁) (leR (⊒-trans e₁ e)) F′ V′))
         (down c w₁ (⊒-trans e₁ e) V V′ v v′
           (𝒱-cong (↑ᴵ-trans e₁ e ρ) refl refl h)))
  , Cont-mono k ⌊ e ⌋ᵉ c₀

------------------------------------------------------------------------
-- The bind lemma
------------------------------------------------------------------------

-- the left world after one left step extends the truncated world
stepW⊒ : ∀ {k m₁} (χ : StoreChange m m₁) (w : World k m n)
  → stepW χ w ⊒ w
stepW⊒ keep w = mkExt ≼-refl ≼-refl L.[] refl
stepW⊒ (bind A) w = mkExt (≼-step ≼-refl) ≼-refl L.[] refl

stepW⊒-ρ : ∀ {k m₁} (χ : StoreChange m m₁) (w : World k m n)
  (ρ : Interp Δ m n) → ρ ↑ᴵ stepW⊒ χ w ≡ stepᴵ χ ρ
stepW⊒-ρ keep w ρ = wkᴵ-refl ρ
stepW⊒-ρ (bind A) w ρ = refl

ℰ-bind : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} {A B}
  (F : Frame m) (F′ : Frame n) {M : Term m} {M′ : Term n}
  → ℰ k w ρ A M M′ → Cont k w ρ A B F F′
  → ℰ k w ρ B (plug F M) (plug F′ M′)
ℰ-bind zero F F′ h c = tt
ℰ-bind (suc k) {m} {n} {w} {ρ} {A} {B} F F′ {M} {M′}
    (val , (bl , st)) (c , c₀) =
  (λ v → fst (atValue (plug-value F v)) v)
  , (λ eq → absurdₚ (plug≢blame F eq))
  , stepCase
  where
  -- M is a value: run the right side to a value and continue
  atValue : Value M → ℰ (suc k) w ρ B (plug F M) (plug F′ M′)
  atValue vM = go (down (val vM))
    where
    go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ] ∃ₚ[ V′ ∈ Term n′ ]
         ∃ₚ[ w′ ∈ World (suc k) m n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
          (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
      → ℰ (suc k) w ρ B (plug F M) (plug F′ M′)
    go (n′ , (χs , (V′ , (w′ , (e , (∣ run ∣ , (∣ v′ ∣ , rel))))))) =
      ℰ-antiR (suc k) e frun
        (ℰ-cong refl (plug-wkF-refl (leL e) F M) refl
          (down c w′ e M V′ vM v′ rel))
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

  stepCase : ∀ {m₁} (χ : StoreChange m m₁) (N : Term m₁)
    → plug F M —→[ χ ] N
    → ℰ k (stepW χ ⌊ w ⌋) (stepᴵ χ ρ) B N (plug F′ M′)
  stepCase χ N s with plug-inv F s
  stepCase χ N s | plug-val vM = snd (snd (atValue vM)) χ N s
  stepCase χ N s | plug-blame refl =
    substₚ P (det (frame-blame F) s) (blameCase (bl refl))
    where
    P : Σ ℕ (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
    P (Δ′ , (χ′ , N′)) =
      ℰ k (stepW χ′ ⌊ w ⌋) (stepᴵ χ′ ρ) B N′ (plug F′ M′)
    blameCase : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n′ ]
                  ∥ M′ —↠[ χs ] blame ∥
      → ℰ k ⌊ w ⌋ ρ B blame (plug F′ M′)
    blameCase (n′ , (χs , ∣ run ∣)) =
      ℰ-blame k (composeBlame (frame-↠ F′ run))
      where
      composeBlame : ∀ {F″ : Frame n′}
        → plug F′ M′ —↠[ χs ] plug F″ blame
        → plug F′ M′ —↠[ χs ++χ (keep ∷ []) ] blame
      composeBlame {F″} r =
        composeReduction r (↠-step (frame-blame F″) ↠-refl)
  stepCase χ N s | plug-step {χ = χ₀} {M₁ = M₁} sM =
    substₚ P (det (frame-step F sM) s)
      (ℰ-bind k (renameFrame (embedᶜ χ₀) F) F′ (st χ₀ M₁ sM) cont)
    where
    P : Σ ℕ (λ Δ′ → StoreChange m Δ′ × Term Δ′) → Prop
    P (Δ′ , (χ′ , N′)) =
      ℰ k (stepW χ′ ⌊ w ⌋) (stepᴵ χ′ ρ) B N′ (plug F′ M′)
    cont : Cont k (stepW χ₀ ⌊ w ⌋) (stepᴵ χ₀ ρ) A B
      (renameFrame (embedᶜ χ₀) F) F′
    cont =
      Cont-ρ k (stepW⊒-ρ χ₀ ⌊ w ⌋ ρ)
        (Cont-cong k
          (λ p V →
             trans (plug-wkF-∘ (leL e₀) p (≼-trans (stepLe χ₀) p) F V)
               (sym (trans
                 (cong (λ η → plug (wkF p (renameFrame η F)) V)
                   (embedᶜ-emb χ₀))
                 (plug-wkF-∘ (stepLe χ₀) p (≼-trans (stepLe χ₀) p) F V))))
          (λ p V → plug-wkF-∘ (leR e₀) p p F′ V)
          (Cont-mono k e₀ c₀))
      where
      e₀ = stepW⊒ χ₀ ⌊ w ⌋
