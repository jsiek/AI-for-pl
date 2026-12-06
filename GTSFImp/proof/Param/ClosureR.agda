{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.ClosureR (res : Resizing) where

-- File Charter:
--   * The closure lemma, right side (notes/parametricity.md, Sections 5
--     and 8): the value relation is closed under an identity wrapper on
--     the right value whose type is the right type of the relation
--     (`wrapRℰ`; for inert wrappers `wrapR𝒱`).  Mirror of
--     `proof.Param.Closure`.
--   * Right steps are free, so the induction is on the stage, then the
--     type, and no case truncates the world.  At `` `∀↑ ``/`` `∀↓ `` the
--     right allocates a name β′, the value's `∀` clause is used at β′
--     with `SealedR`, and the reveal of β′ is `revRℰ kitSR`.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Types
open import Consistency
open import Conversion
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind; wkF)
open import proof.Param.BindSide res
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.RevealSyntax res
open import proof.Param.Reveal res using (bind-ann; reveal-∀-step;
  conceal-∀-step)
open import proof.Param.RevealR res using (idStepR; 𝒱-wrapR; exts-σR;
  exts-wkR′; σL-agree; NewR; spNewR; stepNewR; SetupR-new; SealedR-kripke;
  kitSR; revRℰ)
open import proof.Param.Closure res
open import proof.LR.Frame using (Frame; plug; cast; reveal; conceal; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

mutual
  wrapRℰ : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {F : Frame n} {V : Term m} {V′ : Term n}
    → WrapF (substᵗ (σR ρ) A) F → Value V → Value V′ → 𝒱 k w ρ A V V′
    → ℰ k w ρ A V (plug F V′)
  wrapRℰ k ρ A (wf-cast eq refl-id) v v′ h =
    idStepR k ρ A (β-id v′) v v′ h
  wrapRℰ k ρ A (wf-cast eq (refl-↦ rc rd)) v v′ h =
    ℰ-val k v (v′ 《 fun 》) (wrapR𝒱 k ρ A (id-↦ eq rc rd) v v′ h)
  wrapRℰ k ρ A (wf-cast eq (refl-∀ rc)) v v′ h =
    ℰ-val k v (v′ 《 all 》) (wrapR𝒱 k ρ A (id-∀ eq rc) v v′ h)
  wrapRℰ k ρ A (wf-up eq sf-id↑) v v′ h =
    idStepR k ρ A (id-reveal v′) v v′ h
  wrapRℰ k ρ A (wf-up eq (sf-↦↑ c d)) v v′ h =
    ℰ-val k v (v′ ↑ fun) (wrapR𝒱 k ρ A (id-↦↑ eq c d) v v′ h)
  wrapRℰ k ρ A (wf-up eq (sf-∀↑ c)) v v′ h =
    ℰ-val k v (v′ ↑ all) (wrapR𝒱 k ρ A (id-∀↑ eq c) v v′ h)
  wrapRℰ k ρ A (wf-down eq sf-id↓) v v′ h =
    idStepR k ρ A (id-conceal v′) v v′ h
  wrapRℰ k ρ A (wf-down eq (sf-↦↓ c d)) v v′ h =
    ℰ-val k v (v′ ↓ fun) (wrapR𝒱 k ρ A (id-↦↓ eq c d) v v′ h)
  wrapRℰ k ρ A (wf-down eq (sf-∀↓ c)) v v′ h =
    ℰ-val k v (v′ ↓ all) (wrapR𝒱 k ρ A (id-∀↓ eq c) v v′ h)

  wrapR𝒱 : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {V : Term m} {V′ W′ : Term n}
    → IdStep (substᵗ (σR ρ) A) V′ W′ → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ A V W′
  wrapR𝒱 zero ρ A st v v′ h = tt
  wrapR𝒱 (suc k) ρ (＇ X) st v v′ h = 𝒱-wrapR (suc k) ρ X st h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-↦ () rc rd) v v′ h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-∀ () rc) v v′ h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-↦↑ () c d) v v′ h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-∀↑ () c) v v′ h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-↦↓ () c d) v v′ h
  wrapR𝒱 (suc k) ρ (‵ ι) (id-∀↓ () c) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-↦ () rc rd) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-∀ () rc) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-↦↑ () c d) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-∀↑ () c) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-↦↓ () c d) v v′ h
  wrapR𝒱 (suc k) ρ ★ (id-∀↓ () c) v v′ h
  wrapR𝒱 (suc k) ρ (A ⇒ B) st v v′ h = wrapR⇒ (suc k) ρ A B st v v′ h
  wrapR𝒱 (suc k) ρ (`∀ B) st v v′ h = wrapR∀ (suc k) ρ B st v v′ h

  wrapR⇒ : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n)
    (A B : Ty Δ) {V : Term m} {V′ W′ : Term n}
    → IdStep (substᵗ (σR ρ) (A ⇒ B)) V′ W′ → Value V → Value V′
    → 𝒱 k w ρ (A ⇒ B) V V′ → 𝒱 k w ρ (A ⇒ B) V W′
  wrapR⇒ zero ρ A B st v v′ h = tt
  wrapR⇒ (suc k) {w = w} ρ A B {V} {V′} {W′} st v v′ (h₀ , hf) =
    wrapR⇒ k ρ A B st v v′ h₀
    , up (λ {m′} {n′} w′ e X X′ u u′ hX →
        ℰ-antiR (suc k) ⊒-refl
          (↠-step (pure-step (Dec⇒.step (d e u′))) ↠-refl)
          (ℰ-cong (sym (wkᴵ-refl _)) refl refl
            (ℰ-bindR (suc k) (Dec⇒.F₂ (d e u′))
              (ℰ-bind (suc k) (app₂ (wkTm (leL e) V) (wv e))
                (app₂ (wkTm (leR e) V′) (wv′ e))
                (wrapRℰ (suc k) (ρ ↑ᴵ e) A
                  (WrapF-ty (sym (subst-wkR (leL e) (leR e) ρ A))
                    (Dec⇒.wf₁ (d e u′)))
                  u u′ hX)
                (Cont-app₂ (suc k) w′ (ρ ↑ᴵ e) (wv e) (wv′ e)
                  (mono𝒱 (suc k) e ρ (A ⇒ B) (h₀ , hf))))
              (contWrapR (suc k) (ρ ↑ᴵ e) B
                (WrapF-ty (sym (subst-wkR (leL e) (leR e) ρ B))
                  (Dec⇒.wf₂ (d e u′)))))))
    where
    wv : ∀ {m′ n′} {w′ : World (suc k) m′ n′} (e : w′ ⊒ w)
      → Value (wkTm (leL e) V)
    wv e = renameᵗᵐ-preserves-Value (emb (leL e)) v
    wv′ : ∀ {m′ n′} {w′ : World (suc k) m′ n′} (e : w′ ⊒ w)
      → Value (wkTm (leR e) V′)
    wv′ e = renameᵗᵐ-preserves-Value (emb (leR e)) v′
    d : ∀ {m′ n′} {w′ : World (suc k) m′ n′} (e : w′ ⊒ w) {X′ : Term n′}
      → Value X′ → Dec⇒ _ _ (wkTm (leR e) V′) (wkTm (leR e) W′) X′
    d e u′ = dec⇒ (IdStep-wk (leR e) st) (wv′ e) u′

  wrapR∀ : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n)
    (B : Ty (suc Δ)) {V : Term m} {V′ W′ : Term n}
    → IdStep (substᵗ (σR ρ) (`∀ B)) V′ W′ → Value V → Value V′
    → 𝒱 k w ρ (`∀ B) V V′ → 𝒱 k w ρ (`∀ B) V W′
  wrapR∀ k ρ B (id-↦ () rc rd) v v′ h
  wrapR∀ k ρ B (id-↦↑ () c d) v v′ h
  wrapR∀ k ρ B (id-↦↓ () c d) v v′ h
  wrapR∀ zero ρ B (id-∀ refl rc) v v′ h = tt
  wrapR∀ (suc k) {w = w} ρ B {V} {V′} (id-∀ {μ = μ} {c = c} refl rc)
      v v′ (h₀ , hf) =
    wrapR∀ k ρ B (id-∀ refl rc) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        ℰ-antiR (suc k) ⊒-refl
          (↠-step (pure-step (∀ᶜ-step
            (renameᵗᵐ-preserves-Value (emb (leR e)) v′)
            (trans (cong (renameᵗ (extᵗ (wkFin (leR e)))) (sym (Refl-eq rc)))
              (exts-wkR′ (leL e) (leR e) ρ B)))) ↠-refl)
          (ℰ-cong (sym (wkᴵ-refl _)) refl refl
            (ℰ-bindR (suc k) (cast _)
              (ℰ-cong refl refl
                (cong (λ C → wkTm (leR e) V′ ⦂∀ C [ T′ ])
                  (sym (exts-wkR′ (leL e) (leR e) ρ B)))
                (down hf w′ e T T′ R κ))
              (contWrapR (suc k) (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
                (wfInst e T T′ R κ)))))
    where
    wfInst : ∀ {m′ n′} {w′ : World (suc k) m′ n′} (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
      → WrapF (substᵗ (σR (ρ ↑ᴵ e ,ᴵ sem T T′ R κ)) B) (cast _)
    wfInst e T T′ R κ =
      wf-cast
        (trans (cong (_[ T′ ]ᵗ) (exts-wkR′ (leL e) q ρ B))
          (open-σR (ρ ↑ᴵ e) (sem T T′ R κ) B))
        (Refl-[] T′
          (Refl-ren {μ′ = extᵐ (renameEnv∼ (emb q) μ)}
            (extᵗ (wkFin q))
            (extᵐ-rename (wkFin q) (renameEnv∼-preserves (emb q) μ))
            rc))
      where
      q = leR e
  wrapR∀ zero ρ B (id-∀↑ refl sf) v v′ h = tt
  wrapR∀ (suc k) {w = w} ρ B {V} {V′} (id-∀↑ refl sf) v v′ (h₀ , hf) =
    wrapR∀ k ρ B (id-∀↑ refl sf) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        allocR∀ (suc k) ρ B v′ hf e T T′ R κ (reveal _)
          (wf-up refl (SealFree↑-ren (extᵗ (wkFin (leR e))) sf))
          (reveal-∀-step (renameᵗᵐ-preserves-Value (emb (leR e)) v′)
            (trans (cong (renameᵗ (extᵗ (wkFin (leR e)))) (sym (SF↑-eq sf)))
              (exts-wkR′ (leL e) (leR e) ρ B))))
  wrapR∀ zero ρ B (id-∀↓ refl sf) v v′ h = tt
  wrapR∀ (suc k) {w = w} ρ B {V} {V′} (id-∀↓ refl sf) v v′ (h₀ , hf) =
    wrapR∀ k ρ B (id-∀↓ refl sf) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ →
        allocR∀ (suc k) ρ B v′ hf e T T′ R κ (conceal _)
          (wf-down refl (SealFree↓-ren (extᵗ (wkFin (leR e))) sf))
          (conceal-∀-step (renameᵗᵐ-preserves-Value (emb (leR e)) v′)
            (trans (cong (renameᵗ (extᵗ (wkFin (leR e)))) (sym (SF↓-eq sf)))
              (exts-wkR′ (leL e) (leR e) ρ B))))

  -- the right allocates a name β′ for the type application of a value
  -- under a seal-free `∀↑`/`∀↓`; the inner conversion is the frame F
  allocR∀ : ∀ j {m n} {w : World j m n} (ρ : Interp Δ m n)
    (B : Ty (suc Δ)) {V : Term m} {V′ : Term n} → Value V′
    → resize (∀ {m′ n′} (w′ : World j m′ n′) (e : w′ ⊒ w)
        (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
        → ℰ j w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
            (wkTm (leL e) V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ])
            (wkTm (leR e) V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ]))
    → ∀ {m′ n′} {w′ : World j m′ n′} (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
      (F : Frame (suc n′))
    → WrapF (renameᵗ (extᵗ (wkFin (leR e))) (substᵗ (extsᵗ (σR ρ)) B)) F
    → ∀ {M′ : Term n′}
    → M′ —→[ bind T′ ]
        (plug F (⇑ᵗᵐ (wkTm (leR e) V′) ⦂∀ bind T′ ▷ᵇ
            renameᵗ (extᵗ (wkFin (leR e))) (substᵗ (extsᵗ (σR ρ)) B)
            [ ＇ zero ])
          ↑ 〖 zero , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B 〗)
    → ℰ j w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
        (wkTm (leL e) V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ]) M′
  allocR∀ j {w = w} ρ B {V} {V′} v′ hf {m′} {n′} {w′} e T T′ R κ F wf s =
    ℰ-antiR j ⊒-allocR (↠-step s ↠-refl)
      (ℰ-cong (stepNewR p q ρ T T′ R κ) eqL eqR
        (revRℰ kitSR j
          (SetupR-new p q ρ Em Eo refl refl (∉-step ≼-refl T′))
          (spNewR T T′ R κ) B
          (ℰ-bindR j F h₃
            (contWrapR j (Em ∷ ρ₁) B
              (WrapF-ty (sym (exts-wkR p q ρ Em refl B)) wf)))))
    where
    p = leL e
    q = leR e
    w₁ = allocR w′
    e₁ : w₁ ⊒ w
    e₁ = ⊒-trans ⊒-allocR e
    T₁′ = wkTy (≼-step ≼-refl) T′
    Em = NewR T T′ R κ
    Eo = sem T T₁′ R κ
    ρ₁ = wkᴵ p (≼-step q) ρ
    C₁ = renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ (σR ρ)) B)
    -- the value's ∀ clause at the new name
    h₃ : ℰ j w₁ (Em ∷ ρ₁) B
           (wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρ₁)) B [ T ])
           (wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρ₁)) B [ ＇ zero ])
    h₃ = down hf w₁ e₁ T (＇ zero) _ (SealedR-kripke n′ T₁′ κ)
    eqL : wkTm p V ⦂∀ substᵗ (extsᵗ (σL ρ₁)) B [ T ]
        ≡ wkTm p V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ]
    eqL = cong (λ C → wkTm p V ⦂∀ C [ T ])
            (σL-agree p (≼-step q) q {ρ} {ρ} (λ X → refl) B)
    eqR : plug F (wkTm (≼-step q) V′ ⦂∀ substᵗ (extsᵗ (σR ρ₁)) B [ ＇ zero ])
            ↑ 〖 zero , T₁′ ↑ substᵗ (σR (Em ∷ ρ₁)) B 〗
        ≡ plug F (⇑ᵗᵐ (wkTm q V′) ⦂∀ bind T′ ▷ᵇ C₁ [ ＇ zero ])
            ↑ 〖 zero , ⇑ᵗ T′ ↑ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B 〗
    eqR =
      trans
        (cong₂ (λ N C → plug F (N ⦂∀ C [ ＇ zero ])
                          ↑ 〖 zero , T₁′ ↑ substᵗ (σR (Em ∷ ρ₁)) B 〗)
          (sym (wkTm-trans q (≼-step ≼-refl) V′))
          (sym (trans (bind-ann q T′ _) (exts-wkR′ p (≼-step q) ρ B))))
        (cong₂ (λ S C → plug F (⇑ᵗᵐ (wkTm q V′) ⦂∀ bind T′ ▷ᵇ C₁ [ ＇ zero ])
                          ↑ 〖 zero , S ↑ C 〗)
          (wkTy-s T′) (exts-σR p q ρ Em refl B))

  -- the wrapper as a right frame, in every future world
  contWrapR : ∀ k {m n} {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
    {F : Frame n} → WrapF (substᵗ (σR ρ) A) F → ContR k w ρ A ρ A F
  contWrapR zero ρ A wf = tt
  contWrapR (suc k) ρ A wf =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
         wrapRℰ (suc k) (ρ ↑ᴵ e) A
           (WrapF-ty (sym (subst-wkR (leL e) (leR e) ρ A))
             (WrapF-wk (leR e) wf))
           v v′ h)
    , contWrapR k ρ A wf
