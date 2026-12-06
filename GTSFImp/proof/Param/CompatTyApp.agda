{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatTyApp (res : Resizing) where

-- File Charter:
--   * The compatibility lemma for type application
--     (notes/parametricity.md, Section 6):
--     `compat-• : Sem Γ L (`∀ C) → Sem Γ (L ⦂∀ C [ A ]) (C [ A ]ᵗ)`.
--   * By the bind lemma at the frame `tyApp`; the value's `∀` clause is
--     used in its own world at the types of A and the relation
--     `RA ρ A` (𝒱⟦A⟧ρ), then compositionality (`ℰ-comp`) reads the body
--     at C [ A ].

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import Consistency using (_↪ᵗ_; keep; toRenameᵗ)
open import CastTerms
open import TermCtx using (TermCtx)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res
open import proof.Param.Compat res
open import proof.Param.RevealSyntax res using (subst-wkL; subst-wkR)
open import proof.Param.Reveal res using (exts-wkL′)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.Param.Comp res using (RA; RA-kripke; EA; ℰ-comp)
open import proof.LR.Frame using (Frame; plug; tyApp)
open import proof.LR.Semantic using (close)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.TermRename using (renameᵗᵐ-id)

open Resizing.Resizing res

private
  variable
    Δ m n : ℕ

------------------------------------------------------------------------
-- Name pairs read as renamings
------------------------------------------------------------------------

substᴺL : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (A : Ty Δ)
  → substᵗ (σL (ρᴺ ηL ηR)) A ≡ renameᵗ (toRenameᵗ ηL) A
substᴺL ηL ηR A =
  trans (substᵗ-cong A (λ X → cong entryL (lookup∘tabulate _ X)))
    (subst-varᵗ (toRenameᵗ ηL) A)

substᴺR : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (A : Ty Δ)
  → substᵗ (σR (ρᴺ ηL ηR)) A ≡ renameᵗ (toRenameᵗ ηR) A
substᴺR ηL ηR A =
  trans (substᵗ-cong A (λ X → cong entryR (lookup∘tabulate _ X)))
    (subst-varᵗ (toRenameᵗ ηR) A)

extsᴺL : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (C : Ty (suc Δ))
  → substᵗ (extsᵗ (σL (ρᴺ ηL ηR))) C ≡ renameᵗ (toRenameᵗ (keep ηL)) C
extsᴺL ηL ηR C =
  trans (substᵗ-cong C pt) (subst-varᵗ (toRenameᵗ (keep ηL)) C)
  where
  pt : ∀ X → extsᵗ (σL (ρᴺ ηL ηR)) X ≡ ＇ toRenameᵗ (keep ηL) X
  pt zero = refl
  pt (suc X) = cong (λ E → renameᵗ suc (entryL E)) (lookup∘tabulate _ X)

extsᴺR : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) (C : Ty (suc Δ))
  → substᵗ (extsᵗ (σR (ρᴺ ηL ηR))) C ≡ renameᵗ (toRenameᵗ (keep ηR)) C
extsᴺR ηL ηR C =
  trans (substᵗ-cong C pt) (subst-varᵗ (toRenameᵗ (keep ηR)) C)
  where
  pt : ∀ X → extsᵗ (σR (ρᴺ ηL ηR)) X ≡ ＇ toRenameᵗ (keep ηR) X
  pt zero = refl
  pt (suc X) = cong (λ E → renameᵗ suc (entryR E)) (lookup∘tabulate _ X)

keepExt : ∀ {m′} (p : m ≼ m′) (C : Ty (suc m))
  → renameᵗ (extᵗ (wkFin p)) C ≡ renameᵗ (toRenameᵗ (keep (emb p))) C
keepExt p C = renameᵗ-cong C pt
  where
  pt : ∀ X → extᵗ (wkFin p) X ≡ toRenameᵗ (keep (emb p)) X
  pt zero = refl
  pt (suc X) = refl

------------------------------------------------------------------------
-- Type application
------------------------------------------------------------------------

-- a value's ∀ clause in its own world
∀-self : ∀ k {m n} {w : World (suc k) m n} {ρ : Interp Δ m n}
  {C : Ty (suc Δ)} {V : Term m} {V′ : Term n}
  → 𝒱 (suc k) w ρ (`∀ C) V V′
  → (T : Ty m) (T′ : Ty n) (R : SemRel) (κ : Kripke R)
  → ℰ (suc k) w (ρ ,ᴵ sem T T′ R κ) C
      (V ⦂∀ substᵗ (extsᵗ (σL ρ)) C [ T ])
      (V′ ⦂∀ substᵗ (extsᵗ (σR ρ)) C [ T′ ])
∀-self k {w = w} {ρ} {C} {V} {V′} h T T′ R κ =
  substₚ (λ ρ₀ → J ρ₀ V V′) (wkᴵ-refl ρ)
    (subst₂ₚ (J (ρ ↑ᴵ ⊒-refl {w = w})) (renameᵗᵐ-id V) (renameᵗᵐ-id V′)
      (down (snd h) w ⊒-refl T T′ R κ))
  where
  J : Interp _ _ _ → Term _ → Term _ → Prop
  J ρ₀ X X′ =
    ℰ (suc k) w (ρ₀ ,ᴵ sem T T′ R κ) C
      (X ⦂∀ substᵗ (extsᵗ (σL ρ₀)) C [ T ])
      (X′ ⦂∀ substᵗ (extsᵗ (σR ρ₀)) C [ T′ ])

Cont-• : ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  (C : Ty (suc Δ)) (A : Ty Δ)
  → Cont k w (ρᴺ ηL ηR) (`∀ C) (C [ A ]ᵗ)
      (tyApp (renameᵗ (toRenameᵗ (keep ηL)) C) (renameᵗ (toRenameᵗ ηL) A))
      (tyApp (renameᵗ (toRenameᵗ (keep ηR)) C) (renameᵗ (toRenameᵗ ηR) A))
Cont-• zero w ηL ηR C A = tt
Cont-• (suc k) w ηL ηR C A =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
       ℰ-cong refl
         (cong₂ (λ X Y → V ⦂∀ X [ Y ]) (eqCL e) (eqAL e))
         (cong₂ (λ X Y → V′ ⦂∀ X [ Y ]) (eqCR e) (eqAR e))
         (ℰ-comp (suc k) (ρ ↑ᴵ e) A C
           (∀-self k h _ _ (RA (ρ ↑ᴵ e) A) (RA-kripke (ρ ↑ᴵ e) A))))
  , Cont-• k ⌊ w ⌋ ηL ηR C A
  where
  ρ = ρᴺ ηL ηR
  eqAL : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (σL (ρ ↑ᴵ e)) A
      ≡ renameᵗ (toRenameᵗ (emb (leL e))) (renameᵗ (toRenameᵗ ηL) A)
  eqAL e = trans (subst-wkL (leL e) (leR e) ρ A)
    (cong (wkTy (leL e)) (substᴺL ηL ηR A))
  eqAR : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (σR (ρ ↑ᴵ e)) A
      ≡ renameᵗ (toRenameᵗ (emb (leR e))) (renameᵗ (toRenameᵗ ηR) A)
  eqAR e = trans (subst-wkR (leL e) (leR e) ρ A)
    (cong (wkTy (leR e)) (substᴺR ηL ηR A))
  eqCL : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) C
      ≡ renameᵗ (toRenameᵗ (keep (emb (leL e))))
          (renameᵗ (toRenameᵗ (keep ηL)) C)
  eqCL e = trans (sym (exts-wkL′ (leL e) (leR e) ρ C))
    (trans (cong (renameᵗ (extᵗ (wkFin (leL e)))) (extsᴺL ηL ηR C))
      (keepExt (leL e) _))
  eqCR : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) C
      ≡ renameᵗ (toRenameᵗ (keep (emb (leR e))))
          (renameᵗ (toRenameᵗ (keep ηR)) C)
  eqCR e = trans (sym (exts-wkR′ (leL e) (leR e) ρ C))
    (trans (cong (renameᵗ (extᵗ (wkFin (leR e)))) (extsᴺR ηL ηR C))
      (keepExt (leR e) _))

compat-• : ∀ {Γ : TermCtx Δ} {L C A} → Sem Γ L (`∀ C)
  → Sem Γ (L ⦂∀ C [ A ]) (C [ A ]ᵗ)
compat-• {C = C} {A} sL k w ηL ηR γ γ′ pr g =
  ℰ-bind k _ _ (sL k w ηL ηR γ γ′ pr g) (Cont-• k w ηL ηR C A)
