{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatRT (res : Resizing) where

-- File Charter:
--   * Semantic typing over a runtime store (notes/merged-relation.md,
--     Section 17): `SemΣ Σ Γ M A` is `Sem` (`proof.Param.Compat`) with
--     the store's bound names paired with their bindings (`Bound`).
--   * The compatibility lemmas for `SemΣ`, rule by rule, with `Bound`
--     carried along (`Bound-wk`, `Bound-⌊⌋`, and `Bound-lift` under a
--     `Λ`); the conversions are the conversion lemma
--     (`proof.Param.ConvRT`).  The source-shaped case (`Sem`, a store
--     of lifts) is their instance with `Bound-lifts`
--     (`proof.Param.Fundamental.fundamental`).
--   * `𝒱Σ-ƛ`, `𝒱Σ-Λ`: the value forms at `λ` and `Λ`, in the given
--     world.

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
import Data.Product as P
open import Data.List using (List; _∷_)
open import Data.Vec using (Vec; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Types
open import TyStore using (TyStore; store-lift)
open import Primitives
open import Conversion using (Conv↑; Conv↓; _⊢↑_; _⊢↓_; 〖_,_↑_〗)
open import Consistency using (_↪ᵗ_; keep; toRenameᵗ; Env∼; _⊢_∼_;
  renameEnv∼-preserves)
open import CastTerms hiding (subst)
open import Reduction
open import TermCtx using (TermCtx; _∋_⦂_; Z; S; ⇑ᶜ)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res
open import proof.Param.Pairs res
open import proof.Param.Compat res
open import proof.Param.Ren res using (𝒱-ren; mkPt)
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk;
  wkTy-s)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.Param.CompatTyAbs res using (P1; ∋-ren; ρᴺ-keep;
  annBody; annBodyR)
open import proof.Param.CompatTyApp res using (Cont-•)
open import proof.Param.CompatCast res using (readsᴺ)
open import proof.Param.CastVar res using (castCont)
open import proof.Param.CastFun res using (Cont-≅)
open import proof.Param.CastLemma res using (cast-lemma)
open import proof.Param.Bound res
open import proof.Param.ConvRT res using (contConv↑; contConv↓)
open import proof.LR.Frame using (Frame; plug; app₁; app₂; prim₁; prim₂;
  reveal; conceal; cast)
open import proof.LR.Semantic using (close)
open import proof.LR.CompatSubst using (close-ren; close-β; close-Λ; _•ᵗ_)
open import proof.LR.CastSubst using (≅-sym; subst-ren)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (subst-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

------------------------------------------------------------------------
-- Semantic typing over a store
------------------------------------------------------------------------

SemΣ : TyStore Δ → TermCtx Δ → Term Δ → Ty Δ → Prop₁
SemΣ {Δ} Σ Γ M A = ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m)
  (ηR : Δ ↪ᵗ n) (γ : Subst m) (γ′ : Subst n)
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → ℰ k w (ρᴺ ηL ηR) A (close ηL γ M) (close ηR γ′ M)

------------------------------------------------------------------------
-- Variables, constants, blame, casts, type application
------------------------------------------------------------------------

compatΣ-var : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {x A} → Γ ∋ x ⦂ A
  → SemΣ Σ Γ (` x) A
compatΣ-var x∈ k w ηL ηR γ γ′ pr bd g with g x∈
compatΣ-var x∈ k w ηL ηR γ γ′ pr bd g | (∣ v ∣ , ∣ v′ ∣) , h =
  ℰ-val k v v′ h

compatΣ-$ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} κ → SemΣ Σ Γ ($ κ) (constTy κ)
compatΣ-$ κ k w ηL ηR γ γ′ pr bd g =
  ℰ-val k ($ κ) ($ κ) (𝒱-const k w _ κ)

compatΣ-blame : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A} → SemΣ Σ Γ blame A
compatΣ-blame k w ηL ηR γ γ′ pr bd g = ℰ-blame k ↠-refl

compatΣ-• : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {L C A}
  → SemΣ Σ Γ L (`∀ C) → SemΣ Σ Γ (L ⦂∀ C [ A ]) (C [ A ]ᵗ)
compatΣ-• {C = C} {A} sL k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k _ _ (sL k w ηL ηR γ γ′ pr bd g) (Cont-• k w ηL ηR C A)

compatΣ-⟨⟩ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {μ : Env∼ Δ}
  → SemΣ Σ Γ M A → (c : μ ⊢ A ∼ B) → SemΣ Σ Γ (M ⟨ c ⟩) B
compatΣ-⟨⟩ {μ = μ} sM c k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k (cast _) (cast _) (sM k w ηL ηR γ γ′ pr bd g)
    (Cont-≅ (≅-sym (subst-ren (toRenameᵗ ηL) (renameEnv∼-preserves ηL μ) c))
      (≅-sym (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR μ) c))
      (castCont c (cast-lemma c) k (readsᴺ pr)))

------------------------------------------------------------------------
-- Conversions
------------------------------------------------------------------------

compatΣ-↑ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {c : Conv↑ Δ A B}
  → Σ ⊢↑ c → SemΣ Σ Γ M A → SemΣ Σ Γ (M ↑ c) B
compatΣ-↑ d sM k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k (reveal _) (reveal _) (sM k w ηL ηR γ γ′ pr bd g)
    (contConv↑ k d bd)

compatΣ-↓ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {c : Conv↓ Δ A B}
  → Σ ⊢↓ c → SemΣ Σ Γ M A → SemΣ Σ Γ (M ↓ c) B
compatΣ-↓ d sM k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k (conceal _) (conceal _) (sM k w ηL ηR γ γ′ pr bd g)
    (contConv↓ k d bd)

------------------------------------------------------------------------
-- λ
------------------------------------------------------------------------

𝒱Σ-ƛ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A B N} → SemΣ Σ (A ∷ Γ) N B
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) (A ⇒ B) (close ηL γ (ƛ N)) (close ηR γ′ (ƛ N))
𝒱Σ-ƛ sN zero w ηL ηR γ γ′ pr bd g = tt
𝒱Σ-ƛ {Σ = Σ} {Γ = Γ} {A = A} {B} {N} sN (suc k) w ηL ηR γ γ′ pr bd g =
  𝒱Σ-ƛ {Σ = Σ} {Γ = Γ} {A = A} {B} {N} sN k ⌊ w ⌋ ηL ηR γ γ′
    (Paired-⌊⌋ pr) (Bound-⌊⌋ bd) (𝒢-down g)
  , up (λ {m′} {n′} → fun′ {m′} {n′})
  where
  fun′ : ∀ {m′ n′} (w₁ : World (suc k) m′ n′) (e : w₁ ⊒ w)
    (W : Term m′) (W′ : Term n′) → Value W → Value W′
    → 𝒱 (suc k) w₁ (ρᴺ ηL ηR ↑ᴵ e) A W W′
    → ℰ (suc k) w₁ (ρᴺ ηL ηR ↑ᴵ e) B
        (wkTm (leL e) (close ηL γ (ƛ N)) · W)
        (wkTm (leR e) (close ηR γ′ (ƛ N)) · W′)
  fun′ w₁ e W W′ v v′ hW =
    ℰ-antiL k (pure-step (β v))
      (ℰ-antiR k ⊒-refl (↠-step (pure-step (β v′)) ↠-refl)
        (ℰ-cong
          (trans (sym (ρᴺ-↑ e ηL ηR)) (sym (wkᴵ-refl _)))
          (sym (close-β (emb (leL e)) ηL γ N W))
          (sym (close-β (emb (leR e)) ηR γ′ N W′))
          (sN k ⌊ w₁ ⌋ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
            (W •ᵗ (λ x → wkTm (leL e) (γ x)))
            (W′ •ᵗ (λ x → wkTm (leR e) (γ′ x)))
            (Paired-⌊⌋ (Paired-wk e pr)) (Bound-⌊⌋ (Bound-wk e bd))
            (extend𝒢 e ηL ηR g v v′ hW))))

compatΣ-ƛ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A B N}
  → SemΣ Σ (A ∷ Γ) N B → SemΣ Σ Γ (ƛ N) (A ⇒ B)
compatΣ-ƛ {Σ = Σ} {Γ} {A} {B} {N} sN k w ηL ηR γ γ′ pr bd g =
  ℰ-val k (ƛ _) (ƛ _)
    (𝒱Σ-ƛ {Σ = Σ} {Γ} {A} {B} {N} sN k w ηL ηR γ γ′ pr bd g)

------------------------------------------------------------------------
-- Application and primitive operators
------------------------------------------------------------------------

ContΣ-app₁ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A B M} → SemΣ Σ Γ M A
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → Cont k w (ρᴺ ηL ηR) (A ⇒ B) B
      (app₁ (close ηL γ M)) (app₁ (close ηR γ′ M))
ContΣ-app₁ sM zero w ηL ηR γ γ′ pr bd g = tt
ContΣ-app₁ {Σ = Σ} {Γ = Γ} {A = A} {B} {M} sM (suc k) w ηL ηR γ γ′ pr bd
    g =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ hV →
       ℰ-bind (suc k) (app₂ V v) (app₂ V′ v′)
         (ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (sym (close-ren (emb (leL e)) ηL γ M))
           (sym (close-ren (emb (leR e)) ηR γ′ M))
           (sM (suc k) w₁ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
             (λ x → wkTm (leL e) (γ x)) (λ x → wkTm (leR e) (γ′ x))
             (Paired-wk e pr) (Bound-wk e bd)
             (𝒢-cast (ρᴺ-↑ e ηL ηR) (𝒢-mono e g))))
         (Cont-app₂ (suc k) w₁ _ v v′ hV))
  , ContΣ-app₁ {Σ = Σ} {Γ = Γ} {A} {B} {M} sM k ⌊ w ⌋ ηL ηR γ γ′
      (Paired-⌊⌋ pr) (Bound-⌊⌋ bd) (𝒢-down g)

compatΣ-· : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A B L M}
  → SemΣ Σ Γ L (A ⇒ B) → SemΣ Σ Γ M A → SemΣ Σ Γ (L · M) B
compatΣ-· {Σ = Σ} {Γ} {A} {B} {L} {M} sL sM k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k (app₁ (close ηL γ M)) (app₁ (close ηR γ′ M))
    (sL k w ηL ηR γ γ′ pr bd g)
    (ContΣ-app₁ {Σ = Σ} {Γ = Γ} {A} {B} {M} sM k w ηL ηR γ γ′ pr bd g)

ContΣ-prim₁ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M} op
  → SemΣ Σ Γ M (primArgTy op)
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → Cont k w (ρᴺ ηL ηR) (primArgTy op) (primResultTy op)
      (prim₁ op (close ηL γ M)) (prim₁ op (close ηR γ′ M))
ContΣ-prim₁ op sM zero w ηL ηR γ γ′ pr bd g = tt
ContΣ-prim₁ {Σ = Σ} {Γ = Γ} {M} op sM (suc k) w ηL ηR γ γ′ pr bd g =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ hV →
       ℰ-bind (suc k) (prim₂ V v op) (prim₂ V′ v′ op)
         (ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (sym (close-ren (emb (leL e)) ηL γ M))
           (sym (close-ren (emb (leR e)) ηR γ′ M))
           (sM (suc k) w₁ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
             (λ x → wkTm (leL e) (γ x)) (λ x → wkTm (leR e) (γ′ x))
             (Paired-wk e pr) (Bound-wk e bd)
             (𝒢-cast (ρᴺ-↑ e ηL ηR) (𝒢-mono e g))))
         (Cont-prim₂ (suc k) w₁ _ op v v′ hV))
  , ContΣ-prim₁ {Σ = Σ} {Γ = Γ} {M} op sM k ⌊ w ⌋ ηL ηR γ γ′
      (Paired-⌊⌋ pr) (Bound-⌊⌋ bd) (𝒢-down g)

compatΣ-⊕ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {L M} op
  → SemΣ Σ Γ L (primArgTy op) → SemΣ Σ Γ M (primArgTy op)
  → SemΣ Σ Γ (L ⊕[ op ] M) (primResultTy op)
compatΣ-⊕ {Σ = Σ} {Γ} {L} {M} op sL sM k w ηL ηR γ γ′ pr bd g =
  ℰ-bind k (prim₁ op (close ηL γ M)) (prim₁ op (close ηR γ′ M))
    (sL k w ηL ηR γ γ′ pr bd g)
    (ContΣ-prim₁ {Σ = Σ} {Γ = Γ} {M} op sM k w ηL ηR γ γ′ pr bd g)

------------------------------------------------------------------------
-- Λ
------------------------------------------------------------------------

𝒱Σ-Λ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {V B} → Value V
  → SemΣ (store-lift Σ) (⇑ᶜ Γ) V B
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → Bound w ηL ηR Σ → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) (`∀ B) (close ηL γ (Λ V)) (close ηR γ′ (Λ V))
𝒱Σ-Λ v sV zero w ηL ηR γ γ′ pr bd g = tt
𝒱Σ-Λ {Σ = Σ} {Γ = Γ} {V} {B} v sV (suc k) {m} {n} w ηL ηR γ γ′ pr bd g =
  𝒱Σ-Λ {Σ = Σ} {Γ = Γ} {V} {B} v sV k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr)
    (Bound-⌊⌋ bd) (𝒢-down g)
  , up (λ {m′} {n′} → all′ {m′} {n′})
  where
  ρ = ρᴺ ηL ηR
  bL = CastTerms.subst (liftˢ γ) (renameᵗᵐ (keep ηL) V)
  bR = CastTerms.subst (liftˢ γ′) (renameᵗᵐ (keep ηR) V)
  vL : Value bL
  vL = subst-preserves-Value (liftˢ γ) (renameᵗᵐ-preserves-Value (keep ηL) v)
  vR : Value bR
  vR = subst-preserves-Value (liftˢ γ′)
    (renameᵗᵐ-preserves-Value (keep ηR) v)

  all′ : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
    (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
    → ℰ (suc k) w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
        (wkTm (leL e) (Λ bL) ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ])
        (wkTm (leR e) (Λ bR) ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ])
  all′ {m′} {n′} w′ e T T′ R κ =
    ℰ-antiL k (β-Λ vbL′)
      (ℰ-antiR k e₁ (↠-step (β-Λ vbR′) ↠-refl)
        (ℰ-cong eqρ
          (cong₂ (λ S₀ C → bL′ ↑ 〖 zero , S₀ ↑ C 〗)
            (wkTy-s T) (annBody (ρ ↑ᴵ e) B))
          (cong₂ (λ S₀ C → bR′ ↑ 〖 zero , S₀ ↑ C 〗)
            (wkTy-s T′) (annBodyR (ρ ↑ᴵ e) B))
          (rev2ℰ {w = w₂} ρr P1 P1 κ here (∉-step ≼-refl T)
            (∉-step ≼-refl T′) fL fR B body)))
    where
    pL = leL e
    pR = leR e
    bL′ = renameᵗᵐ (keep (emb pL)) bL
    bR′ = renameᵗᵐ (keep (emb pR)) bR
    vbL′ = renameᵗᵐ-preserves-Value (keep (emb pL)) vL
    vbR′ = renameᵗᵐ-preserves-Value (keep (emb pR)) vR

    w₀ : World k (suc m′) n′
    w₀ = allocL ⌊ w′ ⌋
    r : Rel k
    r = restrictS (PairRel T T′ R) (PairRel-kripke T T′ κ) k
    w₂ : World k (suc m′) (suc n′)
    w₂ = pairW (allocR w₀) zero zero r (fresh-new ⌊ w′ ⌋)
    e₁ : w₂ ⊒ w₀
    e₁ = ⊒-trans (⊒-pair {α = zero} {α′ = zero}) ⊒-allocR
    e₂ : w₂ ⊒ ⌊ w′ ⌋
    e₂ = ⊒-trans e₁ ⊒-allocL
    e₃ : w₂ ⊒ ⌊ w ⌋
    e₃ = ⊒-trans e₁ (⊒-trans ⊒-allocL ⌊ e ⌋ᵉ)

    ρr : Interp _ (suc m′) (suc n′)
    ρr = wkᴵ P1 P1 (ρ ↑ᴵ e)

    eqρ : sem (wkTy P1 T) (wkTy P1 T′) R κ ∷ ρr
      ≡ stepᴵ (bind T) (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) ↑ᴵ e₁
    eqρ = sym (trans (wkᴵ-trans P1 (leL e₁) ≼-refl (leR e₁) ρT)
      (wkᴵ-≡ (≼-trans P1 (leL e₁)) P1 (≼-trans ≼-refl (leR e₁)) P1 ρT))
      where
      ρT = sem T T′ R κ ∷ (ρ ↑ᴵ e)

    eq↑ : ρ ↑ᴵ e₃ ≡ ρr
    eq↑ = trans (wkᴵ-≡ (leL e₃) (≼-trans pL P1) (leR e₃) (≼-trans pR P1) ρ)
      (sym (wkᴵ-trans pL P1 pR P1 ρ))

    fL : ∀ X → zero ∉ᵗ σL ρr X
    fL X = subst (zero ∉ᵗ_) (sym (σL-wk P1 P1 (ρ ↑ᴵ e) X))
      (∉-step ≼-refl (σL (ρ ↑ᴵ e) X))

    fR : ∀ X → zero ∉ᵗ σR ρr X
    fR X = subst (zero ∉ᵗ_) (sym (σR-wk P1 P1 (ρ ↑ᴵ e) X))
      (∉-step ≼-refl (σR (ρ ↑ᴵ e) X))

    ηL₁ = keep (emb pL ∘↪ ηL)
    ηR₁ = keep (emb pR ∘↪ ηR)
    γ₁ : Subst (suc m′)
    γ₁ x = ⇑ᵗᵐ (renameᵗᵐ (emb pL) (γ x))
    γ₁′ : Subst (suc n′)
    γ₁′ x = ⇑ᵗᵐ (renameᵗᵐ (emb pR) (γ′ x))

    eqB : ρᴺ ηL₁ ηR₁ ≡ nameE zero zero ∷ ρr
    eqB = trans (ρᴺ-keep (emb pL ∘↪ ηL) (emb pR ∘↪ ηR))
      (cong (λ ρ₀ → nameE zero zero ∷ wkᴵ P1 P1 ρ₀) (sym (ρᴺ-↑ e ηL ηR)))

    g₁ : 𝒢 k w₂ (ρᴺ ηL₁ ηR₁) (⇑ᶜ Γ) γ₁ γ₁′
    g₁ x∈′ with ∋-ren suc x∈′
    g₁ {x} x∈′ | A , (x∈ , refl) with g x∈
    g₁ {x} x∈′ | A , (x∈ , refl) | (∣ u ∣ , ∣ u′ ∣) , h =
      (∣ renameᵗᵐ-preserves-Value _ (renameᵗᵐ-preserves-Value _ u) ∣
       , ∣ renameᵗᵐ-preserves-Value _ (renameᵗᵐ-preserves-Value _ u′) ∣)
      , 𝒱-cong (sym eqB)
          (sym (wkTm-∘ pL P1 (leL e₃) (γ x)))
          (sym (wkTm-∘ pR P1 (leR e₃) (γ′ x)))
          (fst (𝒱-ren k suc (mkPt (λ X → refl)) A)
            (𝒱-cong eq↑ refl refl (mono𝒱 k e₃ ρ A (𝒱-down A h))))

    pr₁ : Paired w₂ ηL₁ ηR₁
    pr₁ = paired pa
      where
      pa : ∀ X → P.Σ (Rel k)
        (PairIn w₂ (toRenameᵗ ηL₁ X) (toRenameᵗ ηR₁ X))
      pa zero = r , here
      pa (suc X) =
        proj₁ (pairedAt (Paired-⌊⌋ pr) X)
        , subst₂ (λ a b → PairIn w₂ a b (proj₁ (pairedAt (Paired-⌊⌋ pr) X)))
            (cong suc (sym (toRenameᵗ-∘ (emb pL) ηL X)))
            (cong suc (sym (toRenameᵗ-∘ (emb pR) ηR X)))
            (PairIn-wk e₃ (proj₂ (pairedAt (Paired-⌊⌋ pr) X)))

    bd₁ : Bound w₂ ηL₁ ηR₁ (store-lift Σ)
    bd₁ = Bound-lift e₂ (Bound-⌊⌋ (Bound-wk e bd))

    body : ℰ k w₂ (nameE zero zero ∷ ρr) B bL′ bR′
    body = ℰ-cong eqB (sym (close-Λ (emb pL) ηL γ V))
      (sym (close-Λ (emb pR) ηR γ′ V))
      (sV k w₂ ηL₁ ηR₁ γ₁ γ₁′ pr₁ bd₁ g₁)

compatΣ-Λ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {V B} → Value V
  → SemΣ (store-lift Σ) (⇑ᶜ Γ) V B → SemΣ Σ Γ (Λ V) (`∀ B)
compatΣ-Λ {Σ = Σ} {Γ = Γ} {V} {B} v sV k w ηL ηR γ γ′ pr bd g =
  ℰ-val k
    (Λ subst-preserves-Value (liftˢ γ)
      (renameᵗᵐ-preserves-Value (keep ηL) v))
    (Λ subst-preserves-Value (liftˢ γ′)
      (renameᵗᵐ-preserves-Value (keep ηR) v))
    (𝒱Σ-Λ {Σ = Σ} {Γ = Γ} {V} {B} v sV k w ηL ηR γ γ′ pr bd g)
