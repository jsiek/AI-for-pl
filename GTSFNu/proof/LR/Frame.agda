module proof.LR.Frame where

-- File Charter:
--   * One-layer evaluation frames, plugging, and renaming a frame along
--     an embedding of type contexts.  The bind lemma of the logical
--     relation is stated with them (notes/logrel-dgg.md, Section 6.9,
--     item 3).
--   * The binder's body `(ν:= A ∙ □ ⟨ c ⟩)` is a frame (`ξ-ν`); there
--     is none for `V •`, which always applies a value.

open import Data.Nat using (suc)

open import Types
open import Consistency using (Env∼; _↪ᵗ_; keep; toRenameᵗ)
open import Coercion using (_⊢_⇝_; renameᵐ⇝)
open import Primitives using (Prim)
open import CastTerms using (Term; Value; _·_; ν:=_∙_⟨_⟩; _⟨_⟩;
  _⊕[_]_; renameᵗᵐ)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

private
  variable
    Δ Δ′ : TyCtx

data Frame (Δ : TyCtx) : Set where
  -- □ · M
  app₁ : Term Δ → Frame Δ
  -- V · □
  app₂ : (V : Term Δ) → Value V → Frame Δ
  -- (ν:= A ∙ □ ⟨ c ⟩), the binder's body (`ξ-ν`)
  bodyν : Ty Δ → ∀ {μ : Env∼ (suc Δ)} {C B : Ty (suc Δ)}
    → μ ⊢ C ⇝ B → Frame Δ
  -- □ ⟨ c ⟩
  cast : ∀ {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Frame Δ
  -- □ ⊕[ op ] M
  prim₁ : Prim → Term Δ → Frame Δ
  -- V ⊕[ op ] □
  prim₂ : (V : Term Δ) → Value V → Prim → Frame Δ

plug : Frame Δ → Term Δ → Term Δ
plug (app₁ M) L = L · M
plug (app₂ V v) M = V · M
plug (bodyν A c) L = (ν:= A ∙ L ⟨ c ⟩)
plug (cast c) M = M ⟨ c ⟩
plug (prim₁ op M) L = L ⊕[ op ] M
plug (prim₂ V v op) M = V ⊕[ op ] M

renameFrame : Δ ↪ᵗ Δ′ → Frame Δ → Frame Δ′
renameFrame ρ (app₁ M) = app₁ (renameᵗᵐ ρ M)
renameFrame ρ (app₂ V v) =
  app₂ (renameᵗᵐ ρ V) (renameᵗᵐ-preserves-Value ρ v)
renameFrame ρ (bodyν A c) =
  bodyν (renameᵗ (toRenameᵗ ρ) A) (renameᵐ⇝ (keep ρ) c)
renameFrame ρ (cast c) = cast (renameᵐ⇝ ρ c)
renameFrame ρ (prim₁ op M) = prim₁ op (renameᵗᵐ ρ M)
renameFrame ρ (prim₂ V v op) =
  prim₂ (renameᵗᵐ ρ V) (renameᵗᵐ-preserves-Value ρ v) op
