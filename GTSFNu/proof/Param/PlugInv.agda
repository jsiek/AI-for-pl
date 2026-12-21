module proof.Param.PlugInv where

-- File Charter:
--   * Inversion of a step under an evaluation frame: if `plug F M`
--     steps, then `M` is a value, or `blame`, or steps itself
--     (`plug-inv`); if `plug F M` is a value, so is `M`
--     (`plug-value`).  The bind lemma of the parametricity relation
--     (`proof.Param.Bind`) splits on these.

open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import CastTerms
open import Reduction
open import proof.LR.Frame using (Frame; plug; app₁; app₂; bodyν; cast;
  prim₁; prim₂)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)

data PlugStep {Δ} (M : Term Δ) : Set where
  plug-val : Value M → PlugStep M
  plug-blame : M ≡ blame → PlugStep M
  plug-step : ∀ {Δ₁} {χ : StoreChange Δ Δ₁} {M₁ : Term Δ₁}
    → M —→[ χ ] M₁ → PlugStep M

plug-inv : ∀ {Δ Δ′} (F : Frame Δ) {M : Term Δ} {χ : StoreChange Δ Δ′}
  {N : Term Δ′} → plug F M —→[ χ ] N → PlugStep M
-- □ · M
plug-inv (app₁ M) (pure-step (β v)) = plug-val (ƛ _)
plug-inv (app₁ M) (pure-step (β-⇒ v w)) = plug-val (v 《 fun 》)
plug-inv (app₁ M) (pure-step blame-·₁) = plug-blame refl
plug-inv (app₁ M) (pure-step (blame-·₂ v)) = plug-val v
plug-inv (app₁ M) (ξ-·₁ s eq) = plug-step s
plug-inv (app₁ M) (ξ-·₂ v s eq) = plug-val v
-- V · □
plug-inv (app₂ V v) (pure-step (β w)) = plug-val w
plug-inv (app₂ V v) (pure-step (β-⇒ u w)) = plug-val w
plug-inv (app₂ V ()) (pure-step blame-·₁)
plug-inv (app₂ V v) (pure-step (blame-·₂ u)) = plug-blame refl
plug-inv (app₂ V v) (ξ-·₁ s eq) = ⊥-elim (value-no-step v s)
plug-inv (app₂ V v) (ξ-·₂ u s eq) = plug-step s
-- (ν:= A ∙ □ ⟨ c ⟩)
plug-inv (bodyν A c) (pure-step blame-ν) = plug-blame refl
plug-inv (bodyν A c) (ν-step v) = plug-val v
plug-inv (bodyν A c) (ξ-ν s eqA eqc) = plug-step s
-- □ ⟨ c ⟩
plug-inv (cast c) (pure-step (β-id v)) = plug-val v
plug-inv (cast c) (pure-step (ground v A≢G)) = plug-val v
plug-inv (cast c) (pure-step (expand v G≢B)) = plug-val v
plug-inv (cast c)
    (pure-step (tag-untag ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ ⦃ Gns = n ⦄ v)) =
  plug-val (v 《 inj ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ ⦃ Gns = n ⦄ 》)
plug-inv (cast c)
    (pure-step
      (tag-untag-bad ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ ⦃ Gns = n ⦄ v G≢H)) =
  plug-val (v 《 inj ⦃ Gᵍ = g ⦄ ⦃ G∼★ = s ⦄ ⦃ Gns = n ⦄ 》)
plug-inv (cast c) (pure-step (blame-bot-intro v)) = plug-val v
plug-inv (cast c) (pure-step (seal-unseal ⦃ m = m ⦄ v)) =
  plug-val (v 《 seal ⦃ m = m ⦄ 》)
plug-inv (cast c) (pure-step blame-⟨⟩) = plug-blame refl
plug-inv (cast c) (pure-step (β-ν̅ v B≢★)) = plug-val v
plug-inv (cast c) (ξ-⟨⟩ s eq) = plug-step s
-- □ ⊕[ op ] M
plug-inv (prim₁ op M) (pure-step (δ-⊕ d)) = plug-val ($ _)
plug-inv (prim₁ op M) (pure-step blame-⊕₁) = plug-blame refl
plug-inv (prim₁ op M) (pure-step (blame-⊕₂ v)) = plug-val v
plug-inv (prim₁ op M) (ξ-⊕₁ s eq) = plug-step s
plug-inv (prim₁ op M) (ξ-⊕₂ v s eq) = plug-val v
-- V ⊕[ op ] □
plug-inv (prim₂ V v op) (pure-step (δ-⊕ d)) = plug-val ($ _)
plug-inv (prim₂ V () op) (pure-step blame-⊕₁)
plug-inv (prim₂ V v op) (pure-step (blame-⊕₂ u)) = plug-blame refl
plug-inv (prim₂ V v op) (ξ-⊕₁ s eq) = ⊥-elim (value-no-step v s)
plug-inv (prim₂ V v op) (ξ-⊕₂ u s eq) = plug-step s

plug-value : ∀ {Δ} (F : Frame Δ) {M : Term Δ}
  → Value (plug F M) → Value M
plug-value (app₁ M) ()
plug-value (app₂ V v) ()
plug-value (bodyν A c) ()
plug-value (cast c) (v 《 i 》) = v
plug-value (prim₁ op M) ()
plug-value (prim₂ V v op) ()

plug≢blame : ∀ {Δ} (F : Frame Δ) {M : Term Δ} → plug F M ≡ blame → ⊥
plug≢blame (app₁ M) ()
plug≢blame (app₂ V v) ()
plug≢blame (bodyν A c) ()
plug≢blame (cast c) ()
plug≢blame (prim₁ op M) ()
plug≢blame (prim₂ V v op) ()
