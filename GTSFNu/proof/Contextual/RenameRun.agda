module proof.Contextual.RenameRun where

-- File Charter:
--   * A closed program runs the same way in a larger store
--     (`run-in`): if M, in the empty store, reaches N, then M renamed into
--     a store Θ reaches N with its new names on top of Θ's.
--   * `up Δ Θ` embeds a store Δ as the newest names of `Δ + Θ`; one step
--     is renamed along it (`up-step`).  The embedding must keep the newest
--     name, since `V •` renamed past it is junk (`renameᵗᵐ`).

open import Data.Fin using (zero; suc)
open import Data.Nat using (zero; suc; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym;
  trans; cong; cong₂; subst; subst₂)
open import Types
open import Consistency
open import Coercion
open import CastTerms hiding (subst)
open import Reduction hiding (keep)
import Reduction as R
open import proof.ImprecisionConsistency using (renameᵗ-injective;
  toRenameᵗ-injective)
open import proof.TermRename
open import proof.Coercion using (⌈idᵍ⌉-rename)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.CastSubst using (renameEnv-flip)
open import proof.LR.CompatSubst using (renᵗ-subst; renᵗ-⇑; keep-wk)
open import proof.LR.StoreSteps using (∘↪-idˡ; ∘↪-idʳ)
open import proof.LR.Steps
open import proof.LR.Frame
open import proof.LR.FrameProps

private
  variable
    Δ Δ′ Δ″ : TyCtx

up : ∀ Δ Θ → Δ ↪ᵗ Δ + Θ
up zero Θ = ε↪ᵗ
up (suc Δ) Θ = keep (up Δ Θ)

module _ (Θ : TyCtx) where

  private
    ren : Term Δ → Term (Δ + Θ)
    ren {Δ} = renameᵗᵐ (up Δ Θ)

    val : ∀ {V : Term Δ} → Value V → Value (ren V)
    val {Δ} = renameᵗᵐ-preserves-Value (up Δ Θ)

    ext-keep : ∀ X → extᵗ (toRenameᵗ (up Δ Θ)) X
      ≡ toRenameᵗ (keep (up Δ Θ)) X
    ext-keep zero = refl
    ext-keep (suc X) = refl

    ≢-up : ∀ {A B : Ty Δ} → A ≢ B
      → renameᵗ (toRenameᵗ (up Δ Θ)) A ≢ renameᵗ (toRenameᵗ (up Δ Θ)) B
    ≢-up {Δ} ne e =
      ne (renameᵗ-injective (toRenameᵗ-injective (up Δ Θ)) e)

  pure-up : ∀ {M N : Term Δ} → M —→ N → ren M —→ ren N
  pure-up (δ-⊕ d) = δ-⊕ d
  pure-up {Δ} (β {N = N} {V = V} v) =
    subst (λ T → (ƛ ren N) · ren V —→ T)
      (sym (renᵗ-subst (up Δ Θ) h N)) (β (val v))
    where
    h : ∀ x → singleSub (ren V) x ≡ ren (singleSub V x)
    h zero = refl
    h (suc x) = refl
  pure-up (β-id {a = ＇ X} v) = β-id (val v)
  pure-up (β-id {a = ‵ ι} v) = β-id (val v)
  pure-up (β-id {a = ★} v) = β-id (val v)
  pure-up {Δ} (β-⇒ {V = V} {W} {μ} {c = c} {d} v w) =
    subst (λ T → ren ((V ⟨ c ↦ d ⟩) · W) —→ (ren V · T) ⟨ renameᵐ⇝ (up Δ Θ) d
        ⟩)
      (cast-cong ρ ρ _ _ refl (sym (renameEnv-flip (up Δ Θ) μ)) (λ X → refl) c)
      (β-⇒ (val v) (val w))
    where
    ρ = toRenameᵗ (up Δ Θ)
  pure-up {Δ} (ground {V = V} {μ} {A} {G} ⦃ g ⦄ ⦃ s ⦄ {c} ⦃ n ⦄ ⦃ n′ ⦄ v ne) =
    subst (λ d → ren (V ⟨ _! ⦃ g ⦄ ⦃ s ⦄ c ⦃ n ⦄ ⟩) —→ ren (V ⟨ c ⟩)
        ⟨ _! ⦃ renameGround ρ g ⦄ ⦃ rename∼★ ρ q s ⦄ d
          ⦃ renameNonStar ρ n′ ⦄ ⟩)
      (sym (⌈idᵍ⌉-rename ρ q g))
      (ground ⦃ renameGround ρ g ⦄ ⦃ rename∼★ ρ q s ⦄
        ⦃ renameNonStar ρ n ⦄ ⦃ renameNonStar ρ n′ ⦄ (val v) (≢-up ne))
    where
    ρ = toRenameᵗ (up Δ Θ)
    q = renameEnv∼-preserves (up Δ Θ) μ
  pure-up {Δ} (expand {V = V} {μ} {G} {B} ⦃ g ⦄ ⦃ s ⦄ {c} ⦃ n ⦄ ⦃ n′ ⦄ v ne) =
    subst (λ d → ren (V ⟨ ？_ ⦃ g ⦄ ⦃ s ⦄ c ⦃ n ⦄ ⟩) —→
        (ren V ⟨ ？_ ⦃ renameGround ρ g ⦄ ⦃ rename★∼ ρ q s ⦄ d
          ⦃ renameNonStar ρ n′ ⦄ ⟩) ⟨ renameᵐ⇝ (up Δ Θ) c ⟩)
      (sym (⌈idᵍ⌉-rename ρ q g))
      (expand ⦃ renameGround ρ g ⦄ ⦃ rename★∼ ρ q s ⦄
        ⦃ renameNonStar ρ n ⦄ ⦃ renameNonStar ρ n′ ⦄ (val v) (≢-up ne))
    where
    ρ = toRenameᵗ (up Δ Θ)
    q = renameEnv∼-preserves (up Δ Θ) μ
  pure-up {Δ} (tag-untag {V = V} {μ} {ν} {G} ⦃ g ⦄ ⦃ s ⦄ ⦃ s′ ⦄ ⦃ n ⦄ v) =
    subst₂ (λ c d → ren V ⟨ _! ⦃ renameGround ρ g ⦄ ⦃ rename∼★ ρ q s ⦄ c
          ⦃ renameNonStar ρ n ⦄ ⟩
        ⟨ ？_ ⦃ renameGround ρ g ⦄ ⦃ rename★∼ ρ q′ s′ ⦄ d
          ⦃ renameNonStar ρ n ⦄ ⟩ —→ ren V)
      (sym (⌈idᵍ⌉-rename ρ q g)) (sym (⌈idᵍ⌉-rename ρ q′ g))
      (tag-untag ⦃ renameGround ρ g ⦄ ⦃ rename∼★ ρ q s ⦄
        ⦃ rename★∼ ρ q′ s′ ⦄ ⦃ renameNonStar ρ n ⦄ (val v))
    where
    ρ = toRenameᵗ (up Δ Θ)
    q = renameEnv∼-preserves (up Δ Θ) μ
    q′ = renameEnv∼-preserves (up Δ Θ) ν
  pure-up {Δ} (tag-untag-bad {V = V} {μ} {ν} {G} {H}
      ⦃ g ⦄ ⦃ h ⦄ ⦃ s ⦄ ⦃ s′ ⦄ ⦃ n ⦄ ⦃ n′ ⦄ v ne) =
    subst₂ (λ c d → ren V ⟨ _! ⦃ renameGround ρ g ⦄ ⦃ rename∼★ ρ q s ⦄ c
          ⦃ renameNonStar ρ n ⦄ ⟩
        ⟨ ？_ ⦃ renameGround ρ h ⦄ ⦃ rename★∼ ρ q′ s′ ⦄ d
          ⦃ renameNonStar ρ n′ ⦄ ⟩ —→ blame)
      (sym (⌈idᵍ⌉-rename ρ q g)) (sym (⌈idᵍ⌉-rename ρ q′ h))
      (tag-untag-bad ⦃ renameGround ρ g ⦄ ⦃ renameGround ρ h ⦄
        ⦃ rename∼★ ρ q s ⦄ ⦃ rename★∼ ρ q′ s′ ⦄
        ⦃ renameNonStar ρ n ⦄ ⦃ renameNonStar ρ n′ ⦄ (val v) (≢-up ne))
    where
    ρ = toRenameᵗ (up Δ Θ)
    q = renameEnv∼-preserves (up Δ Θ) μ
    q′ = renameEnv∼-preserves (up Δ Θ) ν
  pure-up (blame-bot-intro v) = blame-bot-intro (val v)
  pure-up (seal-unseal v) = seal-unseal ⦃ _ ⦄ ⦃ _ ⦄ (val v)
  pure-up blame-·₁ = blame-·₁
  pure-up (blame-·₂ v) = blame-·₂ (val v)
  pure-up blame-⟨⟩ = blame-⟨⟩
  pure-up blame-⊕₁ = blame-⊕₁
  pure-up (blame-⊕₂ v) = blame-⊕₂ (val v)
  pure-up {Δ} (β-ν̅ {V = V} {μ} {A} {B} {c} v ne) =
    subst (λ T → ren (V ⟨ (ν̅ᶜ c) ne ⟩) —→ T) eq (β-ν̅ ⦃ _ ⦄ ⦃ _ ⦄ (val v) _)
    where
    ρ = toRenameᵗ (up Δ Θ)
    eq : (ν:= ★ ∙ ren V ⟨ subst-right-⇝ (renameᵗ-shift ρ B)
            (rename⇝ (extᵗ ρ)
              (ν̅ᵐ-rename ρ (renameEnv∼-preserves (up Δ Θ) μ)) c) ⟩)
      ≡ (ν:= ★ ∙ ren V ⟨ renameᵐ⇝ (keep (up Δ Θ)) c ⟩)
    eq = cong (νPacked ★ (ren V)) (trans (subst-right-≈ _ _)
      (rename⇝-cong (extᵗ ρ) (toRenameᵗ (keep (up Δ Θ))) _ _ ext-keep c))
  pure-up blame-ν = blame-ν
  pure-up β-Λ• = β-Λ•
  pure-up (β-∀• {W = W} {μ} {c = c} w) =
    subst (λ T → ren ((W ⟨ ∀ᶜ c ⟩) •) —→ T)
      (cast-cong (extᵗ (toRenameᵗ (up _ Θ))) (toRenameᵗ (keep (up _ Θ)))
        _ _ refl refl ext-keep c)
      (β-∀• (val w))
  pure-up (β-ν• {W = W} {μ} {A} {c = c} w ne) =
    subst (λ T → ren ((W ⟨ (νᶜ c) ne ⟩) •) —→ T)
      (cong₂ (λ M d → castPacked M d) (sym (renᵗ-⇑ (up _ Θ) W))
        (trans (subst-left-≈ (renameᵗ-shift (toRenameᵗ (up _ Θ)) A) _)
          (rename⇝-cong (extᵗ (toRenameᵗ (up _ Θ)))
            (toRenameᵗ (keep (up _ Θ))) _ _ ext-keep c)))
      (β-ν• ⦃ _ ⦄ ⦃ _ ⦄ (val w) _)

  ----------------------------------------------------------------------
  -- Steps that change the store
  ----------------------------------------------------------------------

  upχ : StoreChange Δ Δ′ → StoreChange (Δ + Θ) (Δ′ + Θ)
  upχ R.keep = R.keep
  upχ {Δ} (bind A) = bind (renameᵗ (toRenameᵗ (up Δ Θ)) A)

  upχs : StoreChanges Δ Δ′ → StoreChanges (Δ + Θ) (Δ′ + Θ)
  upχs [] = []
  upχs (χ ∷ χs) = upχ χ ∷ upχs χs

  up-embed : (χ : StoreChange Δ Δ′)
    → up Δ′ Θ ∘↪ embedᶜ χ ≡ embedᶜ (upχ χ) ∘↪ up Δ Θ
  up-embed R.keep = trans (∘↪-idʳ _) (sym (∘↪-idˡ _))
  up-embed (bind A) = keep-wk (up _ Θ)

  ren-plug : (ρ : Δ ↪ᵗ Δ′) (F : Frame Δ) (N : Term Δ)
    → renameᵗᵐ ρ (plug F N) ≡ plug (renameFrame ρ F) (renameᵗᵐ ρ N)
  ren-plug ρ (app₁ M) N = refl
  ren-plug ρ (app₂ V v) N = refl
  ren-plug ρ (bodyν A c) N = refl
  ren-plug ρ (cast c) N = refl
  ren-plug ρ (prim₁ op M) N = refl
  ren-plug ρ (prim₂ V v op) N = refl

  -- a step under a frame, given the step inside
  frame-up : (F : Frame Δ) {M : Term Δ} {N : Term Δ′} {χ : StoreChange Δ Δ′}
    → ren M —→[ upχ χ ] ren N
    → ren (plug F M) —→[ upχ χ ] ren (plug (renameFrame (embedᶜ χ) F) N)
  frame-up {Δ} {Δ′} F {M} {N} {χ} s =
    subst₂ (λ L T → L —→[ upχ χ ] T) (sym (ren-plug (up Δ Θ) F M)) eq
      (frame-step (renameFrame (up Δ Θ) F) s)
    where
    eq : plug (renameFrame (embedᶜ (upχ χ)) (renameFrame (up Δ Θ) F)) (ren N)
      ≡ ren (plug (renameFrame (embedᶜ χ) F) N)
    eq =
      trans (plug-rename-∘ (embedᶜ (upχ χ)) (up Δ Θ) F (ren N))
        (trans (cong (λ π → plug (renameFrame π F) (ren N))
            (sym (up-embed χ)))
          (trans (sym (plug-rename-∘ (up Δ′ Θ) (embedᶜ χ) F (ren N)))
            (sym (ren-plug (up Δ′ Θ) (renameFrame (embedᶜ χ) F) N))))

  to : ∀ {L : Term (Δ + Θ)} {N N₁ : Term Δ′} {χ}
    → N ≡ N₁ → L —→[ χ ] ren N → L —→[ χ ] ren N₁
  to refl s = s

  up-step : {M : Term Δ} {N : Term Δ′} {χ : StoreChange Δ Δ′}
    → M —→[ χ ] N → ren M —→[ upχ χ ] ren N
  up-step (pure-step s) = pure-step (pure-up s)
  up-step {χ = χ} (ξ-·₁ {M = M} {L′ = L′} s refl) =
    to
      (cong (L′ ·_) (applyTerm-rename χ M)) (frame-up (app₁ M) (up-step s))
  up-step {χ = χ} (ξ-·₂ {V = V} {M′ = M′} v s refl) =
    to
      (cong (_· M′) (applyTerm-rename χ V)) (frame-up (app₂ V v) (up-step s))
  up-step {χ = χ} (ξ-⟨⟩ {M′ = M′} {c = c} s refl) =
    to (sym (applyCoercion-rename χ M′ c))
      (frame-up (cast c) (up-step s))
  up-step {χ = χ} (ξ-⊕₁ {M = M} {L′ = L′} {op = op} s refl) =
    to
      (cong (L′ ⊕[ op ]_) (applyTerm-rename χ M))
      (frame-up (prim₁ op M) (up-step s))
  up-step {χ = χ} (ξ-⊕₂ {V = V} {M′ = M′} {op = op} v s refl) =
    to
      (cong (_⊕[ op ] M′) (applyTerm-rename χ V))
      (frame-up (prim₂ V v op) (up-step s))
  up-step (ν-step v) = ν-step (val v)
  up-step {χ = χ} (ξ-ν {L′ = L′} {A = A} {c = c} s refl refl) =
    to
      (trans (cong (λ B → ν:= B ∙ L′ ⟨ _ ⟩) (applyTy-rename χ A))
        (sym (applyCoercionᵇ-rename χ _ L′ c)))
      (frame-up (bodyν A c) (up-step s))

  run-in : ∀ {k} {M : Term Δ} {N : Term Δ′} {χs : StoreChanges Δ Δ′}
    → M —→^ k [ χs ] N → ren M —→^ k [ upχs χs ] ren N
  run-in none = none
  run-in (more s ss) = more (up-step s) (run-in ss)
