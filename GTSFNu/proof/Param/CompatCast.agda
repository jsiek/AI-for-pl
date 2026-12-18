{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatCast (res : Resizing) where

-- File Charter:
--   * The compatibility lemmas for casts, binders and type abstraction
--     (notes/parametricity.md, Section 6): `compat-⟨⟩`, `compat-ν`,
--     `compat-Λ`.
--   * A term typed in a source-shaped context (`liftsᵗ Δ`) binds no
--     variable to a type, so its paired names satisfy the cast lemma's
--     hypotheses (`readsᴺ`).  The closing renames a cast's variables to
--     those names, pointwise the names of `ρᴺ` (`castCong`).
--   * `compat-ν`: the binder's operand is evaluated first (`ℰ-bind`),
--     then `binderV` at its value.
--   * `compat-Λ`: `β-Λ•` on each side, then the body at the new pair,
--     with the substitution shifted under it (`𝒱-shift`).

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Vec as V
open import Data.Vec.Properties using (tabulate-cong)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Types
open import TyStore
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
import CastTerms
open import Reduction
open import TermCtx using (TermCtx; Z; S; ⇑ᶜ)
  renaming (_∋_⦂_ to _∋ᶜ_⦂_)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind; Cont)
open import proof.Param.Compat res
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (castFrameᴾ; Cont-≡)
open import proof.Param.CastAll res using (𝒱-shift)
open import proof.Param.CastBind res using (binderV)
open import proof.Param.CastLemma res using (cast-lemma)
open import proof.LR.Frame using (cast; bodyν)
open import proof.LR.Semantic using (close; liftsᵗ)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.TermRename using (rename⇝-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (subst-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- The cast lemma's hypotheses at a term's names
------------------------------------------------------------------------

lifts∌ : ∀ Δ {X R} → liftsᵗ Δ ∋ X ⦂ R → ⊥
lifts∌ (suc Δ) (S-lift∋ x eq) = lifts∌ Δ x

readsᴺ : ∀ {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  → Paired w ηL ηR → Reads w (ρᴺ ηL ηR) (liftsᵗ Δ)
readsᴺ {Δ = Δ} {w = w} {ηL} {ηR} pr = reads pa (λ x pin → absurdₚ (lifts∌ Δ x))
  where
  pa : ∀ X → Σ (Rel _) (PairIn w (σL (ρᴺ ηL ηR) X) (σR (ρᴺ ηL ηR) X))
  pa X = proj₁ (pairedAt pr X)
    , subst₂ (λ a b → PairIn w a b (proj₁ (pairedAt pr X)))
        (sym (σL-ρᴺ ηL ηR X)) (sym (σR-ρᴺ ηL ηR X))
        (proj₂ (pairedAt pr X))

-- the names of `Reads`, as the names of a term
pairedᴿ : ∀ {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n} {S}
  → Reads w (ρᴺ ηL ηR) S → Paired w ηL ηR
pairedᴿ {w = w} {ηL} {ηR} rd = paired λ X →
  proj₁ (pairs rd X)
  , subst₂ (λ a b → PairIn w a b (proj₁ (pairs rd X)))
      (σL-ρᴺ ηL ηR X) (σR-ρᴺ ηL ηR X) (proj₂ (pairs rd X))

-- the modes of a closed cast
envᴺ : ∀ {μ : Env∼ Δ} (η : Δ ↪ᵗ m)
  → EnvAt (toRenameᵗ η) (renameEnv∼ η μ) μ
envᴺ {μ = μ} η = envAt (renameEnv∼-preserves η μ)

------------------------------------------------------------------------
-- Casts
------------------------------------------------------------------------

compat-⟨⟩ : ∀ {Γ : TermCtx Δ} {M A B} {μ : Env∼ Δ} {c : μ ⊢ A ⇝ B}
  → Sem Γ M A → liftsᵗ Δ ⊢♯ c → Sem Γ (M ⟨ c ⟩) B
compat-⟨⟩ {c = c} sM d k w ηL ηR γ γ′ pr g =
  ℰ-bind k (cast _) (cast _) (sM k w ηL ηR γ γ′ pr g)
    (Cont-≡ (castFrameᴾ (castCong hL (envᴺ ηL) c))
      (castFrameᴾ (castCong hR (envᴺ ηR) c))
      (castCont c (cast-lemma d) k (readsᴺ pr)
        (envCong hL (envᴺ ηL)) (envCong hR (envᴺ ηR))))
  where
  hL = λ X → sym (σL-ρᴺ ηL ηR X)
  hR = λ X → sym (σR-ρᴺ ηL ηR X)

------------------------------------------------------------------------
-- Binders
------------------------------------------------------------------------

-- a binder's names, renamed into a future store, are the names of the
-- new pair
keepσL : (p : m ≼ m′) (q : n ≼ n′) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ∀ X → toRenameᵗ (keep (emb p)) (toRenameᵗ (keep ηL) X)
    ≡ σL (extᴵ (wkᴵ p q (ρᴺ ηL ηR))) X
keepσL p q ηL ηR zero = refl
keepσL p q ηL ηR (suc X) =
  trans (cong suc (trans (cong (wkFin p) (sym (σL-ρᴺ ηL ηR X)))
      (wkL p q (ρᴺ ηL ηR) X)))
    (extσL (wkᴵ p q (ρᴺ ηL ηR)) (suc X))

keepσR : (p : m ≼ m′) (q : n ≼ n′) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ∀ X → toRenameᵗ (keep (emb q)) (toRenameᵗ (keep ηR) X)
    ≡ σR (extᴵ (wkᴵ p q (ρᴺ ηL ηR))) X
keepσR p q ηL ηR zero = refl
keepσR p q ηL ηR (suc X) =
  trans (cong suc (trans (cong (wkFin q) (sym (σR-ρᴺ ηL ηR X)))
      (wkR p q (ρᴺ ηL ηR) X)))
    (extσR (wkᴵ p q (ρᴺ ηL ηR)) (suc X))

module _ {Δ} {A : Ty Δ} {C : Ty (suc Δ)} {B : Ty Δ} {μ : Env∼ (suc Δ)}
    {c : μ ⊢ C ⇝ ⇑ᵗ B} (ih : CastLemma (store-bind (liftsᵗ Δ) A) c) where

  -- the frame of a closed binder
  bodyᴺ : (η : Δ ↪ᵗ m) → _
  bodyᴺ η = bodyν (renameᵗ (toRenameᵗ η) A) (renameᵐ⇝ (keep η) c)

  bodyCont : ∀ k {m n} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
    → Paired w ηL ηR
    → Cont k w (ρᴺ ηL ηR) (`∀ C) B (bodyᴺ ηL) (bodyᴺ ηR)
  bodyCont zero pr = tt
  bodyCont (suc k) {w = w} {ηL} {ηR} pr =
    up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
      binderV A ih (suc k) (Reads-wk e (readsᴺ pr))
        (eL e) (eR e) (qL e) (qR e) v v′ h)
    , bodyCont k (Paired-⌊⌋ pr)
    where
    μL = renameEnv∼ (keep ηL) μ
    μR = renameEnv∼ (keep ηR) μ
    eL = λ {m₁} {n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w) →
      envComp (keepσL (leL e) (leR e) ηL ηR)
        (renameEnv∼-preserves (keep (emb (leL e))) μL) (envᴺ (keep ηL))
    eR = λ {m₁} {n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w) →
      envComp (keepσR (leL e) (leR e) ηL ηR)
        (renameEnv∼-preserves (keep (emb (leR e))) μR) (envᴺ (keep ηR))
    qL = λ {m₁} {n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w) →
      rename⇝-∘ _ _ _ (renameEnv∼-preserves (keep ηL) μ)
        (renameEnv∼-preserves (keep (emb (leL e))) μL) (at‼ (eL e))
        (keepσL (leL e) (leR e) ηL ηR) c
    qR = λ {m₁} {n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w) →
      rename⇝-∘ _ _ _ (renameEnv∼-preserves (keep ηR) μ)
        (renameEnv∼-preserves (keep (emb (leR e))) μR) (at‼ (eR e))
        (keepσR (leL e) (leR e) ηL ηR) c

  compat-ν : ∀ {Γ : TermCtx Δ} {L} → Sem Γ L (`∀ C)
    → Sem Γ (ν:= A ∙ L ⟨ c ⟩) B
  compat-ν sL k w ηL ηR γ γ′ pr g =
    ℰ-bind k (bodyᴺ ηL) (bodyᴺ ηR) (sL k w ηL ηR γ γ′ pr g)
      (bodyCont k pr)

------------------------------------------------------------------------
-- Type abstraction
------------------------------------------------------------------------

-- a variable of a shifted context
∋-⇑ : ∀ {Γ : TermCtx Δ} {x : ℕ} {A₁ : Ty (suc Δ)}
  → ⇑ᶜ Γ ∋ᶜ x ⦂ A₁ → Σ (Ty Δ) (λ A → (Γ ∋ᶜ x ⦂ A) × (A₁ ≡ ⇑ᵗ A))
∋-⇑ {Γ = A ∷ Γ} Z = A , (Z , refl)
∋-⇑ {Γ = A ∷ Γ} (S x∈) with ∋-⇑ x∈
∋-⇑ {Γ = A ∷ Γ} (S x∈) | A₀ , (y , eq) = A₀ , (S y , eq)

-- the names of a term under a type abstraction
ρᴺ-keep : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ρᴺ (keep ηL) (keep ηR) ≡ extᴵ (ρᴺ ηL ηR)
ρᴺ-keep ηL ηR =
  cong ((zero , zero) V.∷_)
    (sym (trans (map-tab _ _)
      (tabulate-cong (λ X →
        cong₂ _,_ (cong suc (wkFin-refl _)) (cong suc (wkFin-refl _))))))

𝒱-Λ : ∀ {Γ : TermCtx Δ} {V B} → Sem (⇑ᶜ Γ) V B
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) (`∀ B) (close ηL γ (Λ V)) (close ηR γ′ (Λ V))
𝒱-Λ sV zero w ηL ηR γ γ′ pr g = tt
𝒱-Λ {Γ = Γ} {V} {B} sV (suc k) w ηL ηR γ γ′ pr g =
  𝒱-Λ {Γ = Γ} {V} {B} sV k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr) (𝒢-down g)
  , up (λ {m′} {n′} w′ e r → clause w′ e r)
  where
  ρ = ρᴺ ηL ηR

  clause : ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w) r
    → ℰ (suc k) (newPair w′ r) (extᴵ (ρ ↑ᴵ e)) B
        (wkTm (leL e) (close ηL γ (Λ V)) •)
        (wkTm (leR e) (close ηR γ′ (Λ V)) •)
  clause w′ e r =
    stepBoth k β-Λ• β-Λ•
      (ℰ-cong eqB (sym (close-Λ (emb pL) ηL γ V))
        (sym (close-Λ (emb pR) ηR γ′ V))
        (sV k w₂ ηL₁ ηR₁ γ₁ γ₁′
          (pairedᴿ (subst (λ ρ₀ → Reads w₂ ρ₀ (store-lift (liftsᵗ _)))
            (sym eqB)
            (Reads-lift (Reads-⌊⌋ (Reads-wk e (readsᴺ pr))) (proj₁ r))))
          g₁))
    where
    pL = leL e
    pR = leR e
    w₂ = newPair ⌊ w′ ⌋ (proj₁ r)
    ηL₁ = keep (emb pL ∘↪ ηL)
    ηR₁ = keep (emb pR ∘↪ ηR)
    γ₁ : Subst _
    γ₁ x = ⇑ᵗᵐ (wkTm pL (γ x))
    γ₁′ : Subst _
    γ₁′ x = ⇑ᵗᵐ (wkTm pR (γ′ x))

    eqB : ρᴺ ηL₁ ηR₁ ≡ extᴵ (ρ ↑ᴵ e)
    eqB = trans (ρᴺ-keep (emb pL ∘↪ ηL) (emb pR ∘↪ ηR))
      (cong extᴵ (sym (ρᴺ-↑ e ηL ηR)))

    g₁ : 𝒢 k w₂ (ρᴺ ηL₁ ηR₁) (⇑ᶜ Γ) γ₁ γ₁′
    g₁ x∈′ with ∋-⇑ x∈′
    g₁ {x} x∈′ | A , (x∈ , refl) with g x∈
    g₁ {x} x∈′ | A , (x∈ , refl) | (∣ u ∣ , ∣ u′ ∣) , h =
      (∣ renameᵗᵐ-preserves-Value _ (renameᵗᵐ-preserves-Value _ u) ∣
       , ∣ renameᵗᵐ-preserves-Value _ (renameᵗᵐ-preserves-Value _ u′) ∣)
      , 𝒱-cong (sym eqB) refl refl (𝒱-shift k e (proj₁ r) ρ A h)

compat-Λ : ∀ {Γ : TermCtx Δ} {V B} → Value V → Sem (⇑ᶜ Γ) V B
  → Sem Γ (Λ V) (`∀ B)
compat-Λ {Γ = Γ} {V} {B} v sV k w ηL ηR γ γ′ pr g =
  ℰ-val k
    (Λ subst-preserves-Value (liftˢ γ)
      (renameᵗᵐ-preserves-Value (keep ηL) v))
    (Λ subst-preserves-Value (liftˢ γ′)
      (renameᵗᵐ-preserves-Value (keep ηR) v))
    (𝒱-Λ {Γ = Γ} {V} {B} sV k w ηL ηR γ γ′ pr g)
