{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatCast (res : Resizing) where

-- File Charter:
--   * The compatibility lemma for casts (notes/parametricity.md,
--     Section 8): `compat-⟨⟩ : Sem Γ M A → (c : μ ⊢ A ∼ B)
--     → Sem Γ (M ⟨ c ⟩) B`, for a cast at any mode environment.
--   * The closing renames the cast's type variables to name pairs; as a
--     closing environment that is the renaming (`subst-ren`).  Every
--     variable is a name pair paired in the world (`Paired`), so the
--     hypotheses `Reads` hold (`readsᴺ`) and the cast lemma applies.

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Vec using (lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)

open import Types
open import Consistency
open import CastTerms
open import TermCtx using (TermCtx)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Bind res using (ℰ-bind)
open import proof.Param.Compat res
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (Cont-≅)
open import proof.Param.CastLemma res using (cast-lemma)
open import proof.LR.Frame using (cast)
open import proof.LR.Semantic using (close)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅-sym; !-≅; ？-≅;
  subst-ren; renAfter; idE)

open SubstEnv∼

private
  variable
    Δ k m n : ℕ

-- the closing at a renaming
renE : ∀ {μ : Env∼ Δ} (η : Δ ↪ᵗ m)
  → SubstEnv∼ μ (renameEnv∼ η μ) (λ X → ＇ toRenameᵗ η X)
renE {μ = μ} η =
  renAfter {ν′ = renameEnv∼ η μ} (toRenameᵗ η) (renameEnv∼-preserves η μ)
    idE

-- the cast lemma's hypotheses at the name pairs of a term
readsᴺ : ∀ {μ : Env∼ Δ} {w : World k m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  → Paired w ηL ηR → Reads w (ρᴺ ηL ηR) (renE {μ = μ} ηL) (renE ηR)
readsᴺ {Δ = Δ} {m = m} {n = n} {μ = μ} {w = w} {ηL} {ηR} pr = record
  { eqL = λ X → cong entryL (sym (lookup∘tabulate fN X))
  ; eqR = λ X → cong entryR (sym (lookup∘tabulate fN X))
  ; reflL = λ X → refl-id
  ; reflR = λ X → refl-id
  ; tags = λ X ne → tag (lookup∘tabulate fN X) (proj₂ (pairedAt pr X))
      (tl ηL X) (tl ηR X) (fl ηL X) (fl ηR X) }
  where
  fN : Fin Δ → Entry m n
  fN X = nameE (toRenameᵗ ηL X) (toRenameᵗ ηR X)
  tl : ∀ {Θ} (η : Δ ↪ᵗ Θ) X {u} (e : μ ‼ X ≡ u) (t : VarTo★ u)
    → TagTo (toW (renE {μ = μ} η) X e t) (toRenameᵗ η X)
  tl η X e to★-dynamic =
    X∼★ᵍ (trans (renameEnv∼-preserves η μ X) e) , !-≅ hrefl
  tl η X e to★-cross =
    X∼★ᶜ (trans (renameEnv∼-preserves η μ X) e) , !-≅ hrefl
  fl : ∀ {Θ} (η : Δ ↪ᵗ Θ) X {u} (e : μ ‼ X ≡ u) (t : ★ToVar u)
    → TagFrom (fromW (renE {μ = μ} η) X e t) (toRenameᵗ η X)
  fl η X e from★-dynamic =
    ★∼Xᵍ (trans (renameEnv∼-preserves η μ X) e) , ？-≅ hrefl
  fl η X e from★-cross =
    ★∼Xᶜ (trans (renameEnv∼-preserves η μ X) e) , ？-≅ hrefl

compat-⟨⟩ : ∀ {Γ : TermCtx Δ} {M A B} {μ : Env∼ Δ} → Sem Γ M A
  → (c : μ ⊢ A ∼ B) → Sem Γ (M ⟨ c ⟩) B
compat-⟨⟩ {μ = μ} sM c k w ηL ηR γ γ′ pr g =
  ℰ-bind k (cast _) (cast _) (sM k w ηL ηR γ γ′ pr g)
    (Cont-≅ (≅-sym (subst-ren (toRenameᵗ ηL) (renameEnv∼-preserves ηL μ) c))
      (≅-sym (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR μ) c))
      (castCont c (cast-lemma c) k (readsᴺ pr)))
