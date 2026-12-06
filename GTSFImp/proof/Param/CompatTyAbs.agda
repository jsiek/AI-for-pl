{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CompatTyAbs (res : Resizing) where

-- File Charter:
--   * The compatibility lemma for type abstraction
--     (notes/parametricity.md, Section 8, step 2):
--     `compat-Λ : Value V → Sem (⇑ᶜ Γ) V B → Sem Γ (Λ V) (`∀ B)`.
--   * In the `∀` clause at w′, T, T′, R both sides step by `β-Λ`,
--     allocating one name each; the world pairs the two new names with
--     the relation `PairRel T T′ R`; the body is related under the name
--     pair (`Sem` at the body's closing, with the context's values
--     moved by `mono𝒱` and `𝒱-ren`); the two reveals of the new names
--     then move the name pair to `sem T T′ R` (`rev2ℰ`).

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.List as L
open import Data.Vec using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (tabulate-cong)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; keep; skip; id↪ᵗ; toRenameᵗ)
open import CastTerms hiding (subst)
open import Reduction
open import Conversion using (〖_,_↑_〗)
open import TermCtx using (TermCtx; _∋_⦂_; Z; S; renameCtx; ⇑ᶜ)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Pairs res
open import proof.Param.Compat res
open import proof.Param.Ren res
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk; wkTy-s)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.LR.Semantic using (close)
open import proof.LR.CompatSubst using (close-Λ)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst
  using (renameᵗᵐ-preserves-Value; toRename-id-eq)
open import proof.TermInTermSubst using (subst-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ Δ′ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

P1 : m ≼ suc m
P1 = ≼-step ≼-refl

-- a variable of a renamed context
∋-ren : (π : Δ ⇒ʳ Δ′) {Γ : TermCtx Δ} {x : ℕ} {A₁ : Ty Δ′}
  → renameCtx π Γ ∋ x ⦂ A₁
  → Σ (Ty Δ) (λ A → (Γ ∋ x ⦂ A) × (A₁ ≡ renameᵗ π A))
∋-ren π {A L.∷ Γ} Z = A , (Z , refl)
∋-ren π {A L.∷ Γ} (S x∈) with ∋-ren π x∈
∋-ren π {A L.∷ Γ} (S x∈) | A₀ , (y , eq) = A₀ , (S y , eq)

-- the name pairs under a binder: the new pair, then the old ones
ρᴺ-keep : (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ρᴺ (keep ηL) (keep ηR) ≡ nameE zero zero ∷ wkᴵ P1 P1 (ρᴺ ηL ηR)
ρᴺ-keep ηL ηR =
  cong (nameE zero zero ∷_)
    (sym (trans (map-tab (wkEntry P1 P1) _)
      (tabulate-cong (λ X →
        trans (nameE-wk P1 P1 (toRenameᵗ ηL X) (toRenameᵗ ηR X))
          (cong₂ nameE (cong suc (toRename-id-eq (toRenameᵗ ηL X)))
            (cong suc (toRename-id-eq (toRenameᵗ ηR X))))))))

-- the reveal's target type is the ∀ clause's annotation
annBody : (ρ : Interp Δ m n) (B : Ty (suc Δ))
  → substᵗ (σL (nameE zero zero ∷ wkᴵ P1 P1 ρ)) B
    ≡ substᵗ (extsᵗ (σL ρ)) B
annBody ρ B = substᵗ-cong B f
  where
  f : ∀ X → σL (nameE zero zero ∷ wkᴵ P1 P1 ρ) X ≡ extsᵗ (σL ρ) X
  f zero = refl
  f (suc X) = trans (σL-wk P1 P1 ρ X) (wkTy-s (σL ρ X))

annBodyR : (ρ : Interp Δ m n) (B : Ty (suc Δ))
  → substᵗ (σR (nameE zero zero ∷ wkᴵ P1 P1 ρ)) B
    ≡ substᵗ (extsᵗ (σR ρ)) B
annBodyR ρ B = substᵗ-cong B f
  where
  f : ∀ X → σR (nameE zero zero ∷ wkᴵ P1 P1 ρ) X ≡ extsᵗ (σR ρ) X
  f zero = refl
  f (suc X) = trans (σR-wk P1 P1 ρ X) (wkTy-s (σR ρ X))

------------------------------------------------------------------------
-- Λ
------------------------------------------------------------------------

𝒱-Λ : ∀ {Γ : TermCtx Δ} {V B} → Value V → Sem (⇑ᶜ Γ) V B
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) (`∀ B) (close ηL γ (Λ V)) (close ηR γ′ (Λ V))
𝒱-Λ v sV zero w ηL ηR γ γ′ pr g = tt
𝒱-Λ {Γ = Γ} {V} {B} v sV (suc k) {m} {n} w ηL ηR γ γ′ pr g =
  𝒱-Λ {Γ = Γ} {V} {B} v sV k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr) (𝒢-down g)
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
          (cong₂ (λ S C → bL′ ↑ 〖 zero , S ↑ C 〗)
            (wkTy-s T) (annBody (ρ ↑ᴵ e) B))
          (cong₂ (λ S C → bR′ ↑ 〖 zero , S ↑ C 〗)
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

    -- the world after both allocations, with the new names paired
    w₀ : World k (suc m′) n′
    w₀ = allocL ⌊ w′ ⌋
    r : Rel k
    r = restrictS (PairRel T T′ R) (PairRel-kripke T T′ κ) k
    w₂ : World k (suc m′) (suc n′)
    w₂ = pairW (allocR w₀) zero zero r (fresh-new ⌊ w′ ⌋)
    e₁ : w₂ ⊒ w₀
    e₁ = ⊒-trans (⊒-pair {α = zero} {α′ = zero}) ⊒-allocR
    e₃ : w₂ ⊒ ⌊ w ⌋
    e₃ = ⊒-trans e₁ (⊒-trans ⊒-allocL ⌊ e ⌋ᵉ)

    -- the other variables' entries, after both allocations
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

    -- the body's closing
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

    -- the new names are paired, the old ones are moved along e₃
    pr₁ : Paired w₂ ηL₁ ηR₁
    pr₁ = paired pa
      where
      pa : ∀ X → Σ (Rel k) (PairIn w₂ (toRenameᵗ ηL₁ X) (toRenameᵗ ηR₁ X))
      pa zero = r , here
      pa (suc X) =
        proj₁ (pairedAt (Paired-⌊⌋ pr) X)
        , subst₂ (λ a b → PairIn w₂ a b (proj₁ (pairedAt (Paired-⌊⌋ pr) X)))
            (cong suc (sym (toRenameᵗ-∘ (emb pL) ηL X)))
            (cong suc (sym (toRenameᵗ-∘ (emb pR) ηR X)))
            (PairIn-wk e₃ (proj₂ (pairedAt (Paired-⌊⌋ pr) X)))

    body : ℰ k w₂ (nameE zero zero ∷ ρr) B bL′ bR′
    body = ℰ-cong eqB (sym (close-Λ (emb pL) ηL γ V))
      (sym (close-Λ (emb pR) ηR γ′ V))
      (sV k w₂ ηL₁ ηR₁ γ₁ γ₁′ pr₁ g₁)

compat-Λ : ∀ {Γ : TermCtx Δ} {V B} → Value V → Sem (⇑ᶜ Γ) V B
  → Sem Γ (Λ V) (`∀ B)
compat-Λ {Γ = Γ} {V} {B} v sV k w ηL ηR γ γ′ pr g =
  ℰ-val k
    (Λ subst-preserves-Value (liftˢ γ)
      (renameᵗᵐ-preserves-Value (keep ηL) v))
    (Λ subst-preserves-Value (liftˢ γ′)
      (renameᵗᵐ-preserves-Value (keep ηR) v))
    (𝒱-Λ {Γ = Γ} {V} {B} v sV k w ηL ηR γ γ′ pr g)
