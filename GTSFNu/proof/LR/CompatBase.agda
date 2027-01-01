module proof.LR.CompatBase where

-- File Charter:
--   * What every compatibility lemma uses (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas"):
--       - the fundamental lemma's interpretations move to every future
--         (`FundI-↑`) and extend by a paired or a left-only variable
--         (`FundI-pair`, `FundI-only`);
--       - related closing substitutions move to futures and down in the
--         stage (`𝒢-mono`, `𝒢-down`);
--       - a closed right term is typed in the world's right store
--         (`closeTyped`), from the open typing and the typed values;
--       - the function clause as `𝒱` (`𝒱⇒`, `⇒𝒱`), the base type clause
--         (`𝒱ι`), which compute only at a known direction.

open import Data.List using ([]; _∷_)
open import Data.Nat using (suc; _≤_; zero)
open import Data.Product using (_,_; Σ-syntax; _×_)
import Data.Fin as Fin
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; subst)
open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; _∘↪_; toRenameᵗ-∘)
open import CastTerms using (renameᵗᵐ; _⊢_⦂_; ⟨_,_,_⟩)
open import TermCtx using (renameCtx; TermCtx) renaming (_∋_⦂_ to _∋ᶜ_⦂_)
open import proof.TypeInTermSubst using (typing-renameᵗ;
  renameᵗᵐ-preserves-Value; StoreRename)
open import proof.TermInTermSubst using (SubstWf; typing-subst)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import Data.Empty using (⊥; ⊥-elim)
open import TyStore using (TyStore; _∋_⦂_; S-lift∋)
import TermCtx as TC
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Semantic
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Monotone using (𝒱-mono; 𝒱-down)
open import proof.LR.InterpProps using (Typedᴿ-≡)
open import proof.LR.Expression using (Typedᴿ-mono)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Typing the closed right term
------------------------------------------------------------------------

-- the right context of γ, at x
rightCtx-∋ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {x A B p}
  → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫ → rightCtx γ ∋ᶜ x ⦂ B
rightCtx-∋ Zᵖ = TC.Z
rightCtx-∋ (Sᵖ x∈) = TC.S (rightCtx-∋ x∈)

-- and its converse, after a renaming
rightCtx-∋⁻ : ∀ {Φ : Corr Δ Δ′} {Θ} (ρ : Δ′ ⇒ʳ Θ) (γ : PrecCtx Φ) {x T}
  → renameCtx ρ (rightCtx γ) ∋ᶜ x ⦂ T
  → Σ[ e ∈ PrecEntry Φ ] (γ ∋ᵖ x ⦂ e × T ≡ renameᵗ ρ (rightTy e))
rightCtx-∋⁻ ρ (e ∷ γ) TC.Z = e , Zᵖ , refl
rightCtx-∋⁻ ρ (e ∷ γ) (TC.S x∈) with rightCtx-∋⁻ ρ γ x∈
rightCtx-∋⁻ ρ (e ∷ γ) (TC.S x∈) | e′ , x∈′ , eq = e′ , Sᵖ x∈′ , eq

-- nothing is bound in Δ′'s store
lifts-empty : ∀ {Θ} {X : TyVar Θ} {A} → liftsᵗ Θ ∋ X ⦂ A → ⊥
lifts-empty {suc Θ} (S-lift∋ x∈ eq) = lifts-empty x∈

lifts-ren : ∀ {Θ Θ′} (ρ : Θ ⇒ʳ Θ′) (Σ : TyStore Θ′)
  → StoreRename ρ (liftsᵗ Θ) Σ
lifts-ren ρ Σ x∈ = ⊥-elim (lifts-empty x∈)

------------------------------------------------------------------------
-- The fundamental lemma's interpretations
------------------------------------------------------------------------

-- the right store variable of Y, read in the scope, along an extension
ιη-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {Δ′} (ηR : Δ′ ↪ᵗ storeR w) Y
  → toRenameᵗ (ρR e) (toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y))
    ≡ toRenameᵗ (ιʷ w′) (toRenameᵗ (ρS e ∘↪ ηR) Y)
ιη-↑ {w′ = w′} e ηR Y =
  trans (coh e (toRenameᵗ ηR Y))
    (cong (toRenameᵗ (ιʷ w′)) (sym (toRenameᵗ-∘ (ρS e) ηR Y)))

FundI-↑ : ∀ {Φ : Corr Δ Δ′} {w w′ : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → (e : w′ ⊒ w)
  → FundI Φ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e)
δl≡ (FundI-↑ {ηL = ηL} {δ = δ} f e) X =
  trans (δl-ren (ρL e) (ρR e) δ X)
    (trans (cong (renameᵗ (toRenameᵗ (ρL e))) (δl≡ f X))
      (cong ＇_ (sym (toRenameᵗ-∘ (ρL e) ηL X))))
δr≡ (FundI-↑ {ηR = ηR} {δ} f e) Y =
  trans (δr-ren (ρL e) (ρR e) δ Y)
    (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (δr≡ f Y))
      (cong ＇_ (ιη-↑ e ηR Y)))
tagP (FundI-↑ {w′ = w′} {ηL} {ηR} {δ} f e) {X} {Y} x =
  trans (cong (tag w′) (toRenameᵗ-∘ (ρL e) ηL X))
    (trans (tags≡ e (toRenameᵗ ηL X))
      (trans (cong (renE (ρL e) (ρR e)) (tagP f x))
        (trans (cong (λ E → tagE E _) (sym (leaf-ren (ρL e) (ρR e) δ X)))
          (cong (tagE (leaf (δ ↑ᴵ e) X)) (ιη-↑ e ηR Y)))))
tagO (FundI-↑ {w′ = w′} {ηL} {δ = δ} f e) {X} o =
  trans (cong (tag w′) (toRenameᵗ-∘ (ρL e) ηL X))
    (trans (tags≡ e (toRenameᵗ ηL X))
      (trans (cong (renE (ρL e) (ρR e)) (tagO f o))
        (sym (leaf-ren (ρL e) (ρR e) δ X))))
ok (FundI-↑ f e) = ⊨-ren (ρL e) (ρR e) (ok f)

-- one more variable, paired, read as the store variables of ηL₂ and ηR₂
-- at zero, with the entry E as its leaf
FundI-pair : ∀ {Φ : Corr Δ Δ′} {w ηL₁ ηR₁} {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL₁ ηR₁ δ₁
  → (ηL₂ : suc Δ ↪ᵗ ΔL w) (ηR₂ : suc Δ′ ↪ᵗ storeR w)
  → (∀ X → toRenameᵗ ηL₂ (Fin.suc X) ≡ toRenameᵗ ηL₁ X)
  → (∀ Y → toRenameᵗ ηR₂ (Fin.suc Y) ≡ toRenameᵗ ηR₁ Y)
  → (E : Entry (ΔL w) (ΔR w)) {β : TyVar (ΔR w)}
  → toRenameᵗ (ιʷ w) (toRenameᵗ ηR₂ Fin.zero) ≡ β
  → tag w (toRenameᵗ ηL₂ Fin.zero) ≡ tagE E β
  → name E ≡ toRenameᵗ ηL₂ Fin.zero
  → E ⦂ᴱ ＇ β
  → FundI (pair Φ) w ηL₂ ηR₂ (extPairI E (＇ β) δ₁)
δl≡ (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE) Fin.zero = cong ＇_ nE
δl≡ (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE) (Fin.suc X) =
  trans (δl≡ f X) (cong ＇_ (sym (hL X)))
δr≡ (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE) Fin.zero =
  cong ＇_ (sym eβ)
δr≡ (FundI-pair {w = w} f ηL₂ ηR₂ hL hR E eβ tE nE okE) (Fin.suc Y) =
  trans (δr≡ f Y) (cong (λ U → ＇ toRenameᵗ (ιʷ w) U) (sym (hR Y)))
tagP (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE) ↔-here =
  trans tE (cong (tagE E) (sym eβ))
tagP (FundI-pair {w = w} f ηL₂ ηR₂ hL hR E eβ tE nE okE)
    (↔-pair {X = X} {Y} x) =
  trans (cong (tag w) (hL X))
    (trans (tagP f x)
      (cong (λ U → tagE _ (toRenameᵗ (ιʷ w) U)) (sym (hR Y))))
tagO (FundI-pair {w = w} f ηL₂ ηR₂ hL hR E eβ tE nE okE)
    (only-pair {X = X} o) =
  trans (cong (tag w) (hL X)) (tagO f o)
pairs (ok (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE)) ↔-here =
  _ , refl , okE
pairs (ok (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE)) (↔-pair x) =
  pairs (ok f) x
onlys (ok (FundI-pair f ηL₂ ηR₂ hL hR E eβ tE nE okE)) (only-pair o) =
  onlys (ok f) o

-- one more variable, left-only, read as the store variable of ηL₂ at
-- zero, with the entry E as its leaf and its tag
FundI-only : ∀ {Φ : Corr Δ Δ′} {w ηL₁ ηR} {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL₁ ηR δ₁
  → (ηL₂ : suc Δ ↪ᵗ ΔL w)
  → (∀ X → toRenameᵗ ηL₂ (Fin.suc X) ≡ toRenameᵗ ηL₁ X)
  → (E : Entry (ΔL w) (ΔR w))
  → tag w (toRenameᵗ ηL₂ Fin.zero) ≡ E
  → name E ≡ toRenameᵗ ηL₂ Fin.zero
  → E ⦂ᴱ ★
  → FundI (only Φ) w ηL₂ ηR (extOnlyI E δ₁)
δl≡ (FundI-only f ηL₂ hL E tE nE okE) Fin.zero = cong ＇_ nE
δl≡ (FundI-only f ηL₂ hL E tE nE okE) (Fin.suc X) =
  trans (δl≡ f X) (cong ＇_ (sym (hL X)))
δr≡ (FundI-only f ηL₂ hL E tE nE okE) Y = δr≡ f Y
tagP (FundI-only {w = w} f ηL₂ hL E tE nE okE) (↔-only {X = X} x) =
  trans (cong (tag w) (hL X)) (tagP f x)
tagO (FundI-only f ηL₂ hL E tE nE okE) only-here = tE
tagO (FundI-only {w = w} f ηL₂ hL E tE nE okE) (only-only {X = X} o) =
  trans (cong (tag w) (hL X)) (tagO f o)
pairs (ok (FundI-only f ηL₂ hL E tE nE okE)) (↔-only x) = pairs (ok f) x
onlys (ok (FundI-only f ηL₂ hL E tE nE okE)) only-here = okE
onlys (ok (FundI-only f ηL₂ hL E tE nE okE)) (only-only o) = onlys (ok f) o

------------------------------------------------------------------------
-- Related closing substitutions
------------------------------------------------------------------------

-- typing at a right type, along an extension
typed-↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {Δ Δ′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (B : Ty Δ′) {V}
  → Typedᴿ w (substᵗ (δr δ) B) V
  → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) B) (renameᵗᵐ (ρS e) V)
typed-↑ e {δ = δ} B t =
  Typedᴿ-≡ (ren-rights (ρR e) (rights δ) B) (Typedᴿ-mono e t)

𝒢-mono : ∀ d n {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {w w′ : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR} → (e : w′ ⊒ w)
  → 𝒢 d n γ w δ σL σR
  → 𝒢 d n γ w′ (δ ↑ᴵ e) (λ x → renameᵗᵐ (ρL e) (σL x))
      (λ x → renameᵗᵐ (ρS e) (σR x))
𝒢-mono d n {δ = δ} e G {x} {A} {B} {p} x∈ with G x∈
𝒢-mono d n {δ = δ} e G {x} {A} {B} {p} x∈ | vl , vr , t , r =
  renameᵗᵐ-preserves-Value (ρL e) vl , renameᵗᵐ-preserves-Value (ρS e) vr ,
  typed-↑ e {δ = δ} B t , 𝒱-mono d n p e r

𝒢-down : ∀ d {n n′} → n′ ≤ n → ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ}
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR}
  → 𝒢 d n γ w δ σL σR → 𝒢 d n′ γ w δ σL σR
𝒢-down d le G {p = p} x∈ with G x∈
𝒢-down d le G {p = p} x∈ | vl , vr , t , r =
  vl , vr , t , 𝒱-down d le p _ r

------------------------------------------------------------------------
-- Typing the closed right term
------------------------------------------------------------------------

-- a right type read through the fundamental lemma's interpretation
δr-ty : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → (B : Ty Δ′)
  → substᵗ (δr δ) B
    ≡ renameᵗ (toRenameᵗ (ιʷ w)) (renameᵗ (toRenameᵗ ηR) B)
δr-ty {w = w} {ηR = ηR} f B =
  trans (substᵗ-cong B (δr≡ f))
    (trans (subst-varᵗ (λ Y → toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) B)
      (sym (renameᵗ-comp (toRenameᵗ ηR) (toRenameᵗ (ιʷ w)) B)))

closeTyped : ∀ d n {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {w ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {σL σR} {M′ B}
  → ⟨ Δ′ , liftsᵗ Δ′ , rightCtx γ ⟩ ⊢ M′ ⦂ B
  → FundI Φ w ηL ηR δ → 𝒢 d n γ w δ σL σR
  → Typedᴿ w (substᵗ (δr δ) B) (close ηR σR M′)
closeTyped d n {γ = γ} {w} {ηR = ηR} {σR = σR} {B = B} t f G =
  typedᴿ (renameᵗ (toRenameᵗ ηR) B) (δr-ty f B)
    (typing-subst wf
      (typing-renameᵗ {rho = ηR} (lifts-ren (toRenameᵗ ηR) (ΣR w)) t))
  where
  wf : SubstWf (storeR w) (ΣR w) (renameCtx (toRenameᵗ ηR) (rightCtx γ))
    [] σR
  wf x∈ with rightCtx-∋⁻ (toRenameᵗ ηR) γ x∈
  wf x∈ | ⟪ A₀ , B₀ , p₀ ⟫ , y∈ , refl with G y∈
  wf x∈ | ⟪ A₀ , B₀ , p₀ ⟫ , y∈ , refl | vl , vr , typedᴿ T₀ eq t₀ , r =
    subst (λ T → ⟨ storeR w , ΣR w , [] ⟩ ⊢ σR _ ⦂ T)
      (renameᵗ-injective (toRenameᵗ-injective (ιʷ w))
        (trans (sym eq) (δr-ty f B₀)))
      t₀
