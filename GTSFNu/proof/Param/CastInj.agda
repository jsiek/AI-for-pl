{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastInj (res : Resizing) where

-- File Charter:
--   * The cases `c !` and `？ c` of the parametricity cast lemma
--     (notes/parametricity.md, Section 7).
--   * If c is the identity at the ground then the cast is a tag
--     (a value) or an untag (`CastTag`).  Otherwise the cast steps on
--     both sides (`ground`, `expand`), because renaming keeps c's two
--     types apart (`srcNe`, `tgtNe`), and the lemma for c composes with
--     the tag or the untag.

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Types
open import TyStore using (TyStore)
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.CastVar res
open import proof.Param.CastTag res
open import proof.LR.Frame using (cast)
open import proof.TypeSafety.Progress using (to-ground⇝; from-ground⇝;
  same; other)

open Resizing.Resizing res

private
  variable
    Δ k m n m₀ : ℕ

------------------------------------------------------------------------
-- The tag and the untag at a renamed ground
------------------------------------------------------------------------

tagG : ∀ {μ : Env∼ Δ} {G} {π : Δ ⇒ʳ m₀} {μ₀ : Env∼ m₀}
  → Ground G → μ ⊢ G ∼★ → EnvAt π μ₀ μ → μ₀ ⊢ renameᵗ π G ⇝ ★
tagG {π = π} Gᵍ g e =
  _! ⦃ renameGround π Gᵍ ⦄ ⦃ rename∼★ π (at‼ e) g ⦄
    ⌈ idᵍ (renameGround π Gᵍ) ⌉ ⦃ renameNonStar π (ground-nonstar Gᵍ) ⦄

prjG : ∀ {μ : Env∼ Δ} {G} {π : Δ ⇒ʳ m₀} {μ₀ : Env∼ m₀}
  → Ground G → μ ⊢★∼ G → EnvAt π μ₀ μ → μ₀ ⊢ ★ ⇝ renameᵗ π G
prjG {π = π} Gᵍ s e =
  ？_ ⦃ renameGround π Gᵍ ⦄ ⦃ rename★∼ π (at‼ e) s ⦄
    ⌈ idᵍ (renameGround π Gᵍ) ⌉ ⦃ renameNonStar π (ground-nonstar Gᵍ) ⦄

module _ {μ : Env∼ Δ} {ρ : Interp Δ m n} {μL : Env∼ m} {μR : Env∼ n}
    (eL : EnvAt (σL ρ) μL μ) (eR : EnvAt (σR ρ) μR μ) where

  tagCont : ∀ k {w : World k m n} {G} (Gᵍ : Ground G) (g : μ ⊢ G ∼★)
    → Cont k w ρ G ★ (cast (tagG Gᵍ g eL)) (cast (tagG Gᵍ g eR))
  tagCont k (‵ ι) ι∼★ = tagContι k
  tagCont k ★⇒★ ⇒∼★ = tagCont⇒ k
  tagCont k ∀★ ∀∼★ = tagCont∀ k
  tagCont k (＇ X) g = tagContN k _ _

  untagG : ∀ k {w : World k m n} {S : TyStore Δ} → Reads w ρ S
    → ∀ {G} (Gᵍ : Ground G) (s : μ ⊢★∼ G) {V V′}
    → Value V → Value V′ → 𝒱 k w ρ ★ V V′
    → ℰ k w ρ G (V ⟨ prjG Gᵍ s eL ⟩) (V′ ⟨ prjG Gᵍ s eR ⟩)
  untagG k rd (‵ ι) ★∼ι v v′ h = untagι k v v′ h
  untagG k rd ★⇒★ ★∼⇒ v v′ h = untag⇒ k v v′ h
  untagG k rd ∀★ ★∼∀ v v′ h = untag∀ k v v′ h
  untagG k rd (＇ X) s v v′ h =
    nameFromℰ k _ _ (proj₂ (Reads.pairs rd X)) v v′ h

  injSame : ∀ k {w : World k m n} {G} (Gᵍ : Ground G) (g : μ ⊢ G ∼★)
    (Gns : NonStar G) {V V′} → Value V → Value V′ → 𝒱 k w ρ G V V′
    → ℰ k w ρ ★
        (V ⟨ ren⇝ eL (_! ⦃ Gᵍ ⦄ ⦃ g ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Gns ⦄) ⟩)
        (V′ ⟨ ren⇝ eR (_! ⦃ Gᵍ ⦄ ⦃ g ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Gns ⦄) ⟩)
  injSame k (‵ ι) ι∼★ nonstar-ι v v′ h =
    ℰ-val k (v 《 inj 》) (v′ 《 inj 》) (tag𝒱ι k h)
  injSame k ★⇒★ ⇒∼★ nonstar-⇒ v v′ h =
    ℰ-val k (v 《 inj 》) (v′ 《 inj 》) (tag𝒱⇒ k h)
  injSame k ∀★ ∀∼★ nonstar-∀ v v′ h =
    ℰ-val k (v 《 inj 》) (v′ 《 inj 》) (tag𝒱∀ k h)
  injSame k (＇ X) g nonstar-X v v′ h =
    ℰ-val k (injN v) (injN v′) (tag𝒱N k refl refl _ _ h)

  prjSame : ∀ k {w : World k m n} {S : TyStore Δ} → Reads w ρ S
    → ∀ {G} (Gᵍ : Ground G) (s : μ ⊢★∼ G) (Gns : NonStar G) {V V′}
    → Value V → Value V′ → 𝒱 k w ρ ★ V V′
    → ℰ k w ρ G
        (V ⟨ ren⇝ eL (？_ ⦃ Gᵍ ⦄ ⦃ s ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Gns ⦄) ⟩)
        (V′ ⟨ ren⇝ eR (？_ ⦃ Gᵍ ⦄ ⦃ s ⦄ ⌈ idᵍ Gᵍ ⌉ ⦃ Gns ⦄) ⟩)
  prjSame k rd (‵ ι) s nonstar-ι = untagG k rd (‵ ι) s
  prjSame k rd ★⇒★ s nonstar-⇒ = untagG k rd ★⇒★ s
  prjSame k rd ∀★ s nonstar-∀ = untagG k rd ∀★ s
  prjSame k rd (＇ X) s nonstar-X = untagG k rd (＇ X) s

------------------------------------------------------------------------
-- The cases
------------------------------------------------------------------------

caseInj : ∀ {μ : Env∼ Δ} {S : TyStore Δ} {A G} ⦃ Gᵍ : Ground G ⦄
  ⦃ G∼★ : μ ⊢ G ∼★ ⦄ {c : μ ⊢ A ⇝ G} ⦃ Ans : NonStar A ⦄
  → CastLemma S c → CastLemma S (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄)
caseInj ih zero w ρ rd eL eR v v′ h = tt
caseInj ⦃ Gᵍ ⦄ ⦃ g ⦄ {c} ⦃ Ans ⦄ ih (suc k) w ρ rd eL eR v v′ h
    with to-ground⇝ Gᵍ g c
caseInj ⦃ Gᵍ ⦄ ⦃ g ⦄ {c} ⦃ Ans ⦄ ih (suc k) w ρ rd eL eR v v′ h
    | same = injSame eL eR (suc k) Gᵍ g Ans v v′ h
caseInj {A = A} ⦃ Gᵍ ⦄ ⦃ g ⦄ {c} ⦃ Ans ⦄ ih (suc k) w ρ rd eL eR v v′ h
    | other ne =
  stepBoth k
    (ground ⦃ Gᵍ = _ ⦄ ⦃ G∼★ = _ ⦄ ⦃ Ans = _ ⦄
      ⦃ Gns = renameNonStar _ (ground-nonstar Gᵍ) ⦄ v
      (srcNe eL Gᵍ g c ne))
    (ground ⦃ Gᵍ = _ ⦄ ⦃ G∼★ = _ ⦄ ⦃ Ans = _ ⦄
      ⦃ Gns = renameNonStar _ (ground-nonstar Gᵍ) ⦄ v′
      (srcNe eR Gᵍ g c ne))
    (ℰ-bind k (cast _) (cast _)
      (ih k ⌊ w ⌋ ρ (Reads-⌊⌋ rd) eL eR v v′ (𝒱-down A h))
      (tagCont eL eR k Gᵍ g))

caseProj : ∀ {μ : Env∼ Δ} {S : TyStore Δ} {G B} ⦃ Gᵍ : Ground G ⦄
  ⦃ ★∼G : μ ⊢★∼ G ⦄ {c : μ ⊢ G ⇝ B} ⦃ Bns : NonStar B ⦄
  → CastLemma S c → CastLemma S (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄)
caseProj ih zero w ρ rd eL eR v v′ h = tt
caseProj ⦃ Gᵍ ⦄ ⦃ s ⦄ {c} ⦃ Bns ⦄ ih (suc k) w ρ rd eL eR v v′ h
    with from-ground⇝ Gᵍ s c
caseProj ⦃ Gᵍ ⦄ ⦃ s ⦄ {c} ⦃ Bns ⦄ ih (suc k) w ρ rd eL eR v v′ h
    | same = prjSame eL eR (suc k) rd Gᵍ s Bns v v′ h
caseProj ⦃ Gᵍ ⦄ ⦃ s ⦄ {c} ⦃ Bns ⦄ ih (suc k) w ρ rd eL eR v v′ h
    | other ne =
  stepBoth k
    (expand ⦃ Gᵍ = _ ⦄ ⦃ ★∼G = _ ⦄ ⦃ Bns = _ ⦄
      ⦃ Gns = renameNonStar _ (ground-nonstar Gᵍ) ⦄ v
      (λ eq → tgtNe eL Gᵍ s c ne (sym eq)))
    (expand ⦃ Gᵍ = _ ⦄ ⦃ ★∼G = _ ⦄ ⦃ Bns = _ ⦄
      ⦃ Gns = renameNonStar _ (ground-nonstar Gᵍ) ⦄ v′
      (λ eq → tgtNe eR Gᵍ s c ne (sym eq)))
    (ℰ-bind k (cast _) (cast _)
      (untagG eL eR k (Reads-⌊⌋ rd) Gᵍ s v v′ (𝒱-down ★ h))
      (castCont c ih k (Reads-⌊⌋ rd) eL eR))
