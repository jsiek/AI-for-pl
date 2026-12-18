{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastTag (res : Resizing) where

-- File Charter:
--   * Injections into ★ and projections out of it, at a store
--     (notes/parametricity.md, Section 7), for the cases `c !` and
--     `？ c` of the parametricity cast lemma.
--   * Tagging related values at a ground gives related values at ★
--     (`tag𝒱ι`, ...); at a type variable X the tag is at X's name, and
--     the payloads are related exactly as `𝒱⟦X⟧` relates the values
--     (`tag𝒱N`).  Untagging related values at ★ gives related
--     expressions (`untagι`, ...); at X, the partial bijection of the
--     world's pairs makes both sides succeed or both blame
--     (`nameFromℰ`).
--   * A renaming keeps a cast's two types apart, when the cast's
--     modes allow a tag at its ground (`srcNe`, `tgtNe`): two variables
--     renamed to one name would give that name two modes.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary using (yes; no)

open import Types
open import Primitives using (Const; constTy)
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (Cont)
open import proof.Param.Ren res using (_⇔_; mkPt; 𝒱-ren)
open import proof.Param.Pairs res using (partnerL; partnerR)
open import proof.Param.CastVar res
open import proof.LR.Frame using (cast)
open import proof.TypeSafety.Progress using (sealed-not-tagged;
  sealed-not-projected)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

------------------------------------------------------------------------
-- Tags and projections at a store
------------------------------------------------------------------------

tagι : ∀ {μ : Env∼ m} {ι} → μ ⊢ ‵ ι ⇝ ★
tagι {ι = ι} = _! ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ (id (‵ ι)) ⦃ Ans = nonstar-ι ⦄

tag⇒ : ∀ {μ : Env∼ m} → μ ⊢ ★ ⇒ ★ ⇝ ★
tag⇒ = _! ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ (id ★ ↦ id ★) ⦃ Ans = nonstar-⇒ ⦄

tag∀ : ∀ {μ : Env∼ m} → μ ⊢ `∀ ★ ⇝ ★
tag∀ = _! ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ (∀ᶜ (id ★)) ⦃ Ans = nonstar-∀ ⦄

-- the injection of the name α
tagN : ∀ {μ : Env∼ m} (α : Fin m) → μ ⊢ ＇ α ∼★ → μ ⊢ ＇ α ⇝ ★
tagN α g = _! ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ (id (＇ α)) ⦃ Ans = nonstar-X ⦄

injN : ∀ {μ : Env∼ m} {α : Fin m} {g : μ ⊢ ＇ α ∼★} {W : Term m}
  → Value W → Value (W ⟨ tagN α g ⟩)
injN {α = α} {g} w = w 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》

prjι : ∀ {μ : Env∼ m} {ι} → μ ⊢ ★ ⇝ ‵ ι
prjι {ι = ι} = ？_ ⦃ Gᵍ = ‵ ι ⦄ ⦃ ★∼G = ★∼ι ⦄ (id (‵ ι)) ⦃ Bns = nonstar-ι ⦄

prj⇒ : ∀ {μ : Env∼ m} → μ ⊢ ★ ⇝ ★ ⇒ ★
prj⇒ = ？_ ⦃ Gᵍ = ★⇒★ ⦄ ⦃ ★∼G = ★∼⇒ ⦄ (id ★ ↦ id ★) ⦃ Bns = nonstar-⇒ ⦄

prj∀ : ∀ {μ : Env∼ m} → μ ⊢ ★ ⇝ `∀ ★
prj∀ = ？_ ⦃ Gᵍ = ∀★ ⦄ ⦃ ★∼G = ★∼∀ ⦄ (∀ᶜ (id ★)) ⦃ Bns = nonstar-∀ ⦄

prjN : ∀ {μ : Env∼ m} (α : Fin m) → μ ⊢★∼ ＇ α → μ ⊢ ★ ⇝ ＇ α
prjN α g = ？_ ⦃ Gᵍ = ＇ α ⦄ ⦃ ★∼G = g ⦄ (id (＇ α)) ⦃ Bns = nonstar-X ⦄

------------------------------------------------------------------------
-- Closed types
------------------------------------------------------------------------

-- a closed type reads alike under every interpretation
closed : ∀ k {w : World k m n} {ρ : Interp Δ m n} (A : Ty 0) {V V′}
  → 𝒱 k w ∅ᴵ A V V′ ⇔ 𝒱 k w ρ (renameᵗ (λ ()) A) V V′
closed k A = 𝒱-ren k (λ ()) (mkPt (λ ())) A

𝒱-$ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι κ}
  → constTy {0} κ ≐ ‵ ι → 𝒱 k w ρ (‵ ι) ($ κ) ($ κ)
𝒱-$ zero t = tt
𝒱-$ (suc k) {κ = κ} t = 𝒱-$ k t , (κ , (refl , (refl , t)))

------------------------------------------------------------------------
-- Tagging
------------------------------------------------------------------------

tag𝒱ι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR} {V V′}
  → 𝒱 k w ρ (‵ ι) V V′
  → 𝒱 k w ρ ★ (V ⟨ tagι {μ = μL} {ι = ι} ⟩) (V′ ⟨ tagι {μ = μR} {ι = ι} ⟩)
tag𝒱ι zero h = tt
tag𝒱ι (suc k) {ι = ι} (h₀ , (κ , (refl , (refl , t)))) =
  tag𝒱ι k h₀
  , (inj-view (‵ ι) ι∼★ nonstar-ι ($ κ) refl
    , (inj-view (‵ ι) ι∼★ nonstar-ι ($ κ) refl
      , (refl , (κ , (refl , (refl , t))))))

tag𝒱⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → 𝒱 k w ρ (★ ⇒ ★) V V′
  → 𝒱 k w ρ ★ (V ⟨ tag⇒ {μ = μL} ⟩) (V′ ⟨ tag⇒ {μ = μR} ⟩)
tag𝒱⇒ zero h = tt
tag𝒱⇒ (suc k) {V = V} {V′} (h₀ , hf) =
  tag𝒱⇒ k h₀
  , (inj-view ★⇒★ ⇒∼★ nonstar-⇒ V refl
    , (inj-view ★⇒★ ⇒∼★ nonstar-⇒ V′ refl
      , snd (closed k (★ ⇒ ★)) h₀))

tag𝒱∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → 𝒱 k w ρ (`∀ ★) V V′
  → 𝒱 k w ρ ★ (V ⟨ tag∀ {μ = μL} ⟩) (V′ ⟨ tag∀ {μ = μR} ⟩)
tag𝒱∀ zero h = tt
tag𝒱∀ (suc k) {V = V} {V′} (h₀ , hf) =
  tag𝒱∀ k h₀
  , (inj-view ∀★ ∀∼★ nonstar-∀ V refl
    , (inj-view ∀★ ∀∼★ nonstar-∀ V′ refl
      , snd (closed k (`∀ ★)) h₀))

tag𝒱N : ∀ k {w : World k m n} {ρ : Interp Δ m n} {X} {α α′} {μL μR}
  → α ≡ σL ρ X → α′ ≡ σR ρ X
  → (gL : μL ⊢ ＇ α ∼★) (gR : μR ⊢ ＇ α′ ∼★) → ∀ {V V′}
  → 𝒱 k w ρ (＇ X) V V′
  → 𝒱 k w ρ ★ (V ⟨ tagN α gL ⟩) (V′ ⟨ tagN α′ gR ⟩)
tag𝒱N zero eL eR gL gR h = tt
tag𝒱N (suc k) refl refl gL gR {V} {V′} (h₀ , s) =
  tag𝒱N k refl refl gL gR h₀
  , (inj-view (＇ _) gL nonstar-X V refl
    , (inj-view (＇ _) gR nonstar-X V′ refl , s))

tagContι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR}
  → Cont k w ρ (‵ ι) ★ (cast (tagι {μ = μL} {ι = ι}))
      (cast (tagι {μ = μR} {ι = ι}))
tagContι zero = tt
tagContι (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-ι ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-ι ⦄ 》) (tag𝒱ι (suc k) h))
  , tagContι k

tagCont⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR}
  → Cont k w ρ (★ ⇒ ★) ★ (cast (tag⇒ {μ = μL})) (cast (tag⇒ {μ = μR}))
tagCont⇒ zero = tt
tagCont⇒ (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》) (tag𝒱⇒ (suc k) h))
  , tagCont⇒ k

tagCont∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR}
  → Cont k w ρ (`∀ ★) ★ (cast (tag∀ {μ = μL})) (cast (tag∀ {μ = μR}))
tagCont∀ zero = tt
tagCont∀ (suc k) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (u 《 inj ⦃ Gns = nonstar-∀ ⦄ 》)
         (u′ 《 inj ⦃ Gns = nonstar-∀ ⦄ 》) (tag𝒱∀ (suc k) h))
  , tagCont∀ k

tagContN : ∀ k {w : World k m n} {ρ : Interp Δ m n} {X} {μL μR}
  (gL : μL ⊢ ＇ σL ρ X ∼★) (gR : μR ⊢ ＇ σR ρ X ∼★)
  → Cont k w ρ (＇ X) ★ (cast (tagN (σL ρ X) gL))
      (cast (tagN (σR ρ X) gR))
tagContN zero gL gR = tt
tagContN (suc k) {ρ = ρ} {X} gL gR =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ h →
       ℰ-val (suc k) (injN u) (injN u′)
         (tag𝒱N (suc k) (wkL (leL e) (leR e) ρ X)
           (wkR (leL e) (leR e) ρ X) _ _ h))
  , tagContN k gL gR

------------------------------------------------------------------------
-- Untagging
------------------------------------------------------------------------

-- the grounds of two related injections agree
data SameG {m n} : ∀ {G : Ty m} {G′ : Ty n} → Ground G → Ground G′
    → Set where
  sι : ∀ {ι ι′} → SameG (‵ ι) (‵ ι′)
  s⇒ : SameG ★⇒★ ★⇒★
  s∀ : SameG ∀★ ∀★
  s＇ : ∀ {b b′} → SameG (＇ b) (＇ b′)

sameG : ∀ {k} {w : World (suc k) m n} {G : Ty m} {G′ : Ty n}
  (g : Ground G) (g′ : Ground G′) {W W′}
  → payload k w g g′ W W′ → SameG g g′
sameG (‵ ι) (‵ ι′) p = sι
sameG (‵ ι) ★⇒★ p = ⊥ₚ-elim p
sameG (‵ ι) ∀★ p = ⊥ₚ-elim p
sameG (‵ ι) (＇ b′) p = ⊥ₚ-elim p
sameG ★⇒★ (‵ ι′) p = ⊥ₚ-elim p
sameG ★⇒★ ★⇒★ p = s⇒
sameG ★⇒★ ∀★ p = ⊥ₚ-elim p
sameG ★⇒★ (＇ b′) p = ⊥ₚ-elim p
sameG ∀★ (‵ ι′) p = ⊥ₚ-elim p
sameG ∀★ ★⇒★ p = ⊥ₚ-elim p
sameG ∀★ ∀★ p = s∀
sameG ∀★ (＇ b′) p = ⊥ₚ-elim p
sameG (＇ b) (‵ ι′) p = ⊥ₚ-elim p
sameG (＇ b) ★⇒★ p = ⊥ₚ-elim p
sameG (＇ b) ∀★ p = ⊥ₚ-elim p
sameG (＇ b) (＇ b′) p = s＇

-- both sides untag
untagBoth : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {G : Ty m} {G′ : Ty n} ⦃ Gᵍ : Ground G ⦄ ⦃ Gᵍ′ : Ground G′ ⦄
  {μ ν : Env∼ m} {μ′ ν′ : Env∼ n}
  (gi : μ ⊢ G ∼★) (g : ν ⊢★∼ G) (gi′ : μ′ ⊢ G′ ∼★) (g′ : ν′ ⊢★∼ G′)
  ⦃ Gns : NonStar G ⦄ ⦃ Gns′ : NonStar G′ ⦄
  {W : Term m} {W′ : Term n} → Value W → Value W′
  → 𝒱 k ⌊ w ⌋ ρ A W W′
  → ℰ (suc k) w ρ A
      (W ⟨ _! ⦃ G∼★ = gi ⦄ ⌈ idᵍ Gᵍ ⌉ ⟩ ⟨ ？_ ⦃ ★∼G = g ⦄ ⌈ idᵍ Gᵍ ⌉ ⟩)
      (W′ ⟨ _! ⦃ G∼★ = gi′ ⦄ ⌈ idᵍ Gᵍ′ ⌉ ⟩ ⟨ ？_ ⦃ ★∼G = g′ ⦄ ⌈ idᵍ Gᵍ′ ⌉ ⟩)
untagBoth k gi g gi′ g′ v v′ h =
  stepBoth k (tag-untag ⦃ G∼★ = gi ⦄ ⦃ ★∼G = g ⦄ v)
    (tag-untag ⦃ G∼★ = gi′ ⦄ ⦃ ★∼G = g′ ⦄ v′) (ℰ-val k v v′ h)

-- both sides project a tag at a ground other than the tag's
bad : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {G H : Ty m} {G′ H′ : Ty n}
  ⦃ Gᵍ : Ground G ⦄ ⦃ Hᵍ : Ground H ⦄
  ⦃ Gᵍ′ : Ground G′ ⦄ ⦃ Hᵍ′ : Ground H′ ⦄
  {μ ν : Env∼ m} {μ′ ν′ : Env∼ n}
  (gi : μ ⊢ G ∼★) (g : ν ⊢★∼ H) (gi′ : μ′ ⊢ G′ ∼★) (g′ : ν′ ⊢★∼ H′)
  ⦃ Gns : NonStar G ⦄ ⦃ Hns : NonStar H ⦄
  ⦃ Gns′ : NonStar G′ ⦄ ⦃ Hns′ : NonStar H′ ⦄
  {W : Term m} {W′ : Term n} → Value W → Value W′ → G ≢ H → G′ ≢ H′
  → ℰ (suc k) w ρ A
      (W ⟨ _! ⦃ G∼★ = gi ⦄ ⌈ idᵍ Gᵍ ⌉ ⟩ ⟨ ？_ ⦃ ★∼G = g ⦄ ⌈ idᵍ Hᵍ ⌉ ⟩)
      (W′ ⟨ _! ⦃ G∼★ = gi′ ⦄ ⌈ idᵍ Gᵍ′ ⌉ ⟩ ⟨ ？_ ⦃ ★∼G = g′ ⦄ ⌈ idᵍ Hᵍ′ ⌉ ⟩)
bad k gi g gi′ g′ v v′ ne ne′ =
  bothBlame k (tag-untag-bad ⦃ G∼★ = gi ⦄ ⦃ ★∼H = g ⦄ v ne)
    (tag-untag-bad ⦃ G∼★ = gi′ ⦄ ⦃ ★∼H = g′ ⦄ v′ ne′)

untag⇒ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (★ ⇒ ★) (V ⟨ prj⇒ {μ = μL} ⟩) (V′ ⟨ prj⇒ {μ = μR} ⟩)
untag⇒ zero v v′ h = tt
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = untagBoth k gi ★∼⇒ gi′ ★∼⇒ v v′ (fst (closed k (★ ⇒ ★)) p)
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p)))
    | sι = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())
untag⇒ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼⇒ gi′ ★∼⇒ v v′ (λ ()) (λ ())

untag∀ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (`∀ ★) (V ⟨ prj∀ {μ = μL} ⟩) (V′ ⟨ prj∀ {μ = μR} ⟩)
untag∀ zero v v′ h = tt
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = untagBoth k gi ★∼∀ gi′ ★∼∀ v v′ (fst (closed k (`∀ ★)) p)
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p)))
    | sι = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())
untag∀ (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼∀ gi′ ★∼∀ v v′ (λ ()) (λ ())

untagι : ∀ k {w : World k m n} {ρ : Interp Δ m n} {ι} {μL μR} {V V′}
  → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (‵ ι) (V ⟨ prjι {μ = μL} {ι = ι} ⟩)
      (V′ ⟨ prjι {μ = μR} {ι = ι} ⟩)
untagι zero v v′ h = tt
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι with ι₁ ≟Base ι
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι | yes refl = untagBoth k gi ★∼ι gi′ ★∼ι v v′ (𝒱-$ k t)
untagι (suc k) {ι = ι} (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι₁) gi nonstar-ι W refl
      , (inj-view (‵ ι₁′) gi′ nonstar-ι W′ refl
        , (refl , (κ , (refl , (refl , t)))))))
    | sι | no ne =
  bad k gi ★∼ι gi′ ★∼ι v v′ (λ { refl → ne refl }) (λ { refl → ne refl })
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())
untagι (suc k) (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ = bad k gi ★∼ι gi′ ★∼ι v v′ (λ ()) (λ ())

-- the payloads of X's names' injections are related at X
untag𝒱 : ∀ k {w : World k m n} {ρ : Interp Δ m n} {X} {μL μR}
  {gL : μL ⊢ ＇ σL ρ X ∼★} {gR : μR ⊢ ＇ σR ρ X ∼★} {W W′}
  → 𝒱 k w ρ ★ (W ⟨ tagN (σL ρ X) gL ⟩) (W′ ⟨ tagN (σR ρ X) gR ⟩)
  → 𝒱 k w ρ (＇ X) W W′
untag𝒱 zero h = tt
untag𝒱 (suc k)
    (h₀ , (inj-view (＇ b) gi nonstar-X W₁ refl
      , (inj-view (＇ b′) gi′ nonstar-X W₁′ refl , s))) =
  untag𝒱 k h₀ , s

＇≢ : ∀ {b α : Fin m} → b ≢ α → _≢_ {A = Ty m} (＇ b) (＇ α)
＇≢ ne refl = ne refl

-- a sealed pair's names are paired
sealedPair : ∀ {w : World (suc k) m n} {α α′ V V′} {P : Prop}
  → Sealed w α α′ V V′ → (∀ {r} → PairIn w α α′ r → ⊥) → P
sealedPair {k = k} {w = w} {α} {α′} {V} {V′} {P} h f = go (down h)
  where
  go : ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
        ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′)) → P
  go (r , (∣ pin ∣ , x)) = absurdₚ (f pin)

-- the projection to X's names
nameFromℰ : ∀ k {w : World k m n} {ρ : Interp Δ m n} {X r} {νL νR}
  (sL : νL ⊢★∼ ＇ σL ρ X) (sR : νR ⊢★∼ ＇ σR ρ X)
  → PairIn w (σL ρ X) (σR ρ X) r
  → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (＇ X) (V ⟨ prjN (σL ρ X) sL ⟩) (V′ ⟨ prjN (σR ρ X) sR ⟩)
nameFromℰ zero sL sR pin v v′ h = tt
nameFromℰ (suc k) sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view Gi gi a W refl , (inj-view Gi′ gi′ a′ W′ refl , p)))
    with sameG Gi Gi′ p
nameFromℰ (suc k) sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p)))
    | sι = bad k gi sL gi′ sR v v′ (λ ()) (λ ())
nameFromℰ (suc k) sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p)))
    | s⇒ = bad k gi sL gi′ sR v v′ (λ ()) (λ ())
nameFromℰ (suc k) sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p)))
    | s∀ = bad k gi sL gi′ sR v v′ (λ ()) (λ ())
nameFromℰ (suc k) {ρ = ρ} {X} sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ with b ≟ σL ρ X | b′ ≟ σR ρ X
nameFromℰ (suc k) {ρ = ρ} {X} sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ | yes refl | yes refl =
  untagBoth k gi sL gi′ sR v v′ (untag𝒱 k h₀)
nameFromℰ (suc k) {w = w} sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ | yes refl | no ne′ =
  sealedPair {w = w} p (λ pin₁ → ne′ (partnerL {w = w} pin₁ pin))
nameFromℰ (suc k) {w = w} sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ | no ne | yes refl =
  sealedPair {w = w} p (λ pin₁ → ne (partnerR {w = w} pin₁ pin))
nameFromℰ (suc k) sL sR pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | s＇ | no ne | no ne′ =
  bad k gi sL gi′ sR v v′ (＇≢ ne) (＇≢ ne′)

------------------------------------------------------------------------
-- Renamings keep a tagged cast's types apart
------------------------------------------------------------------------

⇒≡₁ : ∀ {A B C D : Ty m} → A ⇒ B ≡ C ⇒ D → A ≡ C
⇒≡₁ refl = refl

⇒≡₂ : ∀ {A B C D : Ty m} → A ⇒ B ≡ C ⇒ D → B ≡ D
⇒≡₂ refl = refl

∀≡ : ∀ {A B : Ty (suc m)} → `∀ A ≡ `∀ B → A ≡ B
∀≡ refl = refl

＇≡ : ∀ {α β : Fin m} → _≡_ {A = Ty m} (＇ α) (＇ β) → α ≡ β
＇≡ refl = refl

ren≡★ : ∀ {π : Δ ⇒ʳ m} (A : Ty Δ) → renameᵗ π A ≡ ★ → A ≡ ★
ren≡★ (＇ X) ()
ren≡★ (‵ ι) ()
ren≡★ ★ eq = refl
ren≡★ (A ⇒ B) ()
ren≡★ (`∀ A) ()

ren≡ι : ∀ {π : Δ ⇒ʳ m} {ι} (A : Ty Δ) → renameᵗ π A ≡ ‵ ι → A ≡ ‵ ι
ren≡ι (＇ X) ()
ren≡ι (‵ ι) refl = refl
ren≡ι ★ ()
ren≡ι (A ⇒ B) ()
ren≡ι (`∀ A) ()

ren≡⇒ : ∀ {π : Δ ⇒ʳ m} (A : Ty Δ) → renameᵗ π A ≡ ★ ⇒ ★ → A ≡ ★ ⇒ ★
ren≡⇒ (＇ X) ()
ren≡⇒ (‵ ι) ()
ren≡⇒ ★ ()
ren≡⇒ (A ⇒ B) eq = cong₂ _⇒_ (ren≡★ A (⇒≡₁ eq)) (ren≡★ B (⇒≡₂ eq))
ren≡⇒ (`∀ A) ()

ren≡∀ : ∀ {π : Δ ⇒ʳ m} (A : Ty Δ) → renameᵗ π A ≡ `∀ ★ → A ≡ `∀ ★
ren≡∀ (＇ X) ()
ren≡∀ (‵ ι) ()
ren≡∀ ★ ()
ren≡∀ (A ⇒ B) ()
ren≡∀ (`∀ A) eq = cong `∀ (ren≡★ A (∀≡ eq))

module _ {μ : Env∼ Δ} {μ₀ : Env∼ m} {π : Δ ⇒ʳ m} (e : EnvAt π μ₀ μ) where

  -- the names of two variables of different modes differ
  modeClash : ∀ {X Y} → μ ⊢ ＇ X ∼★ → μ ‼ Y ≡ X♯ → π Y ≡ π X → ⊥
  modeClash {X} {Y} g m eq =
    sealed-not-tagged (rename∼★ {μ′ = μ₀} π (at‼ e) g)
      (trans (cong (μ₀ ‼_) (sym eq)) (trans (at‼ e Y) m))

  modeClash★ : ∀ {X Y} → μ ⊢★∼ ＇ X → μ ‼ Y ≡ X♯ → π Y ≡ π X → ⊥
  modeClash★ {X} {Y} g m eq =
    sealed-not-projected (rename★∼ {μ′ = μ₀} π (at‼ e) g)
      (trans (cong (μ₀ ‼_) (sym eq)) (trans (at‼ e Y) m))

  srcNe : ∀ {A G} (Gᵍ : Ground G) → μ ⊢ G ∼★ → μ ⊢ A ⇝ G → A ≢ G
    → renameᵗ π A ≢ renameᵗ π G
  srcNe {A} (‵ ι) g c ne eq = ne (ren≡ι A eq)
  srcNe {A} ★⇒★ g c ne eq = ne (ren≡⇒ A eq)
  srcNe {A} ∀★ g c ne eq = ne (ren≡∀ A eq)
  srcNe (＇ X) g (id (＇ X)) ne eq = ne refl
  srcNe (＇ X) g (？ c) ne ()
  srcNe (＇ X) g ((ν̅ᶜ c) B≢★) ne ()
  srcNe (＇ X) g (_♯_ X R ⦃ m ⦄) ne eq = sealed-not-tagged g m
  srcNe (＇ X) g (_♭_ Y R ⦃ m ⦄) ne eq = modeClash g m (＇≡ eq)

  tgtNe : ∀ {B G} (Gᵍ : Ground G) → μ ⊢★∼ G → μ ⊢ G ⇝ B → B ≢ G
    → renameᵗ π B ≢ renameᵗ π G
  tgtNe {B = B} (‵ ι) g c ne eq = ne (ren≡ι B eq)
  tgtNe {B = B} ★⇒★ g c ne eq = ne (ren≡⇒ B eq)
  tgtNe {B = B} ∀★ g c ne eq = ne (ren≡∀ B eq)
  tgtNe (＇ X) g (id (＇ X)) ne eq = ne refl
  tgtNe (＇ X) g (c !) ne ()
  tgtNe (＇ X) g ((νᶜ c) A≢★) ne ()
  tgtNe (＇ X) g (_♭_ X R ⦃ m ⦄) ne eq = sealed-not-projected g m
  tgtNe (＇ X) g (_♯_ Y R ⦃ m ⦄) ne eq = modeClash★ g m (＇≡ eq)
