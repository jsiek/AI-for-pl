{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastInj (res : Resizing) where

-- File Charter:
--   * The cases `c !` (`caseInj`) and `？ c` (`caseProj`) of the
--     parametricity cast lemma (notes/parametricity.md, Section 8,
--     step 5), from the lemma at c.
--   * At a variable ground: the name's injection (`nameTo𝒱`) or
--     projection (`nameFromℰ`), read through `Tag`.
--   * At ι, `★ ⇒ ★`, `∀ ★`: if the cast's other type is the ground, the
--     cast is the identity and the whole cast is an injection or a
--     projection; otherwise both sides take the `ground` or `expand`
--     step (`srcNe⇒`, `tgtNe⇒`, ...) and the lemma at c is bound with
--     the tag or the untag.

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (ℰ-bind)
open import proof.Param.CastVar res
open import proof.Param.CastTag res
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (≅ᶜ-⟨⟩)

open Resizing.Resizing res

private
  variable
    Δ k m n : ℕ

module _ {μ : Env∼ Δ} {k m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR} {X : _}
    (t : Tag w ρ sL sR X) {v₀ : Var∼} (e : μ ‼ X ≡ v₀) where

  injVar : (d : VarTo★ v₀) → ∀ {V V′} → Value V → Value V′
    → 𝒱 k w ρ (＇ X) V V′
    → ℰ k w ρ ★ (V ⟨ toW sL X e d ⟩) (V′ ⟨ toW sR X e d ⟩)
  injVar d {V} {V′} v v′ h with toL t e d | toR t e d
  injVar d {V} {V′} v v′ h | g , q | g′ , q′ =
    ℰ-cong refl (sym (≅ᶜ-⟨⟩ V q)) (sym (≅ᶜ-⟨⟩ V′ q′))
      (ℰ-val k (v 《 inj ⦃ Gᵍ = ＇ _ ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》)
        (v′ 《 inj ⦃ Gᵍ = ＇ _ ⦄ ⦃ G∼★ = g′ ⦄ ⦃ Gns = nonstar-X ⦄ 》)
        (nameTo𝒱 k g g′ (tlook t) h))

  prjVar : (d : ★ToVar v₀) → ∀ {V V′} → Value V → Value V′
    → 𝒱 k w ρ ★ V V′
    → ℰ k w ρ (＇ X) (V ⟨ fromW sL X e d ⟩) (V′ ⟨ fromW sR X e d ⟩)
  prjVar d {V} {V′} v v′ h with fromL t e d | fromR t e d
  prjVar d {V} {V′} v v′ h | g , q | g′ , q′ =
    ℰ-cong refl (sym (≅ᶜ-⟨⟩ V q)) (sym (≅ᶜ-⟨⟩ V′ q′))
      (nameFromℰ k g g′ (tlook t) (tpin t) v v′ h)

-- the two steps and the bind after them
stepBoth : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {M N : Term m} {M′ N′ : Term n}
  → M —→ N → M′ —→ N′ → ℰ k ⌊ w ⌋ ρ A N N′ → ℰ (suc k) w ρ A M M′
stepBoth k {ρ = ρ} s s′ h =
  ℰ-antiL k (pure-step s)
    (ℰ-antiR k ⊒-refl (↠-step (pure-step s′) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl h))

caseInj : ∀ {μ : Env∼ Δ} {A G : Ty Δ} ⦃ Gᵍ : Ground G ⦄
  ⦃ G∼★ : μ ⊢ G ∼★ ⦄ {c : μ ⊢ A ∼ G} ⦃ Ans : NonStar A ⦄
  → CastLemma c → CastLemma (_! ⦃ Gᵍ ⦄ ⦃ G∼★ ⦄ c ⦃ Ans ⦄)
caseInj ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ e ⦄ {c = id (＇ X)} ih k w ρ sL sR r
    v v′ h =
  injVar (tags r X (clash★ e (λ ()))) e to★-dynamic v v′ h
caseInj ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ e ⦄ {c = id (＇ X)} ih k w ρ sL sR r
    v v′ h =
  injVar (tags r X (clash★ e (λ ()))) e to★-cross v v′ h
caseInj ⦃ Gᵍ = ＇ X ⦄ {c = ？ c} ⦃ Ans = () ⦄
caseInj ⦃ Gᵍ = ＇ X ⦄ {c = inst_ c ne} ⦃ Ans ⦄ ih k w ρ sL sR r v v′ h =
  absurdₚ (nonstar-nonvar-to-var-impossible (inst_ c ne) nonvar-all Ans)
caseInj ⦃ Gᵍ = ★⇒★ ⦄ ih zero w ρ sL sR r v v′ h = tt
caseInj {A = A} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    with A ≟Ty (★ ⇒ ★)
caseInj {A = A} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with self⇒ c
caseInj {A = A} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl =
  ℰ-val (suc k) (v 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》)
    (v′ 《 inj ⦃ Gns = nonstar-⇒ ⦄ 》) (tag𝒱⇒ (suc k) h)
caseInj {A = A} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ v
      (srcNe⇒ (noStarL r) c ne Ans))
    (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ v′ (srcNe⇒ (noStarR r) c ne Ans))
    (ℰ-bind k (cast _) (cast _)
      (ih k ⌊ w ⌋ ρ sL sR (Reads-⌊⌋ r) v v′ (𝒱-down A h)) (tagCont⇒ k))
caseInj ⦃ Gᵍ = ‵ ι ⦄ ih zero w ρ sL sR r v v′ h = tt
caseInj {A = A} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    with A ≟Ty ‵ ι
caseInj {A = A} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with selfι c
caseInj {A = A} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl =
  ℰ-val (suc k) (v 《 inj ⦃ Gns = nonstar-ι ⦄ 》)
    (v′ 《 inj ⦃ Gns = nonstar-ι ⦄ 》) (tag𝒱ι (suc k) h)
caseInj {A = A} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ v
      (srcNeι (noStarL r) c ne Ans))
    (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-ι ⦄ v′ (srcNeι (noStarR r) c ne Ans))
    (ℰ-bind k (cast _) (cast _)
      (ih k ⌊ w ⌋ ρ sL sR (Reads-⌊⌋ r) v v′ (𝒱-down A h)) (tagContι k))
caseInj ⦃ Gᵍ = ∀★ ⦄ ih zero w ρ sL sR r v v′ h = tt
caseInj {A = A} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    with A ≟Ty `∀ ★
caseInj {A = A} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with self∀ c
caseInj {A = A} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl =
  ℰ-val (suc k) (v 《 inj ⦃ Gns = nonstar-∀ ⦄ 》)
    (v′ 《 inj ⦃ Gns = nonstar-∀ ⦄ 》) (tag𝒱∀ (suc k) h)
caseInj {A = A} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Ans ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ v
      (srcNe∀ (noStarL r) c ne Ans))
    (ground ⦃ Ans = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ v′ (srcNe∀ (noStarR r) c ne Ans))
    (ℰ-bind k (cast _) (cast _)
      (ih k ⌊ w ⌋ ρ sL sR (Reads-⌊⌋ r) v v′ (𝒱-down A h)) (tagCont∀ k))

caseProj : ∀ {μ : Env∼ Δ} {G B : Ty Δ} ⦃ Gᵍ : Ground G ⦄
  ⦃ ★∼G : μ ⊢★∼ G ⦄ {c : μ ⊢ G ∼ B} ⦃ Bns : NonStar B ⦄
  → CastLemma c → CastLemma (？_ ⦃ Gᵍ ⦄ ⦃ ★∼G ⦄ c ⦃ Bns ⦄)
caseProj ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᵍ e ⦄ {c = id (＇ X)} ih k w ρ sL sR r
    v v′ h =
  prjVar (tags r X (clash★ e (λ ()))) e from★-dynamic v v′ h
caseProj ⦃ Gᵍ = ＇ X ⦄ ⦃ ★∼G = ★∼Xᶜ e ⦄ {c = id (＇ X)} ih k w ρ sL sR r
    v v′ h =
  prjVar (tags r X (clash★ e (λ ()))) e from★-cross v v′ h
caseProj ⦃ Gᵍ = ＇ X ⦄ {c = c !} ⦃ Bns = () ⦄
caseProj ⦃ Gᵍ = ＇ X ⦄ {c = gen_ c ne} ⦃ Bns ⦄ ih k w ρ sL sR r v v′ h =
  absurdₚ (var-to-nonstar-nonvar-impossible (gen_ c ne) nonvar-all Bns)
caseProj ⦃ Gᵍ = ★⇒★ ⦄ ih zero w ρ sL sR r v v′ h = tt
caseProj {B = B} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    with (★ ⇒ ★) ≟Ty B
caseProj {B = B} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with self⇒ c
caseProj {B = B} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl = untag⇒ (suc k) v v′ h
caseProj {B = B} ⦃ Gᵍ = ★⇒★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ v
      (tgtNe⇒ (noStarL r) c ne Bns))
    (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-⇒ ⦄ v′ (tgtNe⇒ (noStarR r) c ne Bns))
    (ℰ-bind k (cast _) (cast _) (untag⇒ k v v′ (𝒱-down ★ h))
      (castCont c ih k (Reads-⌊⌋ r)))
caseProj ⦃ Gᵍ = ‵ ι ⦄ ih zero w ρ sL sR r v v′ h = tt
caseProj {B = B} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    with ‵ ι ≟Ty B
caseProj {B = B} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with selfι c
caseProj {B = B} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl = untagι (suc k) v v′ h
caseProj {B = B} ⦃ Gᵍ = ‵ ι ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ v
      (tgtNeι (noStarL r) c ne Bns))
    (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-ι ⦄ v′ (tgtNeι (noStarR r) c ne Bns))
    (ℰ-bind k (cast _) (cast _) (untagι k v v′ (𝒱-down ★ h))
      (castCont c ih k (Reads-⌊⌋ r)))
caseProj ⦃ Gᵍ = ∀★ ⦄ ih zero w ρ sL sR r v v′ h = tt
caseProj {B = B} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    with `∀ ★ ≟Ty B
caseProj {B = B} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl with self∀ c
caseProj {B = B} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | yes refl | refl = untag∀ (suc k) v v′ h
caseProj {B = B} ⦃ Gᵍ = ∀★ ⦄ {c = c} ⦃ Bns ⦄ ih (suc k) w ρ sL sR r v v′ h
    | no ne =
  stepBoth k (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ v
      (tgtNe∀ (noStarL r) c ne Bns))
    (expand ⦃ Bns = _ ⦄ ⦃ Gns = nonstar-∀ ⦄ v′ (tgtNe∀ (noStarR r) c ne Bns))
    (ℰ-bind k (cast _) (cast _) (untag∀ k v v′ (𝒱-down ★ h))
      (castCont c ih k (Reads-⌊⌋ r)))
