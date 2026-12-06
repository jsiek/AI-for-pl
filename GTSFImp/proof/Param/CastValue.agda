{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastValue (res : Resizing) where

-- File Charter:
--   * The value form of the parametricity cast lemma at inert casts
--     (notes/merged-relation.md, Section 18): if c is inert and V, V′
--     are values related at A in w, then V ⟨ c ⟩ and V′ ⟨ c ⟩ (closed by
--     sL, sR) are values related at B in the same world w (`castV𝒱`).
--     The cast lemma itself (`proof.Param.CastLemma`) concludes the
--     expression relation, whose value clause only gives some future
--     world.
--   * Each case is the value clause that the cast lemma's case builds:
--     `fun𝒱` (`proof.Param.CastFun`), `all𝒱` (`proof.Param.CastAll`),
--     `gen𝒱` (`proof.Param.CastGen`), and the injections `nameTo𝒱`
--     (`proof.Param.CastVar`), `tag𝒱ι`, `tag𝒱⇒`, `tag𝒱∀`
--     (`proof.Param.CastTag`).

open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  cong)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Mono res using (𝒱-cong)
open import proof.Param.CastVar res
open import proof.Param.CastTag res using (clash★; tag𝒱ι; tag𝒱⇒;
  tag𝒱∀)
open import proof.Param.CastFun res using (fun𝒱)
open import proof.Param.CastAll res using (all𝒱)
open import proof.Param.CastGen res using (gen𝒱; noStar; var-src-occ)
open import proof.Param.CastLemma res using (cast-lemma)
open import proof.LR.CastSubst using (≅ᶜ-⟨⟩)

private
  variable
    Δ k m n : ℕ

-- the injection of a name, as a value
injVar𝒱 : ∀ {μ : Env∼ Δ} {w : World k m n} {ρ : Interp Δ m n}
  {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
  {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR} {X v₀}
  → Tag w ρ sL sR X → (e : μ ‼ X ≡ v₀) (d : VarTo★ v₀)
  → ∀ {V V′} → 𝒱 k w ρ (＇ X) V V′
  → 𝒱 k w ρ ★ (V ⟨ toW sL X e d ⟩) (V′ ⟨ toW sR X e d ⟩)
injVar𝒱 {k = k} t e d {V} {V′} h with toL t e d | toR t e d
injVar𝒱 {k = k} t e d {V} {V′} h | g , q | g′ , q′ =
  𝒱-cong refl (sym (≅ᶜ-⟨⟩ V q)) (sym (≅ᶜ-⟨⟩ V′ q′))
    (nameTo𝒱 k g g′ (tlook t) h)

castV𝒱 : ∀ {μ : Env∼ Δ} {A B : Ty Δ} {c : μ ⊢ A ∼ B} → Inert c
  → ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
  → Reads w ρ sL sR → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
  → 𝒱 k w ρ B (V ⟨ subst∼ sL c ⟩) (V′ ⟨ subst∼ sR c ⟩)
castV𝒱 (inj ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᵍ e ⦄) k r v v′ h =
  injVar𝒱 (tags r X (clash★ e (λ ()))) e to★-dynamic h
castV𝒱 (inj ⦃ Gᵍ = ＇ X ⦄ ⦃ G∼★ = X∼★ᶜ e ⦄) k r v v′ h =
  injVar𝒱 (tags r X (clash★ e (λ ()))) e to★-cross h
castV𝒱 (inj ⦃ Gᵍ = ‵ ι ⦄ ⦃ G∼★ = ι∼★ ⦄ ⦃ Gns = nonstar-ι ⦄) k r v v′ h =
  tag𝒱ι k h
castV𝒱 (inj ⦃ Gᵍ = ★⇒★ ⦄ ⦃ G∼★ = ⇒∼★ ⦄ ⦃ Gns = nonstar-⇒ ⦄) k r v v′ h =
  tag𝒱⇒ k h
castV𝒱 (inj ⦃ Gᵍ = ∀★ ⦄ ⦃ G∼★ = ∀∼★ ⦄ ⦃ Gns = nonstar-∀ ⦄) k r v v′ h =
  tag𝒱∀ k h
castV𝒱 (fun {c = c} {d = d}) k r v v′ h =
  fun𝒱 {c = c} {d = d} (cast-lemma c) (cast-lemma d) k r v v′ h
castV𝒱 (all {c = c}) k r v v′ h =
  all𝒱 {c = c} (cast-lemma c) k r v v′ h
castV𝒱 (genᵥ {A = A} {c = c} ⦃ Bnv ⦄ ⦃ z∈B ⦄ ne gs) k {τL = τL} {τR} r v v′
    h
    with substᵗ τL A ≟Ty ★ | substᵗ τR A ≟Ty ★
castV𝒱 (genᵥ {A = A} {c = c} ⦃ Bnv ⦄ ⦃ z∈B ⦄ ne gs) k {τL = τL} {τR} r v v′
    h | yes eq | _ =
  absurdₚ (noStar A ne
    (λ Y eqY → var-src-occ (subst-left-∼ (cong ⇑ᵗ eqY) c) Bnv z∈B) eq)
castV𝒱 (genᵥ {A = A} {c = c} ⦃ Bnv ⦄ ⦃ z∈B ⦄ ne gs) k {τL = τL} {τR} r v v′
    h | no nL | yes eq =
  absurdₚ (noStar A ne
    (λ Y eqY → var-src-occ (subst-left-∼ (cong ⇑ᵗ eqY) c) Bnv z∈B) eq)
castV𝒱 (genᵥ {A = A} {c = c} ⦃ Bnv ⦄ ⦃ z∈B ⦄ ne gs) k {τL = τL} {τR} r v v′
    h | no nL | no nR =
  gen𝒱 ⦃ Bnv = Bnv ⦄ ⦃ z∈B = z∈B ⦄ {c = c} {ne = ne} (cast-lemma c) k r
    nL nR v v′ h
