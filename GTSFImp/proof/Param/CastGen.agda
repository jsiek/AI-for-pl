{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastGen (res : Resizing) where

-- File Charter:
--   * The `gen` case of the parametricity cast lemma
--     (notes/parametricity.md, Sections 5 and 8): from the lemma at the
--     body cast c, the lemma at `gen c`.
--   * The closed cast is again a `gen`: its source is not `★` (a `gen`
--     body from a variable reaches no type in which variable 0 occurs,
--     `var-src-occ`), so `subst∼` takes its `gen` branch on both sides.
--     The cast value is inert.
--   * In the `∀` clause at w′, T, T′, R both sides step by `β-gen`,
--     allocating one name each; as in `compat-Λ` the world pairs the
--     new names with `PairRel T T′ R`; the body cast runs on the value
--     with variable 0 read as the new name pair (mode `★∼X`: its
--     projection is the name's, `Tag`); the two reveals then move the
--     name pair to `sem T T′ R` (`rev2ℰ`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Reduction
open import Conversion using (〖_,_↑_〗)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Pairs res
open import proof.Param.Compat res using (nameE)
open import proof.Param.Ren res using (𝒱-ren; mkPt)
open import proof.Param.CompatTyAbs res using (P1; annBody; annBodyR)
open import proof.Param.CastVar res
open import proof.Param.CastAll res using (Reads-cons; exts-cong)
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk; wkTy-s)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.Param.Reveal res using (exts-wkL′)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; _⟫_; ≅ᶜ-⟨⟩; sl-≅;
  ？-≅; irr; ren-≅; ren-ren; rns; ren-after; renAfter; Agree; aself; ato;
  afrom; acto; acfrom)
open import proof.Consistency using (gen-safe)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res
open SubstEnv∼

private
  variable
    Δ Θ k m n : ℕ

------------------------------------------------------------------------
-- Syntax
------------------------------------------------------------------------

-- a cast from a variable reaches no type in which a variable occurs
var-src-occ : ∀ {μ : Env∼ Δ} {Y Z : Fin Δ} {B : Ty Δ}
  → μ ⊢ ＇ Y ∼ B → NonVar B → Z ∈ᵗ B → ⊥
var-src-occ (id (＇ Y)) () z
var-src-occ (_! c) nonvar-star ()
var-src-occ (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c n) nonvar-all (∈-all z) =
  var-src-occ c Bnv z

-- a type that is neither ★ nor a variable is not ★ after substitution
noStar : ∀ {σ : Δ ⇒ˢ Θ} (A : Ty Δ) → A ≢ ★ → (∀ Y → A ≡ ＇ Y → ⊥)
  → substᵗ σ A ≡ ★ → ⊥
noStar (＇ Y) ne nv e = nv Y refl
noStar (‵ ι) ne nv ()
noStar ★ ne nv e = ne refl
noStar (A ⇒ B) ne nv ()
noStar (`∀ A) ne nv ()

gen-step : ∀ {V : Term m} {μ : Env∼ m} {A C : Ty m} {B Ann : Ty (suc m)}
  {c : genᵐ μ ⊢ ⇑ᵗ A ∼ B} {Bnv : NonVar B} {z∈B : zero ∈ᵗ B}
  → Value V → (ne : A ≢ ★) → B ≡ Ann
  → (V ⟨ gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c ne ⟩) ⦂∀ Ann [ C ] —→[ bind C ]
      ⇑ᵗᵐ V ⟨ c ⟩ ↑ 〖 zero , ⇑ᵗ C ↑ B 〗
gen-step {Bnv = Bnv} {z∈B} v ne refl =
  β-gen ⦃ Bnv = Bnv ⦄ ⦃ z∈B = z∈B ⦄ v ne (gen-safe _ ne Bnv z∈B)

------------------------------------------------------------------------
-- The case
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ z∈B : zero ∈ᵗ B ⦄
    {c : genᵐ μ ⊢ ⇑ᵗ A ∼ B} {ne : A ≢ ★} (ih : CastLemma c) where

  -- the closed cast, in its `gen` branch
  gc : ∀ {ν : Env∼ m} {τ : Δ ⇒ˢ m} (s : SubstEnv∼ μ ν τ)
    → substᵗ τ A ≢ ★ → ν ⊢ substᵗ τ A ∼ `∀ (substᵗ (extsᵗ τ) B)
  gc {τ = τ} s nτ =
    gen_ ⦃ substNonVar (extsᵗ τ) Bnv ⦄ ⦃ subst-∈ᵗ z∈B var-∈ ⦄
      (subst-left-∼ (substᵗ-shift τ A) (subst∼ (gen-SubstEnv∼ s) c)) nτ

  gcValue : ∀ {ν : Env∼ m} {τ : Δ ⇒ˢ m} (s : SubstEnv∼ μ ν τ)
    (nτ : substᵗ τ A ≢ ★) {V : Term m} → Value V → Value (V ⟨ gc s nτ ⟩)
  gcValue {τ = τ} s nτ v =
    v 《 genᵥ ⦃ Bnv = substNonVar (extsᵗ τ) Bnv ⦄
          ⦃ z∈B = subst-∈ᵗ z∈B var-∈ ⦄ nτ
          (gen-safe _ nτ (substNonVar (extsᵗ τ) Bnv) (subst-∈ᵗ z∈B var-∈)) 》

  instGen : ∀ k {m n} {w : World (suc k) m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR
    → (nL : substᵗ τL A ≢ ★) (nR : substᵗ τR A ≢ ★)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 (suc k) w ρ A V V′
    → ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
    → ℰ (suc k) w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
        (wkTm (leL e) (V ⟨ gc sL nL ⟩)
          ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ])
        (wkTm (leR e) (V′ ⟨ gc sR nR ⟩)
          ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ])
  instGen k {m} {n} {w} {ρ} {νL} {νR} {τL} {τR} {sL} {sR} r nL nR
      {V} {V′} v v′ h {m′} {n′} w′ e T T′ R κ =
    ℰ-antiL k (gen-step wv _ (tyL B))
      (ℰ-antiR k e₁ (↠-step (gen-step wv′ _ (tyR B)) ↠-refl)
        (ℰ-cong eqρ
          (cong₂ (λ S C → bL ↑ 〖 zero , S ↑ C 〗) (wkTy-s T)
            (trans (annBody (ρ ↑ᴵ e) B) (sym (tyL B))))
          (cong₂ (λ S C → bR ↑ 〖 zero , S ↑ C 〗) (wkTy-s T′)
            (trans (annBodyR (ρ ↑ᴵ e) B) (sym (tyR B))))
          (rev2ℰ {w = w₂} ρr P1 P1 κ here (∉-step ≼-refl T)
            (∉-step ≼-refl T′) fL fR B body)))
    where
    p = leL e
    q = leR e
    π = wkFin p
    π′ = wkFin q
    wv = renameᵗᵐ-preserves-Value (emb p) v
    wv′ = renameᵗᵐ-preserves-Value (emb q) v′

    tyL : ∀ C → renameᵗ (extᵗ π) (substᵗ (extsᵗ τL) C)
      ≡ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) C
    tyL C = trans
      (cong (renameᵗ (extᵗ π)) (substᵗ-cong C (exts-cong (eqL r))))
      (exts-wkL′ p q ρ C)
    tyR : ∀ C → renameᵗ (extᵗ π′) (substᵗ (extsᵗ τR) C)
      ≡ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) C
    tyR C = trans
      (cong (renameᵗ (extᵗ π′)) (substᵗ-cong C (exts-cong (eqR r))))
      (exts-wkR′ p q ρ C)

    -- the world after both allocations, with the new names paired
    w₀ : World k (suc m′) n′
    w₀ = allocL ⌊ w′ ⌋
    rl : Rel k
    rl = restrictS (PairRel T T′ R) (PairRel-kripke T T′ κ) k
    w₂ : World k (suc m′) (suc n′)
    w₂ = pairW (allocR w₀) zero zero rl (fresh-new ⌊ w′ ⌋)
    e₁ : w₂ ⊒ w₀
    e₁ = ⊒-trans (⊒-pair {α = zero} {α′ = zero}) ⊒-allocR
    e₃ : w₂ ⊒ ⌊ w ⌋
    e₃ = ⊒-trans e₁ (⊒-trans ⊒-allocL ⌊ e ⌋ᵉ)

    ρr : Interp _ (suc m′) (suc n′)
    ρr = wkᴵ P1 P1 (ρ ↑ᴵ e)

    eqρ : sem (wkTy P1 T) (wkTy P1 T′) R κ ∷ ρr
      ≡ stepᴵ (bind T) (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) ↑ᴵ e₁
    eqρ = sym (trans (wkᴵ-trans P1 (leL e₁) ≼-refl (leR e₁) ρT)
      (wkᴵ-≡ (≼-trans P1 (leL e₁)) P1 (≼-trans ≼-refl (leR e₁)) P1 ρT))
      where
      ρT = sem T T′ R κ ∷ (ρ ↑ᴵ e)

    eq↑ : ρ ↑ᴵ e₃ ≡ ρr
    eq↑ = trans (wkᴵ-≡ (leL e₃) (≼-trans p P1) (leR e₃) (≼-trans q P1) ρ)
      (sym (wkᴵ-trans p P1 q P1 ρ))

    fL : ∀ X → zero ∉ᵗ σL ρr X
    fL X = subst (zero ∉ᵗ_) (sym (σL-wk P1 P1 (ρ ↑ᴵ e) X))
      (∉-step ≼-refl (σL (ρ ↑ᴵ e) X))

    fR : ∀ X → zero ∉ᵗ σR ρr X
    fR X = subst (zero ∉ᵗ_) (sym (σR-wk P1 P1 (ρ ↑ᴵ e) X))
      (∉-step ≼-refl (σR (ρ ↑ᴵ e) X))

    -- the body cast's closings
    νL′ = renameEnv∼ (emb p) νL
    νR′ = renameEnv∼ (emb q) νR
    gL = genᵐ-rename π (envL p νL)
    gR = genᵐ-rename π′ (envL q νR)
    sL₂ = renAfter {ν′ = genᵐ νL′} (extᵗ π) gL (gen-SubstEnv∼ sL)
    sR₂ = renAfter {ν′ = genᵐ νR′} (extᵗ π′) gR (gen-SubstEnv∼ sR)
    oL = renAfter {ν′ = genᵐ νL′} (wkFin (≼-step p)) (envL p νL) sL
    oR = renAfter {ν′ = genᵐ νR′} (wkFin (≼-step q)) (envL q νR) sR

    bL = ⇑ᵗᵐ (wkTm p V) ⟨ subst-left-∼ (renameᵗ-shift π (substᵗ τL A))
      (rename∼ (extᵗ π) gL
        (subst-left-∼ (substᵗ-shift τL A) (subst∼ (gen-SubstEnv∼ sL) c))) ⟩
    bR = ⇑ᵗᵐ (wkTm q V′) ⟨ subst-left-∼ (renameᵗ-shift π′ (substᵗ τR A))
      (rename∼ (extᵗ π′) gR
        (subst-left-∼ (substᵗ-shift τR A) (subst∼ (gen-SubstEnv∼ sR) c))) ⟩

    eqcL : bL ≡ ⇑ᵗᵐ (wkTm p V) ⟨ subst∼ sL₂ c ⟩
    eqcL = ≅ᶜ-⟨⟩ _ (sl-≅ _ _
      ⟫ ren-≅ {μ′ = genᵐ νL′} gL gL (sl-≅ (substᵗ-shift τL A) _)
      ⟫ rns (extᵗ π) gL (ren-after (extᵗ π) gL (gen-SubstEnv∼ sL)) c)
    eqcR : bR ≡ ⇑ᵗᵐ (wkTm q V′) ⟨ subst∼ sR₂ c ⟩
    eqcR = ≅ᶜ-⟨⟩ _ (sl-≅ _ _
      ⟫ ren-≅ {μ′ = genᵐ νR′} gR gR (sl-≅ (substᵗ-shift τR A) _)
      ⟫ rns (extᵗ π′) gR (ren-after (extᵗ π′) gR (gen-SubstEnv∼ sR)) c)

    agL : Agree suc oL sL₂
    aself agL X =
      ren-ren (λ Y → refl) gL (envL p νL) (λ Y → refl) (self sL X)
    ato agL X e₀ e₀′ =
      ren-ren (λ Y → refl) gL (envL p νL) (λ Y → refl) (to-★ sL X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step p)) (envL p νL) (to-★ sL X z))
          e₀ e₀′
    afrom agL X e₀ e₀′ =
      ren-ren (λ Y → refl) gL (envL p νL) (λ Y → refl) (from-★ sL X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step p)) (envL p νL) (from-★ sL X z))
          e₀ e₀′
    acto agL X e₀ e₀′ =
      ren-ren (λ Y → refl) gL (envL p νL) (λ Y → refl)
        (cross-to-★ sL X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step p)) (envL p νL)
          (cross-to-★ sL X z)) e₀ e₀′
    acfrom agL X e₀ e₀′ =
      ren-ren (λ Y → refl) gL (envL p νL) (λ Y → refl)
        (cross-from-★ sL X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step p)) (envL p νL)
          (cross-from-★ sL X z)) e₀ e₀′

    agR : Agree suc oR sR₂
    aself agR X =
      ren-ren (λ Y → refl) gR (envL q νR) (λ Y → refl) (self sR X)
    ato agR X e₀ e₀′ =
      ren-ren (λ Y → refl) gR (envL q νR) (λ Y → refl) (to-★ sR X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step q)) (envL q νR) (to-★ sR X z))
          e₀ e₀′
    afrom agR X e₀ e₀′ =
      ren-ren (λ Y → refl) gR (envL q νR) (λ Y → refl) (from-★ sR X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step q)) (envL q νR) (from-★ sR X z))
          e₀ e₀′
    acto agR X e₀ e₀′ =
      ren-ren (λ Y → refl) gR (envL q νR) (λ Y → refl)
        (cross-to-★ sR X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step q)) (envL q νR)
          (cross-to-★ sR X z)) e₀ e₀′
    acfrom agR X e₀ e₀′ =
      ren-ren (λ Y → refl) gR (envL q νR) (λ Y → refl)
        (cross-from-★ sR X e₀)
      ⟫ irr (λ z → rename∼ (wkFin (≼-step q)) (envL q νR)
          (cross-from-★ sR X z)) e₀ e₀′

    -- variable 0 is the new name pair
    tag0 : ★∼X ≢ X∼X → Tag w₂ (nameE zero zero ∷ ρr) sL₂ sR₂ zero
    tag0 _ = tag refl here tl tr fl fr
      where
      tl : ∀ {u} (e₀ : ★∼X ≡ u) (t : VarTo★ u)
        → TagTo (toW sL₂ zero e₀ t) zero
      tl refl ()
      tr : ∀ {u} (e₀ : ★∼X ≡ u) (t : VarTo★ u)
        → TagTo (toW sR₂ zero e₀ t) zero
      tr refl ()
      fl : ∀ {u} (e₀ : ★∼X ≡ u) (t : ★ToVar u)
        → TagFrom (fromW sL₂ zero e₀ t) zero
      fl refl from★-dynamic = ★∼Xᵍ refl , ？-≅ hrefl
      fr : ∀ {u} (e₀ : ★∼X ≡ u) (t : ★ToVar u)
        → TagFrom (fromW sR₂ zero e₀ t) zero
      fr refl from★-dynamic = ★∼Xᵍ refl , ？-≅ hrefl

    reads₂ : Reads w₂ (nameE zero zero ∷ ρr) sL₂ sR₂
    reads₂ = Reads-cons
      (subst (λ ρ₀ → Reads w₂ ρ₀ oL oR) eq↑
        (Reads-wk e₃ (envL p νL) (envL q νR) (Reads-⌊⌋ r)))
      agL agR refl refl refl-id refl-id tag0

    hV : 𝒱 k w₂ (nameE zero zero ∷ ρr) (⇑ᵗ A)
      (⇑ᵗᵐ (wkTm p V)) (⇑ᵗᵐ (wkTm q V′))
    hV = 𝒱-cong refl (sym (wkTm-∘ p P1 (leL e₃) V))
      (sym (wkTm-∘ q P1 (leR e₃) V′))
      (fst (𝒱-ren k suc (mkPt (λ X → refl)) A)
        (𝒱-cong eq↑ refl refl (mono𝒱 k e₃ ρ A (𝒱-down A h))))

    body : ℰ k w₂ (nameE zero zero ∷ ρr) B bL bR
    body = ℰ-cong refl (sym eqcL) (sym eqcR)
      (ih k w₂ (nameE zero zero ∷ ρr) sL₂ sR₂ reads₂
        (renameᵗᵐ-preserves-Value _ wv) (renameᵗᵐ-preserves-Value _ wv′)
        hV)

  gen𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR
    → (nL : substᵗ τL A ≢ ★) (nR : substᵗ τR A ≢ ★)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
    → 𝒱 k w ρ (`∀ B) (V ⟨ gc sL nL ⟩) (V′ ⟨ gc sR nR ⟩)
  gen𝒱 zero r nL nR v v′ h = tt
  gen𝒱 (suc k) r nL nR v v′ h =
    gen𝒱 k (Reads-⌊⌋ r) nL nR v v′ (𝒱-down A h)
    , up (λ {m′} {n′} w′ e T T′ R κ →
        instGen k r nL nR v v′ h w′ e T T′ R κ)

  private
    noStarC : ∀ {τ : Δ ⇒ˢ m} → substᵗ τ A ≡ ★ → ⊥
    noStarC = noStar A ne
      (λ Y eq → var-src-occ (subst-left-∼ (cong ⇑ᵗ eq) c) Bnv z∈B)

  caseGen : CastLemma ((gen c) ne)
  caseGen k w ρ {τL = τL} {τR} sL sR r v v′ h
      with substᵗ τL A ≟Ty ★ | substᵗ τR A ≟Ty ★
  caseGen k w ρ {τL = τL} {τR} sL sR r v v′ h | yes eq | _ =
    absurdₚ (noStarC eq)
  caseGen k w ρ {τL = τL} {τR} sL sR r v v′ h | no nL | yes eq =
    absurdₚ (noStarC eq)
  caseGen k w ρ {τL = τL} {τR} sL sR r v v′ h | no nL | no nR =
    ℰ-val k (gcValue sL nL v) (gcValue sR nR v′) (gen𝒱 k r nL nR v v′ h)
