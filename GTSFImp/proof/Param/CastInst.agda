{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastInst (res : Resizing) where

-- File Charter:
--   * The `inst` case of the parametricity cast lemma
--     (notes/parametricity.md, Sections 5 and 8): from the lemma at
--     `c [ ★/0 ]ᶜ`, the lemma at `inst c`.
--   * The closed cast is again an `inst`: its target is not `★` (no
--     cast from a type in which a variable occurs reaches a variable
--     through `inst`, `var-tgt-occ`).
--   * Both sides step by `β-inst`, allocating one name each at `★`;
--     the world pairs them with `PairRel ★ ★ (RA ρ ★)` (the relation of
--     `★`).  The value's `∀` clause at the name pair (`clauseW`), the
--     reveals of the new names (`rev2ℰ`) to `sem ★ ★ (RA ρ ★)`, and
--     compositionality (`ℰ-comp`) relate the instance at `A [ ★ ]ᵗ`;
--     `castCont` at `c [ ★/0 ]ᶜ` finishes by `ℰ-bind`.
--   * `Cl`: the closed cast after the step, `↑ᶜ (cL [ ★/0 ]ᶜ)`, is
--     `c [ ★/0 ]ᶜ` read through a closing that agrees with the old one
--     renamed into the larger store (`castR`, `envR-old`; graduality's
--     `CastR` without its further renaming).  `Reads-agree` moves the
--     hypotheses to it.

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans; subst)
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
open import proof.Param.Bind res using (ℰ-bind)
open import proof.Param.Compat res using (nameE)
open import proof.Param.Comp res using (RA; RA-kripke; ℰ-comp)
open import proof.Param.CompatTyAbs res using (P1; annBody; annBodyR)
open import proof.Param.CastVar res
open import proof.Param.CastFun res using (Cont-≅)
open import proof.Param.CastAll res using (Refl-≅; retag; reprj;
  exts-cong; clauseW)
open import proof.Param.CastGen res using (noStar)
open import proof.Param.RevealSyntax res using (∉-step; σL-wk; σR-wk)
open import proof.Param.RevealPair res using (rev2ℰ)
open import proof.Param.Reveal res using (exts-wkL′)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅-sym; _⟫_; ≅-src;
  sl-≅; sr-≅; !-≅; ？-≅; irr; ren-≅; ren-sr; subst-sr; rns; ren-after;
  renAfter; Agree; aself; ato; afrom; acto; acfrom; SRel; rself; rto;
  rfrom; rcto; rcfrom; Fuse; fself; fto; ffrom; fcto; fcfrom;
  subst-subst; subst-⇑; seqE; seq-fuse; preRen; idE; subst-varᵗ)
open import proof.TypeInTermSubst using (toRename-id-eq)

open Resizing.Resizing res
open SubstEnv∼

private
  variable
    Δ Θ k m n : ℕ

------------------------------------------------------------------------
-- Syntax
------------------------------------------------------------------------

-- no cast from a type in which a variable occurs reaches a variable
var-tgt-occ : ∀ {μ : Env∼ Δ} {Y Z : Fin Δ} {A : Ty Δ}
  → μ ⊢ A ∼ ＇ Y → NonVar A → Z ∈ᵗ A → ⊥
var-tgt-occ (id (＇ Y)) () z
var-tgt-occ (？_ c) nonvar-star ()
var-tgt-occ (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c n) nonvar-all (∈-all z) =
  var-tgt-occ c Anv z

inst-step : ∀ {V : Term m} {μ : Env∼ m} {A : Ty (suc m)} {B : Ty m}
  {c : instᵐ μ ⊢ A ∼ ⇑ᵗ B} {Anv : NonVar A} {z∈A : zero ∈ᵗ A}
  → Value V → (ne : B ≢ ★)
  → V ⟨ inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c ne ⟩ —→[ bind ★ ]
      ⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A) [ ＇ zero ] ↑ 〖 zero , ★ ↑ A 〗
        ⟨ ↑ᶜ (c [ ★/0 ]ᶜ) ⟩
inst-step {Anv = Anv} {z∈A} v ne = β-inst ⦃ Anv = Anv ⦄ ⦃ z∈A = z∈A ⦄ v ne

-- the closed body after the step, as a closing of c [ ★/0 ]ᶜ
module Cl {ν : Env∼ Δ} {νR : Env∼ Θ} {σR : Δ ⇒ˢ Θ}
    (sR : SubstEnv∼ ν νR σR) where

  νC : Env∼ (suc Θ)
  νC = renameEnv∼ wk↪ᵗ νR

  ρC : Θ ⇒ʳ suc Θ
  ρC = toRenameᵗ wk↪ᵗ

  eC : ∀ X → νC ‼ ρC X ≡ νR ‼ X
  eC = renameEnv∼-preserves wk↪ᵗ νR

  σM : suc Θ ⇒ˢ suc Θ
  σM X = renameᵗ ρC (singleSubᵗ ★ X)

  CI = close-inst-env {μ = νR}

  RC : SubstEnv∼ (instᵐ νR) νC σM
  RC = renAfter {ν′ = νC} ρC eC CI

  XE : SubstEnv∼ (instᵐ ν) νC (λ X → substᵗ σM (extsᵗ σR X))
  XE = seqE (λ X → refl) (inst-SubstEnv∼ sR) RC

  σC : Δ ⇒ˢ suc Θ
  σC X = substᵗ σM (extsᵗ σR (suc X))

  σC-eq : ∀ X → σC X ≡ renameᵗ ρC (σR X)
  σC-eq X = trans (substᵗ-rename σM suc (σR X)) (subst-varᵗ ρC (σR X))

  envR : ∀ {τ : Δ ⇒ˢ suc Θ} → (∀ X → σC X ≡ τ X) → SubstEnv∼ ν νC τ
  envR h = preRen {μ = ν} {instᵐ ν} suc (λ X → refl) h XE

  fuseR : ∀ {τ : Δ ⇒ˢ suc Θ} (h : ∀ X → σC X ≡ τ X)
    → Fuse (close-inst-env {μ = ν}) (envR h) XE
  fself (fuseR h) zero = hrefl
  fself (fuseR h) (suc X) = sl-≅ (h X) _ ⟫ sr-≅ (h X) _
  fto (fuseR h) zero e = hrefl
  fto (fuseR h) (suc X) e = sl-≅ (h X) _
  ffrom (fuseR h) zero ()
  ffrom (fuseR h) (suc X) e = sr-≅ (h X) _
  fcto (fuseR h) zero ()
  fcto (fuseR h) (suc X) e = sl-≅ (h X) _
  fcfrom (fuseR h) zero ()
  fcfrom (fuseR h) (suc X) e = sr-≅ (h X) _

  castR : ∀ {τ : Δ ⇒ˢ suc Θ} (h : ∀ X → σC X ≡ τ X) {A B}
      (c : instᵐ ν ⊢ A ∼ ⇑ᵗ B)
    → subst∼ (envR h) (c [ ★/0 ]ᶜ)
      ≅ᶜ ↑ᶜ ((subst-right-∼ (substᵗ-shift σR B)
              (subst∼ (inst-SubstEnv∼ sR) c)) [ ★/0 ]ᶜ)
  castR h {B = B} c =
    subst-sr (envR h) (shift-openᵗ B ★) _
    ⟫ subst-subst (fuseR h) c
    ⟫ ≅-sym (subst-subst (seq-fuse (λ X → refl) (inst-SubstEnv∼ sR) RC) c)
    ⟫ ≅-sym (rns ρC eC (ren-after {ν′ = νC} ρC eC CI) Z)
    ⟫ ≅-sym (ren-≅ {ρ = ρC} eC eC (subst-sr CI (substᵗ-shift σR B) Z))
    ⟫ ≅-sym (ren-sr {μ = νR} {νC} ρC eC (shift-openᵗ (substᵗ σR B) ★) _)
    where
    Z = subst∼ (inst-SubstEnv∼ sR) c

  RC-suc : SRel suc RC (renAfter {ν′ = νC} ρC eC (idE {μ = νR}))
  rself RC-suc X = hrefl
  rto RC-suc X e e′ = !-≅ hrefl
  rfrom RC-suc X e e′ = ？-≅ hrefl
  rcto RC-suc X e e′ = !-≅ hrefl
  rcfrom RC-suc X e e′ = ？-≅ hrefl

  -- envR has the casts of sR renamed along ρC
  envR-old : ∀ {τ : Δ ⇒ˢ suc Θ} (h : ∀ X → σC X ≡ τ X)
    → Agree (λ Y → Y) (renAfter {ν′ = νC} ρC eC sR) (envR h)
  aself (envR-old h) X =
    sl-≅ (h X) _ ⟫ sr-≅ (h X) _ ⟫ subst-⇑ ρC eC RC-suc (self sR X)
  ato (envR-old h) X e e′ =
    sl-≅ (h X) _ ⟫ subst-⇑ ρC eC RC-suc (to-★ sR X e)
    ⟫ irr (λ q → rename∼ ρC eC (to-★ sR X q)) e e′
  afrom (envR-old h) X e e′ =
    sr-≅ (h X) _ ⟫ subst-⇑ ρC eC RC-suc (from-★ sR X e)
    ⟫ irr (λ q → rename∼ ρC eC (from-★ sR X q)) e e′
  acto (envR-old h) X e e′ =
    sl-≅ (h X) _ ⟫ subst-⇑ ρC eC RC-suc (cross-to-★ sR X e)
    ⟫ irr (λ q → rename∼ ρC eC (cross-to-★ sR X q)) e e′
  acfrom (envR-old h) X e e′ =
    sr-≅ (h X) _ ⟫ subst-⇑ ρC eC RC-suc (cross-from-★ sR X e)
    ⟫ irr (λ q → rename∼ ρC eC (cross-from-★ sR X q)) e e′

------------------------------------------------------------------------
-- Reads along agreeing closings
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL τL′ : Δ ⇒ˢ m} {τR τR′ : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    {sL′ : SubstEnv∼ μ νL τL′} {sR′ : SubstEnv∼ μ νR τR′} where

  Reads-agree : Reads w ρ sL sR → Agree (λ Y → Y) sL sL′
    → Agree (λ Y → Y) sR sR′ → Reads w ρ sL′ sR′
  Reads-agree r aL aR = record
    { eqL = λ X → trans (≅-src (aself aL X)) (eqL r X)
    ; eqR = λ X → trans (≅-src (aself aR X)) (eqR r X)
    ; reflL = λ X → Refl-≅ (≅-sym (aself aL X)) (reflL r X)
    ; reflR = λ X → Refl-≅ (≅-sym (aself aR X)) (reflR r X)
    ; tags = tg }
    where
    tg : ∀ X → μ ‼ X ≢ X∼X → Tag w ρ sL′ sR′ X
    tg X ne = tag (tlook t) (tpin t) tl tr fl fr
      where
      t = tags r X ne
      tl : ∀ {u} (e : μ ‼ X ≡ u) (t′ : VarTo★ u)
        → TagTo (toW sL′ X e t′) (tα t)
      tl e to★-dynamic = retag (ato aL X e e) (toL t e to★-dynamic)
      tl e to★-cross = retag (acto aL X e e) (toL t e to★-cross)
      tr : ∀ {u} (e : μ ‼ X ≡ u) (t′ : VarTo★ u)
        → TagTo (toW sR′ X e t′) (tα′ t)
      tr e to★-dynamic = retag (ato aR X e e) (toR t e to★-dynamic)
      tr e to★-cross = retag (acto aR X e e) (toR t e to★-cross)
      fl : ∀ {u} (e : μ ‼ X ≡ u) (t′ : ★ToVar u)
        → TagFrom (fromW sL′ X e t′) (tα t)
      fl e from★-dynamic = reprj (afrom aL X e e) (fromL t e from★-dynamic)
      fl e from★-cross = reprj (acfrom aL X e e) (fromL t e from★-cross)
      fr : ∀ {u} (e : μ ‼ X ≡ u) (t′ : ★ToVar u)
        → TagFrom (fromW sR′ X e t′) (tα′ t)
      fr e from★-dynamic = reprj (afrom aR X e e) (fromR t e from★-dynamic)
      fr e from★-cross = reprj (acfrom aR X e e) (fromR t e from★-cross)

------------------------------------------------------------------------
-- The case
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    ⦃ Anv : NonVar A ⦄ ⦃ z∈A : zero ∈ᵗ A ⦄
    {c : instᵐ μ ⊢ A ∼ ⇑ᵗ B} {ne : B ≢ ★}
    (ih : CastLemma (c [ ★/0 ]ᶜ)) where

  -- the closed cast, in its `inst` branch
  ic : ∀ {ν : Env∼ m} {τ : Δ ⇒ˢ m} (s : SubstEnv∼ μ ν τ)
    → substᵗ τ B ≢ ★ → ν ⊢ `∀ (substᵗ (extsᵗ τ) A) ∼ substᵗ τ B
  ic {τ = τ} s nτ =
    inst_ ⦃ substNonVar (extsᵗ τ) Anv ⦄ ⦃ subst-∈ᵗ z∈A var-∈ ⦄
      (subst-right-∼ (substᵗ-shift τ B) (subst∼ (inst-SubstEnv∼ s) c)) nτ

  -- renaming by suc under a binder is the weakening
  ext-wk : ∀ (C : Ty (suc m))
    → renameᵗ (extᵗ suc) C ≡ renameᵗ (extᵗ (wkFin (≼-step ≼-refl))) C
  ext-wk C = renameᵗ-cong C pt
    where
    pt : ∀ X → extᵗ suc X ≡ extᵗ (wkFin (≼-step ≼-refl)) X
    pt zero = refl
    pt (suc X) = cong (λ Y → suc (suc Y)) (sym (toRename-id-eq X))

  instℰ : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR
    → (nL : substᵗ τL B ≢ ★) (nR : substᵗ τR B ≢ ★)
    → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ (`∀ A) V V′
    → ℰ k w ρ B (V ⟨ ic sL nL ⟩) (V′ ⟨ ic sR nR ⟩)
  instℰ zero r nL nR v v′ h = tt
  instℰ (suc k) {m} {n} {w} {ρ} {νL} {νR} {τL} {τR} {sL} {sR} r nL nR
      {V} {V′} v v′ (h₀ , hf) =
    ℰ-antiL k (inst-step v nL)
      (ℰ-antiR k e₁ (↠-step (inst-step v′ nR) ↠-refl)
        (ℰ-cong eqρ refl refl
          (ℰ-bind k (cast _) (cast _) inner
            (Cont-≅ (≅-sym (CL.castR hL c)) (≅-sym (CR.castR hR c))
              (castCont (c [ ★/0 ]ᶜ) ih k reads₂)))))
    where
    module CL = Cl sL
    module CR = Cl sR

    AL = substᵗ (extsᵗ τL) A
    AR = substᵗ (extsᵗ τR) A

    -- the world after both allocations, with the new names paired
    ρr : Interp Δ (suc m) (suc n)
    ρr = wkᴵ P1 P1 ρ
    κ★ = RA-kripke ρr ★
    w₀ : World k (suc m) n
    w₀ = allocL ⌊ w ⌋
    rl : Rel k
    rl = restrictS (PairRel {m₀ = m} {n₀ = n} ★ ★ (RA ρr ★))
      (PairRel-kripke ★ ★ κ★) k
    w₂ : World k (suc m) (suc n)
    w₂ = pairW (allocR w₀) zero zero rl (fresh-new ⌊ w ⌋)
    e₁ : w₂ ⊒ w₀
    e₁ = ⊒-trans (⊒-pair {α = zero} {α′ = zero}) ⊒-allocR
    e₃ : w₂ ⊒ ⌊ w ⌋
    e₃ = ⊒-trans e₁ ⊒-allocL

    eqρ : ρr ≡ stepᴵ (bind ★) ρ ↑ᴵ e₁
    eqρ = sym (trans (wkᴵ-trans P1 (leL e₁) ≼-refl (leR e₁) ρ)
      (wkᴵ-≡ (≼-trans P1 (leL e₁)) P1 (≼-trans ≼-refl (leR e₁)) P1 ρ))

    fL : ∀ X → zero ∉ᵗ σL ρr X
    fL X = subst (zero ∉ᵗ_) (sym (σL-wk P1 P1 ρ X)) (∉-step ≼-refl (σL ρ X))

    fR : ∀ X → zero ∉ᵗ σR ρr X
    fR X = subst (zero ∉ᵗ_) (sym (σR-wk P1 P1 ρ X)) (∉-step ≼-refl (σR ρ X))

    hL : ∀ X → CL.σC X ≡ σL ρr X
    hL X = trans (CL.σC-eq X)
      (trans (cong (wkTy P1) (eqL r X)) (sym (σL-wk P1 P1 ρ X)))
    hR : ∀ X → CR.σC X ≡ σR ρr X
    hR X = trans (CR.σC-eq X)
      (trans (cong (wkTy P1) (eqR r X)) (sym (σR-wk P1 P1 ρ X)))

    reads₂ : Reads w₂ ρr (CL.envR hL) (CR.envR hR)
    reads₂ = Reads-agree
      (Reads-wk e₃ (envL P1 νL) (envL P1 νR) (Reads-⌊⌋ r))
      (CL.envR-old hL) (CR.envR-old hR)

    -- the instances at the new names
    annIL : substᵗ (extsᵗ (σL ρr)) A ≡ bind ★ ▷ᵇ AL
    annIL = sym (trans (ext-wk AL)
      (trans (cong (renameᵗ (extᵗ (wkFin P1)))
        (substᵗ-cong A (exts-cong (eqL r))))
        (exts-wkL′ P1 P1 ρ A)))
    annIR : substᵗ (extsᵗ (σR ρr)) A ≡ bind ★ ▷ᵇ AR
    annIR = sym (trans (ext-wk AR)
      (trans (cong (renameᵗ (extᵗ (wkFin P1)))
        (substᵗ-cong A (exts-cong (eqR r))))
        (exts-wkR′ P1 P1 ρ A)))

    inst0 : ℰ k w₂ (nameE zero zero ∷ ρr) A
      (⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ AL) [ ＇ zero ])
      (⇑ᵗᵐ V′ ⦂∀ (bind ★ ▷ᵇ AR) [ ＇ zero ])
    inst0 = ℰ-cong refl
      (cong (λ C → ⇑ᵗᵐ V ⦂∀ C [ ＇ zero ]) annIL)
      (cong (λ C → ⇑ᵗᵐ V′ ⦂∀ C [ ＇ zero ]) annIR)
      (clauseW k h₀ w₂ e₃ (＇ zero) (＇ zero)
        (SealedS (lvl (suc m) zero) (lvl (suc n) zero))
        (SealedS-kripke (lvl (suc m) zero) (lvl (suc n) zero)))

    annL : substᵗ (σL (nameE zero zero ∷ ρr)) A ≡ AL
    annL = trans (annBody ρ A)
      (substᵗ-cong A (exts-cong (λ X → sym (eqL r X))))
    annR : substᵗ (σR (nameE zero zero ∷ ρr)) A ≡ AR
    annR = trans (annBodyR ρ A)
      (substᵗ-cong A (exts-cong (λ X → sym (eqR r X))))

    inner : ℰ k w₂ ρr (A [ ★ ]ᵗ)
      ((⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ AL) [ ＇ zero ]) ↑ 〖 zero , ★ ↑ AL 〗)
      ((⇑ᵗᵐ V′ ⦂∀ (bind ★ ▷ᵇ AR) [ ＇ zero ]) ↑ 〖 zero , ★ ↑ AR 〗)
    inner = ℰ-comp k ρr ★ A
      (ℰ-cong refl
        (cong (λ C → (⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ AL) [ ＇ zero ])
          ↑ 〖 zero , ★ ↑ C 〗) annL)
        (cong (λ C → (⇑ᵗᵐ V′ ⦂∀ (bind ★ ▷ᵇ AR) [ ＇ zero ])
          ↑ 〖 zero , ★ ↑ C 〗) annR)
        (rev2ℰ {w = w₂} ρr P1 P1 κ★ here (∉-step ≼-refl ★)
          (∉-step ≼-refl ★) fL fR A inst0))

  private
    noStarC : ∀ {τ : Δ ⇒ˢ m} → substᵗ τ B ≡ ★ → ⊥
    noStarC = noStar B ne
      (λ Y eq → var-tgt-occ (subst-right-∼ (cong ⇑ᵗ eq) c) Anv z∈A)

  caseInst : CastLemma ((inst c) ne)
  caseInst k w ρ {τL = τL} {τR} sL sR r v v′ h
      with substᵗ τL B ≟Ty ★ | substᵗ τR B ≟Ty ★
  caseInst k w ρ {τL = τL} {τR} sL sR r v v′ h | yes eq | _ =
    absurdₚ (noStarC eq)
  caseInst k w ρ {τL = τL} {τR} sL sR r v v′ h | no nL | yes eq =
    absurdₚ (noStarC eq)
  caseInst k w ρ {τL = τL} {τR} sL sR r v v′ h | no nL | no nR =
    instℰ k r nL nR v v′ h
