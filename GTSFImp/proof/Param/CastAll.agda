{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastAll (res : Resizing) where

-- File Charter:
--   * The `∀ᶜ` case of the parametricity cast lemma
--     (notes/parametricity.md, Sections 5 and 8): from the lemma at the
--     body cast c, the lemma at `∀ᶜ c`.
--   * The cast value is inert.  In the `∀` clause at w′, T, T′, R both
--     sides step by `β-∀` to the value's own type application under the
--     opened cast `c [ T ]ᶜ`.  That cast is c read through the closing
--     that puts `refl∼ T` at variable 0 and the old closing, renamed
--     into w′, at the others (`castEq`, by `srn` and `subst-subst`);
--     the value's `∀` clause and `castCont c` finish by `ℰ-bind`.
--   * `Reads-cons`: the hypotheses `Reads` at an interpretation with
--     one more entry, from closings that agree with the old ones at the
--     old variables (also used by `gen` and `inst`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Data.Vec using (_∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)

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
open import proof.Param.CastFun res using (Cont-≅)
open import proof.Param.RevealSyntax res using (σL-wk; σR-wk)
open import proof.Param.Reveal res using (exts-wkL′)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.Param.Closure res using (∀ᶜ-step; Refl-refl)
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅-sym; _⟫_; ≅-src;
  sl-≅; sr-≅; !-≅; ？-≅; irr; Agree; aself; ato; afrom; acto; acfrom;
  SRel; rself; rto; rfrom; rcto; rcfrom; srn; subst-subst; subst-⇑;
  seqE; seq-fuse; preRen; pre-rel; renAfter; openE; idE; subst-varᵗ)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res
open SubstEnv∼

private
  variable
    Δ k m n : ℕ

------------------------------------------------------------------------
-- Reads at one more entry
------------------------------------------------------------------------

Refl-≅ : ∀ {μ μ′ : Env∼ m} {A B A′ B′ : Ty m} {c : μ ⊢ A ∼ B}
  {c′ : μ′ ⊢ A′ ∼ B′} → c ≅ᶜ c′ → Refl c → Refl c′
Refl-≅ hrefl r = r

retag : ∀ {μ μ′ : Env∼ m} {T T′ : Ty m} {c : μ ⊢ T ∼ ★}
  {c′ : μ′ ⊢ T′ ∼ ★} {α} → c′ ≅ᶜ c → TagTo c α → TagTo c′ α
retag hrefl t = t

reprj : ∀ {μ μ′ : Env∼ m} {T T′ : Ty m} {c : μ ⊢ ★ ∼ T}
  {c′ : μ′ ⊢ ★ ∼ T′} {α} → c′ ≅ᶜ c → TagFrom c α → TagFrom c′ α
reprj hrefl t = t

module _ {μ : Env∼ Δ} {v : Var∼} {w : World k m n}
    {ρ : Interp Δ m n} {E : Entry m n} {νL : Env∼ m} {νR : Env∼ n}
    {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n} {sL : SubstEnv∼ μ νL τL}
    {sR : SubstEnv∼ μ νR τR} {τL′ : suc Δ ⇒ˢ m} {τR′ : suc Δ ⇒ˢ n}
    {sL′ : SubstEnv∼ (v ∷ μ) νL τL′} {sR′ : SubstEnv∼ (v ∷ μ) νR τR′}
    where

  Reads-cons : Reads w ρ sL sR → Agree suc sL sL′ → Agree suc sR sR′
    → τL′ zero ≡ entryL E → τR′ zero ≡ entryR E
    → Refl (self sL′ zero) → Refl (self sR′ zero)
    → (v ≢ X∼X → Tag w (E ∷ ρ) sL′ sR′ zero)
    → Reads w (E ∷ ρ) sL′ sR′
  Reads-cons r aL aR e0L e0R r0L r0R t0 = record
    { eqL = eL ; eqR = eR ; reflL = rL ; reflR = rR ; tags = tg }
    where
    eL : ∀ X → τL′ X ≡ σL (E ∷ ρ) X
    eL zero = e0L
    eL (suc X) = trans (≅-src (aself aL X)) (eqL r X)
    eR : ∀ X → τR′ X ≡ σR (E ∷ ρ) X
    eR zero = e0R
    eR (suc X) = trans (≅-src (aself aR X)) (eqR r X)
    rL : ∀ X → Refl (self sL′ X)
    rL zero = r0L
    rL (suc X) = Refl-≅ (≅-sym (aself aL X)) (reflL r X)
    rR : ∀ X → Refl (self sR′ X)
    rR zero = r0R
    rR (suc X) = Refl-≅ (≅-sym (aself aR X)) (reflR r X)
    tg : ∀ X → (v ∷ μ) ‼ X ≢ X∼X → Tag w (E ∷ ρ) sL′ sR′ X
    tg zero ne = t0 ne
    tg (suc X) ne = tag (tlook t) (tpin t) tl tr fl fr
      where
      t = tags r X ne
      tl : ∀ {u} (e : μ ‼ X ≡ u) (t′ : VarTo★ u)
        → TagTo (toW sL′ (suc X) e t′) (tα t)
      tl e to★-dynamic = retag (ato aL X e e) (toL t e to★-dynamic)
      tl e to★-cross = retag (acto aL X e e) (toL t e to★-cross)
      tr : ∀ {u} (e : μ ‼ X ≡ u) (t′ : VarTo★ u)
        → TagTo (toW sR′ (suc X) e t′) (tα′ t)
      tr e to★-dynamic = retag (ato aR X e e) (toR t e to★-dynamic)
      tr e to★-cross = retag (acto aR X e e) (toR t e to★-cross)
      fl : ∀ {u} (e : μ ‼ X ≡ u) (t′ : ★ToVar u)
        → TagFrom (fromW sL′ (suc X) e t′) (tα t)
      fl e from★-dynamic = reprj (afrom aL X e e) (fromL t e from★-dynamic)
      fl e from★-cross = reprj (acfrom aL X e e) (fromL t e from★-cross)
      fr : ∀ {u} (e : μ ‼ X ≡ u) (t′ : ★ToVar u)
        → TagFrom (fromW sR′ (suc X) e t′) (tα′ t)
      fr e from★-dynamic = reprj (afrom aR X e e) (fromR t e from★-dynamic)
      fr e from★-cross = reprj (acfrom aR X e e) (fromR t e from★-cross)

------------------------------------------------------------------------
-- The opened cast, as a closing of c
------------------------------------------------------------------------

exts-cong : ∀ {Θ} {σ τ : Δ ⇒ˢ Θ} → (∀ X → σ X ≡ τ X)
  → ∀ X → extsᵗ σ X ≡ extsᵗ τ X
exts-cong h zero = refl
exts-cong h (suc X) = cong ⇑ᵗ (h X)

-- s : SubstEnv∼ μ ν τ is renamed along p and then opened at T: the
-- closing of the opened, renamed cast
module Open {μ : Env∼ Δ} {m′} {ν : Env∼ m} {τ : Δ ⇒ˢ m}
    (s : SubstEnv∼ μ ν τ) (p : m ≼ m′) (T : Ty m′) where

  π : m ⇒ʳ m′
  π = wkFin p

  eπ : ∀ X → renameEnv∼ (emb p) ν ‼ π X ≡ ν ‼ X
  eπ = envL p ν

  ν′ : Env∼ m′
  ν′ = renameEnv∼ (emb p) ν

  eX : ∀ X → extᵐ ν′ ‼ extᵗ π X ≡ extᵐ ν ‼ X
  eX = extᵐ-rename π eπ

  σM : suc m ⇒ˢ m′
  σM X = singleSubᵗ T (extᵗ π X)

  M : SubstEnv∼ (extᵐ ν) ν′ σM
  M = preRen {μ = extᵐ ν} {extᵐ ν′} (extᵗ π) eX (λ X → refl) (openE T)

  σC : suc Δ ⇒ˢ m′
  σC X = substᵗ σM (extsᵗ τ X)

  σC-suc : ∀ X → σC (suc X) ≡ wkTy p (τ X)
  σC-suc X = trans (substᵗ-rename σM suc (τ X)) (subst-varᵗ π (τ X))

  env : ∀ {τ′ : suc Δ ⇒ˢ m′} → (∀ X → σC X ≡ τ′ X)
    → SubstEnv∼ (extᵐ μ) ν′ τ′
  env h = seqE h (ext-SubstEnv∼ s) M

  castEq : ∀ {τ′ : suc Δ ⇒ˢ m′} (h : ∀ X → σC X ≡ τ′ X) {A B}
    (c : extᵐ μ ⊢ A ∼ B)
    → rename∼ (extᵗ π) eX (subst∼ (ext-SubstEnv∼ s) c) [ T ]ᶜ
      ≅ᶜ subst∼ (env h) c
  castEq h c =
    srn (extᵗ π) eX
      (pre-rel {μ = extᵐ ν} {extᵐ ν′} (extᵗ π) eX (λ X → refl) (openE T))
      (subst∼ (ext-SubstEnv∼ s) c)
    ⟫ subst-subst (seq-fuse h (ext-SubstEnv∼ s) M) c

  M-suc : SRel suc M (renAfter {ν′ = ν′} π eπ (idE {μ = ν}))
  rself M-suc X = hrefl
  rto M-suc X e e′ = !-≅ hrefl
  rfrom M-suc X e e′ = ？-≅ hrefl
  rcto M-suc X e e′ = !-≅ hrefl
  rcfrom M-suc X e e′ = ？-≅ hrefl

  -- at the old variables, the closing has the casts of s renamed
  old : ∀ {τ′ : suc Δ ⇒ˢ m′} (h : ∀ X → σC X ≡ τ′ X)
    → Agree suc (renAfter {ν′ = ν′} π eπ s) (env h)
  aself (old h) X =
    sl-≅ (h (suc X)) _ ⟫ sr-≅ (h (suc X)) _
    ⟫ subst-⇑ π eπ M-suc (self s X)
  ato (old h) X e e′ =
    sl-≅ (h (suc X)) _ ⟫ subst-⇑ π eπ M-suc (to-★ s X e)
    ⟫ irr (λ q → rename∼ π eπ (to-★ s X q)) e e′
  afrom (old h) X e e′ =
    sr-≅ (h (suc X)) _ ⟫ subst-⇑ π eπ M-suc (from-★ s X e)
    ⟫ irr (λ q → rename∼ π eπ (from-★ s X q)) e e′
  acto (old h) X e e′ =
    sl-≅ (h (suc X)) _ ⟫ subst-⇑ π eπ M-suc (cross-to-★ s X e)
    ⟫ irr (λ q → rename∼ π eπ (cross-to-★ s X q)) e e′
  acfrom (old h) X e e′ =
    sr-≅ (h (suc X)) _ ⟫ subst-⇑ π eπ M-suc (cross-from-★ s X e)
    ⟫ irr (λ q → rename∼ π eπ (cross-from-★ s X q)) e e′

  -- variable 0 is read as refl∼ T
  refl0 : ∀ {τ′ : suc Δ ⇒ˢ m′} (h : ∀ X → σC X ≡ τ′ X)
    → Refl (self (env h) zero)
  refl0 h = Refl-≅ (≅-sym (sl-≅ (h zero) _ ⟫ sr-≅ (h zero) _))
    (Refl-refl T)

------------------------------------------------------------------------
-- The case
------------------------------------------------------------------------

-- a value's `∀` clause, at any stage (vacuous at stage 0)
clauseW : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
  {A : Ty (suc Δ)} {V V′} → 𝒱 k w ρ (`∀ A) V V′
  → ∀ {m′ n′} (w′ : World k m′ n′) (e : w′ ⊒ w)
    (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
  → ℰ k w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) A
      (wkTm (leL e) V ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) A [ T ])
      (wkTm (leR e) V′ ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) A [ T′ ])
clauseW zero h w′ e T T′ R κ = tt
clauseW (suc k) (h₀ , hf) w′ e T T′ R κ = down hf w′ e T T′ R κ

module _ {μ : Env∼ Δ} {A B : Ty (suc Δ)} {c : extᵐ μ ⊢ A ∼ B}
    (ih : CastLemma c) where

  inst∀ : ∀ k {m n} {w : World (suc k) m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR → ∀ {V V′} → Value V → Value V′
    → 𝒱 k ⌊ w ⌋ ρ (`∀ A) V V′
    → ∀ {m′ n′} (w′ : World (suc k) m′ n′) (e : w′ ⊒ w)
      (T : Ty m′) (T′ : Ty n′) (R : SemRel) (κ : Kripke R)
    → ℰ (suc k) w′ (ρ ↑ᴵ e ,ᴵ sem T T′ R κ) B
        (wkTm (leL e) (V ⟨ subst∼ sL (∀ᶜ c) ⟩)
          ⦂∀ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) B [ T ])
        (wkTm (leR e) (V′ ⟨ subst∼ sR (∀ᶜ c) ⟩)
          ⦂∀ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) B [ T′ ])
  inst∀ k {ρ = ρ} {νL} {νR} {τL} {τR} {sL} {sR} r {V} {V′} v v′ h₀
      w′ e T T′ R κ =
    ℰ-antiL k (pure-step (∀ᶜ-step {C = T} wv (tyL B)))
      (ℰ-antiR k ⊒-refl
        (↠-step (pure-step (∀ᶜ-step {C = T′} wv′ (tyR B))) ↠-refl)
        (ℰ-cong (sym (wkᴵ-refl _)) refl refl
          (ℰ-bind k (cast _) (cast _) inner
            (Cont-≅ (OL.castEq hL c) (OR.castEq hR c)
              (castCont c ih k reads*)))))
    where
    p = leL e
    q = leR e
    wv = renameᵗᵐ-preserves-Value (emb p) v
    wv′ = renameᵗᵐ-preserves-Value (emb q) v′
    ρ* = ρ ↑ᴵ e ,ᴵ sem T T′ R κ

    module OL = Open sL p T
    module OR = Open sR q T′

    tyL : ∀ C → renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ τL) C)
      ≡ substᵗ (extsᵗ (σL (ρ ↑ᴵ e))) C
    tyL C = trans
      (cong (renameᵗ (extᵗ (wkFin p))) (substᵗ-cong C (exts-cong (eqL r))))
      (exts-wkL′ p q ρ C)
    tyR : ∀ C → renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ τR) C)
      ≡ substᵗ (extsᵗ (σR (ρ ↑ᴵ e))) C
    tyR C = trans
      (cong (renameᵗ (extᵗ (wkFin q))) (substᵗ-cong C (exts-cong (eqR r))))
      (exts-wkR′ p q ρ C)

    hL : ∀ X → OL.σC X ≡ σL ρ* X
    hL zero = refl
    hL (suc X) = trans (OL.σC-suc X)
      (trans (cong (wkTy p) (eqL r X)) (sym (σL-wk p q ρ X)))
    hR : ∀ X → OR.σC X ≡ σR ρ* X
    hR zero = refl
    hR (suc X) = trans (OR.σC-suc X)
      (trans (cong (wkTy q) (eqR r X)) (sym (σR-wk p q ρ X)))

    reads* : Reads ⌊ w′ ⌋ ρ* (OL.env hL) (OR.env hR)
    reads* = Reads-cons
      (Reads-wk ⌊ e ⌋ᵉ (envL p νL) (envL q νR) (Reads-⌊⌋ r))
      (OL.old hL) (OR.old hR) refl refl (OL.refl0 hL) (OR.refl0 hR)
      (λ ne → ⊥-elim (ne refl))

    inner : ℰ k ⌊ w′ ⌋ ρ* A
      (wkTm p V ⦂∀ renameᵗ (extᵗ (wkFin p)) (substᵗ (extsᵗ τL) A) [ T ])
      (wkTm q V′ ⦂∀ renameᵗ (extᵗ (wkFin q)) (substᵗ (extsᵗ τR) A) [ T′ ])
    inner = ℰ-cong refl
      (cong (λ C → wkTm p V ⦂∀ C [ T ]) (sym (tyL A)))
      (cong (λ C → wkTm q V′ ⦂∀ C [ T′ ]) (sym (tyR A)))
      (clauseW k h₀ ⌊ w′ ⌋ ⌊ e ⌋ᵉ T T′ R κ)

  all𝒱 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
    → Reads w ρ sL sR → ∀ {V V′} → Value V → Value V′
    → 𝒱 k w ρ (`∀ A) V V′
    → 𝒱 k w ρ (`∀ B) (V ⟨ subst∼ sL (∀ᶜ c) ⟩) (V′ ⟨ subst∼ sR (∀ᶜ c) ⟩)
  all𝒱 zero r v v′ h = tt
  all𝒱 (suc k) r v v′ (h₀ , hf) =
    all𝒱 k (Reads-⌊⌋ r) v v′ h₀
    , up (λ {m′} {n′} w′ e T T′ R κ → inst∀ k r v v′ h₀ w′ e T T′ R κ)

  case∀ : CastLemma (∀ᶜ c)
  case∀ k w ρ sL sR r v v′ h =
    ℰ-val k (v 《 all 》) (v′ 《 all 》) (all𝒱 k r v v′ h)
