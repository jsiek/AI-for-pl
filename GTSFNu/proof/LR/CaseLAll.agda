module proof.LR.CaseLAll where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `∀ᶜ` (notes/logrel-dgg.md, "The left cast alone"): the right value
--     does not move.  In each `∀` clause the producer takes the source's
--     clause at the same new names and returns its tag (fix A+,
--     notes/step2-f2-options.md).
--   * `∀⊑` to `∀⊑` (`caseLAllOnly`): case 7's `MainO` without the right's
--     cast (`MainOL`): the left takes `β-∀•`, the source's clause runs,
--     then the induction hypothesis at the left's body against the
--     right's value.  Example: left `∀ᶜ (id X ↦ id ★)` from `∀X.X→★`,
--     right `ƛ y. y`, at `∀X.X→★ ⊑ ★→★`.  Into `★` the right's injection
--     carries over (`injOf-cast`).
--   * `∀⊑∀` to `∀⊑∀` (`caseLAllPair`): `Case7Pair`'s `MainP` without the
--     right's cast (`MainPL`): the left takes `β-∀•`, the right's `V •`
--     is the source clause's.  Example: left `∀ᶜ (id X ↦ id X)`, right
--     `Λ ƛ y. y`, at `∀X.X→X ⊑ ∀Y.Y→Y`.
--   * Over a dead variable into `★` (`caseLAllDead`, `∀⊑★` on both
--     sides): the right is injected at `∀★`; in its clause both
--     instantiate, the left also takes `β-∀•` (`MainDL`); the hypotheses
--     under the dead binder (`hypDead`) have no base case (`VarI-extD`).
--     Example: left `∀ᶜ (id ★)`, right `(Λ ($1 ⟨ℕ!⟩)) ⟨∀★!⟩`, at
--     `∀X.★ ⊑ ★`.
--   * The impossible shapes are in `proof.LR.CaseLAllShapes`.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (suc; zero)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans)
open import Types
open import Consistency
open import Coercion using (SealEnv; _⊢_⇝_; keepˢ; renameᵐ⇝; ⌈_⌉ˢ)
open import CastTerms using ($; Inert; Term; Value; _•; _⟨_⟩; _《_》; all; inj;
  renameᵗᵐ; ƛ_; Λ_; ⊢•; ⊢⟨⟩)
open import Reduction using (β-∀•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.InterpProps using (mvXY; mvX★; Typedᴿ-≡; leaf-ren≡; ℰᵍ-≡)
open import proof.LR.CastLemma using (EnvAt; agree-refl; atE; castˢ; envAt;
  evC; evE; fromW; fromW-≅; keepC; keepE; nv⊑var; renSE; ren≡★; sealE; toW;
  toW-≅; ≅ᶜ-⟨⟩ˢ; 𝒱→only; CastCaseL; CastHyp; CastHyp-↑; CastRel-map; VarI;
  _⟪_⟫; eL; eR; es; igR; okR; only→𝒱; rvN; sL; sR; srcI; starFree; starFreeR;
  var; varF; σL; σR)
open import proof.LR.Case7Body using (extAgree; extEnvAt; wkAt; PreB-only;
  Typedᴿ-only; hypOnly; δT)
open import proof.LR.RuntimeImprecision
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.Iff using (from; to)
open import proof.LR.ConvLemma using (PreB; PreB-↑; preB)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren; aself;
  ≅-sym)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case7Pair using (PreB-pair; hypPair; typed•; δTP)
open import proof.LR.CaseLAllShapes using (injOf-cast; ⊑ι-closed)
open import proof.LR.World
open import proof.LR.Clauses

------------------------------------------------------------------------
-- `∀⊑` to `∀⊑`
------------------------------------------------------------------------

module MainOL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (ih : CastCaseL c) (d : Dir)
    {Φs Φt : Corr Δ Δ′} (p₁ : only Φs ⊢ A ⊑ C′) (r₁ : only Φt ⊢ B ⊑ C′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (rights δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (tR : Typedᴿ w (substᵗ (δr δ) C′) Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  -- a clause of the target's, from the source's at the same tag
  module Clause {w′} (e : w′ ⊒ w) {n n′} (le : n′ ≤ n) (no : NewOnly w′)
      (t : Entry (suc (ΔL w′)) (ΔR w′))
      (src : ℰᵍ d n′ (leftW w′ t)
        (λ {m} le′ w″ e′ → 𝒱 d m p₁ w″
          (extOnlyI (entryᴼ no) ((srcI h ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr))
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    W₀ = leftW w′ t
    h₂ = hypOnly h′ no t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ no t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e tR))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ src)

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δT h′ no t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩) Qr
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql)) refl
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preC e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δT h′ no t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩) Vr′
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δT h′ no t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)))) nothing
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δT h′ no t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •) Vr′
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : ℰᵍ d n′ (leftW w′ t)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) Vr′
    out = ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′))) refl
      body

  -- the clause
  onlyCl : ∀ {n} → Only d n p₁ w (srcI h) Vl Vr
    → Only d n r₁ w δ Ll Vr
  onlyCl a e le no =
    proj₁ (a e le no) ,
    Clause.out e le no (proj₁ (a e le no)) (proj₂ (a e le no))

-- by the right type; into `★` the hypothesis's injection carries over
caseLAllOnly : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ C′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl) Vr
caseLAllOnly c ih {C′ = ★} d n Anv z p₁ Bnv zB r₁ w h pC {Vr = Vr} vl vr
    (t , i , a) =
  ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (injOf-cast c p₁ r₁ z zB {V = Vr} i ,
     from (only⇔ d n Bnv zB r₁ w)
       (MainOL.onlyCl c ih d p₁ r₁ w h pC vl t
         (to (only⇔ d n Anv z p₁ w) a)))
caseLAllOnly c ih {C′ = ＇ Y} d n Anv z p₁ Bnv zB r₁ w h pC vl vr hyp =
  ⊥-elim (nv⊑var p₁ Anv)
caseLAllOnly c ih {C′ = ‵ ι} d n Anv z p₁ Bnv zB r₁ w h pC vl vr hyp =
  ⊥-elim (⊑ι-closed p₁ z)
caseLAllOnly c ih {C′ = C₁ ⇒ C₂} d n Anv z p₁ Bnv zB r₁ w h pC vl vr
    (t , a) =
  ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (only→𝒱 d n Bnv zB r₁ (λ ()) w
      (MainOL.onlyCl c ih d p₁ r₁ w h pC vl t
        (𝒱→only d n Anv z p₁ w a)))
caseLAllOnly c ih {C′ = `∀ C₁} d n Anv z p₁ Bnv zB r₁ w h pC vl vr
    (t , a) =
  ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (only→𝒱 d n Bnv zB r₁ (λ ()) w
      (MainOL.onlyCl c ih d p₁ r₁ w h pC vl t
        (𝒱→only d n Anv z p₁ w a)))

------------------------------------------------------------------------
-- `∀⊑∀` to `∀⊑∀`
------------------------------------------------------------------------

module MainPL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {A B : Ty (suc Δ)} {C : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    (ih : CastCaseL c) (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ C) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (rights δ) (σR h) (`∀ C))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) (np : NewPair w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr

    -- the source's clause at the same new names
    tr = to (pair⇔ d n p₁ w) (proj₂ hyp) e le np

    t : Entry (suc (ΔL w′)) (ΔRᴺ np)
    t = proj₁ tr

    W₀ = pairW w′ np t
    h₂ = hypPair h′ np t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C) (Vr′ •)
    typedH = typed• h′ np t (PreB-↑ preC e) vr′
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) (`∀ C))
        (Typedᴿ-mono e (proj₁ hyp)))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) (Vr′ •)
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (proj₂ tr))

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C) Qr
      → ℰ d k r₁ w″ (δTP h′ np t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩) Qr
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql)) refl
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-pair h′ np t (PreB-↑ preC e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTP h′ np t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩) (Vr′ •)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δTP h′ np t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)))) nothing
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δTP h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •) (Vr′ •)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extPairI (entryᴺ np) (＇ βᴺ np) ((δ ↑ᴵ e) ↑ᴾ np)
            ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (Vr′ •)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′))) refl
      body

  goal : ℰ d n (∀⊑∀ r₁) w δ Ll Vr
  goal =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) vr
      (from (pair⇔ d n r₁ w) (λ e le np → Clause.out e le np))

caseLAllPair : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C : Ty (suc Δ′)} d n {Φs Φt : Corr Δ Δ′}
      (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ C) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (rights δ) (σR h) (`∀ C)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl) Vr
caseLAllPair c ih d n p₁ r₁ w h pC vl vr hyp =
  MainPL.goal c ih d n p₁ r₁ w h pC vl vr hyp

------------------------------------------------------------------------
-- VarI under one more dead variable: it has no base case
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m} V V′
      → 𝒱 d m (X⊑Y (↔-dead x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x {m} V V′ =
      mvXY d m w (↔-dead x) x δ₂s δ₁s V V′
        (sym (lvs _))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-dead x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x {m} w′ e {V} {V′} =
      mvXY d m w′ x (↔-dead x) (δ₁t ↑ᴵ e) (δ₂t ↑ᴵ e) V V′
        (leaf-ren≡ (ρL e) (ρR e) δ₁t δ₂t (lvt _))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m} V V′
      → 𝒱 d m (X⊑★ (only-dead o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o {m} V V′ =
      mvX★ d m w (only-dead o) o δ₂s δ₁s V V′
        (sym (lvs _))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-dead o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o {m} w′ e {V} {V′} =
      mvX★ d m w′ o (only-dead o) (δ₁t ↑ᴵ e) (δ₂t ↑ᴵ e) V V′
        (leaf-ren≡ (ρL e) (ρR e) δ₁t δ₂t (lvt _))

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ (suc Z)) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y′ V → castˢ eR₁ (SubstEnv∼.self sR₁ Y′) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ Y′) V
    selfR Y′ V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y′))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ (suc Z) eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y eq t) V ≡ castˢ eR₂ (toW sR₂ Y eq t) V
    toR Y eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V
        ≡ castˢ eL₂ (fromW sL₂ (suc Z) eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y eq t) V ≡ castˢ eR₂ (fromW sR₂ Y eq t) V
    fromR Y eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y eq eq t))

  VarI-extD : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → VarI (dead Φs) (dead Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) (↔-dead x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extD v) (↔-dead {X = Z} x) (↔-dead x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extD v) (only-dead {X = Z} o) (only-dead o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (vP x) (λ w′ e a → a)
      (toL Z eq t) (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extD v) (only-dead {X = Z} o) eq t k =
    CastRel-map d k w (vO o) (λ w′ e a → a)
      (toL Z eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ V V′ a → a) (uP x)
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extD v) (only-dead {X = Z} o) eq t k =
    CastRel-map d k w (λ V V′ a → a) (uO o)
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) (only-dead o)
      eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z) (toR Y′ eq′ t′)
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extD v) (only-dead {X = Z} o) (↔-dead {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z) (fromR Y′ eq′ t′)
      (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- The hypotheses under a dead binder, at a new pair of names
------------------------------------------------------------------------

private
  -- a composite renaming keeps the store's modes (`CastHyp-↑`'s)
  eT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (ν₀ : Env∼ Θ₀)
      (ν₂ : Env∼ Θ₂)
    → (∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
    → ∀ Y → ν₂ ‼ toRenameᵗ (π₂ ∘↪ π₁) Y ≡ ν₀ ‼ Y
  eT π₂ π₁ ν₀ ν₂ eν Y =
    trans (cong (ν₂ ‼_) (sym (toRenameᵗ-∘′ π₂ π₁ Y)))
      (trans (eν (toRenameᵗ π₁ Y)) (renameEnv∼-preserves π₁ ν₀ Y))

  cT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) {νE νC : Env∼ Θ₀}
    → EnvAt π₂ (renameEnv∼ π₁ νE) (renameEnv∼ π₁ νC)
    → EnvAt (π₂ ∘↪ π₁) νE νC
  cT π₂ π₁ {νE} {νC} k = envAt (eT π₂ π₁ νE (evE k) (keepE k))
    (eT π₂ π₁ νC (evC k) (keepC k)) (sealE k)

  aT : ∀ {Δ₀ Θ₀ Θ₁ Θ₂} {μ₀ : Env∼ Δ₀} {ν₀ νC₀ : Env∼ Θ₀} {σ₀ : Δ₀ ⇒ˢ Θ₀}
      (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (s : SubstEnv∼ μ₀ ν₀ σ₀)
      (k : EnvAt π₂ (renameEnv∼ π₁ ν₀) (renameEnv∼ π₁ νC₀))
    → Agree (λ Y → Y) (atE (cT π₂ π₁ k) s) (atE k (renSE π₁ s))
  aT {ν₀ = ν₀} π₂ π₁ s k =
    agree-ren {ν₂ = evE k} {evE k} (toRenameᵗ π₁) (toRenameᵗ π₂)
      (toRenameᵗ (π₂ ∘↪ π₁))
      (renameEnv∼-preserves π₁ ν₀) (keepE k) (eT π₂ π₁ ν₀ (evE k) (keepE k))
      refl (toRenameᵗ-∘′ π₂ π₁) (agree-refl (renSE π₁ s))

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w)
    (t : Entry (suc (ΔL w)) (ΔRᴺ np)) where

  private
    W₀ : World
    W₀ = pairW w np t

    eP : W₀ ⊒ w
    eP = pairW⊒ w np t

    hP = CastHyp-↑ h eP

  -- the target's and the source's interpretations of the body
  δTD δSD : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔRᴺ np)
  δTD = extOnlyI (entryᴺ np) (δ ↑ᴾ np)
  δSD = extOnlyI (entryᴺ np) (srcI h ↑ᴾ np)

  hypDead : CastHyp (dead Φs) (dead Φt) d W₀ δTD (extᵐ ν) ν′
  hypDead = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR hP
    ; sR = sR hP
    ; eR = eR hP
    ; es = entries δSD
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR hP
    ; okR = okR hP
    ; igR = igR hP
    ; rvN = λ { (inj₁ (rv-dead y)) → rvN hP (inj₁ y)
              ; (inj₂ (rv-dead y)) → rvN hP (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR hP) (CastHyp.νCR hP)) where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eP

      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = cT (ρS e‴) (ρS eP) kR
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = aT (ρS e‴) (ρS eP) (sR h) kR

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δTD ⟪ entries δSD ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δTD ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) δ Z

      var₂ = VarI-extD d w‴ lvs lvt aL aR (var h E kL₁ kR₁)

      varF₂ = VarI-extD d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)

-- a right value injected at `∀★` holds a value of type `∀★`
typed∀ : ∀ {w : World} {Wr : Term (storeR w)} {μ} {A B}
    {cr : μ ⊢ A ⇝ B} → Inert cr → IsInj∀ cr
  → Typedᴿ w ★ (Wr ⟨ cr ⟩) → Typedᴿ w (`∀ ★) Wr
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ ★ refl (⊢⟨⟩ tw _ _)) =
  typedᴿ (`∀ ★) refl tw
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (＇ X) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (‵ ι) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (A ⇒ B) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (`∀ A) () tr)
typed∀ (inj ⦃ Gᵍ = ＇ X ⦄) () t
typed∀ (inj ⦃ Gᵍ = ‵ ι ⦄) () t
typed∀ (inj ⦃ Gᵍ = ★⇒★ ⦄) () t

-- its instantiation at a new pair of names has type `★`
typed•★ : ∀ {w : World} {W : Term (storeR w)} → Typedᴿ w (`∀ ★) W
  → Value W → ∀ (np : NewPair w) t → Typedᴿ (pairW w np t) ★ (W •)
typed•★ (typedᴿ (`∀ ★) refl tw) v np t = typedᴿ ★ refl (⊢• tw v)
typed•★ (typedᴿ (`∀ (＇ X)) () tw) v np t
typed•★ (typedᴿ (`∀ (‵ ι)) () tw) v np t
typed•★ (typedᴿ (`∀ (A ⇒ B)) () tw) v np t
typed•★ (typedᴿ (`∀ (`∀ A)) () tw) v np t
typed•★ (typedᴿ (＇ X) () tw) v np t
typed•★ (typedᴿ (‵ ι) () tw) v np t
typed•★ (typedᴿ ★ () tw) v np t
typed•★ (typedᴿ (A ⇒ B) () tw) v np t

------------------------------------------------------------------------
-- Into `★` over a dead variable (`∀⊑★`)
------------------------------------------------------------------------

module MainDL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) (ih : CastCaseL c) (d : Dir)
    {Φs Φt : Corr Δ Δ′} (p₁ : dead Φs ⊢ A ⊑ ★) (r₁ : dead Φt ⊢ B ⊑ ★)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Wr : Term (storeR w)} (vl : Value Vl)
    (wv : Value Wr) (tW : Typedᴿ w (`∀ ★) Wr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  module Clause {w′} (e : w′ ⊒ w) {n n′} (le : n′ ≤ n) (np : NewPair w′)
      (t : Entry (suc (ΔL w′)) (ΔRᴺ np))
      (src : ℰᵍ d n′ (pairW w′ np t)
        (λ {m} le′ w″ e′ → 𝒱 d m p₁ w″
          (extOnlyI (entryᴺ np) ((srcI h ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •))
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Wr′ = renameᵗᵐ (ρS e) Wr
    W₀ = pairW w′ np t
    h₂ = hypDead h′ np t

    typedH : Typedᴿ W₀ ★ (Wr′ •)
    typedH = typed•★ (Typedᴿ-mono e tW)
      (renameᵗᵐ-preserves-Value (ρS e) wv) np t

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) (Wr′ •)
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ src)

    K : ∀ {w″} (e″ : w″ ⊒ W₀) {k} → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ ★ Qr
      → ℰ d k r₁ w″ (δTD h′ np t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩) Qr
    K {w″} e″ {k} {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql)) refl
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″) (preB refl) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δTD h′ np t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩) (Wr′ •)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δTD h′ np t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)))) nothing
        typedH (clauseH s≤) (λ e″ k≤ → K e″)

    body : ℰ d n′ r₁ W₀ (δTD h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •) (Wr′ •)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : ℰᵍ d n′ (pairW w′ np t)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (Wr′ •)
    out = ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′))) refl
      body

  goal : ∀ {n} → Dead d n p₁ w (srcI h) Vl Wr
    → Dead d n r₁ w δ Ll Wr
  goal a e le np =
    proj₁ (a e le np) ,
    Clause.out e le np (proj₁ (a e le np)) (proj₂ (a e le np))

-- the injection's clause, from the hypothesis's
deadStep : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ d k {Φs Φt : Corr Δ Δ′} (p₁ : dead Φs ⊢ A ⊑ ★)
      (r₁ : dead Φt ⊢ B ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr → Typedᴿ w ★ Vr
  → allDeadStar d k p₁ w (srcI h) Vl Vr
  → allDeadStar d k r₁ w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl) Vr
deadStep c ih d k p₁ r₁ w h vl (wv 《 i 》) t (ij , a) =
  ij , from (dead⇔ d k r₁ w)
    (MainDL.goal c ih d p₁ r₁ w h vl wv (typed∀ i ij t)
      (to (dead⇔ d k p₁ w) a))
deadStep c ih d k p₁ r₁ w h vl (ƛ N) t ()
deadStep c ih d k p₁ r₁ w h vl (Λ v) t ()
deadStep c ih d k p₁ r₁ w h vl ($ κ) t ()

-- left `∀ᶜ` alone, from `∀` over a dead variable into `★` to the same
caseLAllDead : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} d n {Φs Φt : Corr Δ Δ′}
      (p₁ : dead Φs ⊢ A ⊑ ★) (r₁ : dead Φt ⊢ B ⊑ ★)
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑★ p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑★ r₁) w δ (castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl) Vr
caseLAllDead c ih d n p₁ r₁ w h vl vr (t , a) =
  ℰ-value d n (∀⊑★ r₁) w (vl 《 all 》) vr
    (deadStep c ih d n p₁ r₁ w h vl vr t a)
