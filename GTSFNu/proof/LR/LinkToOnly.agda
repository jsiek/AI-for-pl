module proof.LR.LinkToOnly where

-- File Charter:
--   * The cast lemma's row `linkToOnly` (option Q,
--     notes/step2-q-check.md, "The new rows: a source ∀⊑ᴸ"): left
--     `∀ᶜ c`, right a cast whose cast term is a value (head `↦` or `∀ᶜ`),
--     from a source `∀⊑ᴸ` (the left's bound variable linked to an `rvar`
--     Y) to a target `∀⊑` (left-only), from the induction hypothesis at
--     c against the whole right cast.
--   * Both sides are values, so the goal is the target's left-only
--     clause (`only→𝒱`).  At a clause (a future w′, a new left name α
--     with entry E) the producer reads the source's link clause at the
--     same world, with the link entry `linkE β E` (E sealed by β
--     on the right, β the name Y reads as, `CastHyp.rvN`), and returns
--     its tag (fix A+): both clauses are read at `leftW w′ t`.  The left
--     takes `β-∀•`; the right does not move; the bodies' casts are bound
--     around the source's clause and related by the induction
--     hypothesis, as in `Case7Body.MainO`.  Example (F2's P1), with D the
--     closure of `ι⊑★`: target entry `sealᴸ α ℕ D`, link entry
--     `sealᴸ α ℕ (sealᴿ D β₁ ★)`.
--   * `hypLink`: the hypotheses under the binder, the source's new
--     variable linked to Y at the link entry, the target's left-only at
--     E (`VarI-extLink`).  The new variable's one row that is not empty
--     is `genTo` (`genToLink`): the right's cast at Y is the unseal
--     `β ♭ ★` (`tagAt`), which removes the link entry's outer seal; its
--     flip `genFrom` (`genFromLink`) seals.  Example: `V ⟨ α ♯ ⟩` against
--     `W ⟨ β ♯ ★ ⟩` at the link entry; after `id α` and `β ♭ ★`,
--     `V ⟨ α ♯ ⟩` against `W` at E.

open import Data.Fin using (suc; zero)
open import Data.Nat using (_≤_; suc; zero; ℕ)
open import Data.Maybe using (just)
open import Data.Product using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
  sym; trans)
open import Types
open import Consistency
import Coercion as C
open import Coercion using (SealEnv; Sealed; _‼ˢ_; flipˢ; keepˢ; projVar;
  renameᵐ⇝; tagVar; ⌈_⌉ˢ)
open import CastTerms using (Term; Value; _•; _⟨_⟩; _《_》; all; fun; renameᵗᵐ)
open import Reduction using (β-∀•)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.CastLemma using (EnvAt; atE; castˢ; envAt; evC; evE;
  fromW; keepC; keepE; ren≡★; sealE; toW; castRel; CastCase; CastHyp;
  CastHyp-↑; CastRel; CastRel-map; RvAt; _⟪_⟫; agree-id; eL; eR; es; igR; okR;
  only→𝒱; rvN; rvN-id; sL; sR; srcI; starFree; starFreeR; var; varF; σL; σR)
open import proof.LR.Case7Body using (extAgree; extEnvAt; wkAt; PreB-only;
  Typedᴿ-only; δT)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.InterpProps using (Typedᴿ-≡; entry-≡; ℰᵍ-≡; 𝒱-XY; 𝒱-X★)
open import proof.LR.Expression using (Typedᴿ-mono; ℰ-bind₂ᵀ; ℰ-down; ℰ-value)
open import proof.LR.IdentityCast using (ℰ-stepL≤)
open import proof.LR.ConvLemma using (PreB; PreB-↑)
open import proof.LR.Iff using (to; from)
open import proof.LR.CastSubst using (Agree; agree-flip; agree-ren)
open import proof.LR.CastCases2 using (castRen)
open import proof.LR.Case6Var using (linkE; sealRel; unsealRel)
open import proof.LR.VarILink using (projAt; tagAt; VarI-extLink;
  VarI-extLinkF)
open import proof.LR.CastRows using (CaseAt)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Clauses

------------------------------------------------------------------------
-- The row
------------------------------------------------------------------------

-- the right's cast term is a value at every reading
ValueCast : ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ T′ : Ty Δ′} → ν′ ⊢ C′ ∼ T′ → Set
ValueCast {Δ′} {ν′} c′ =
  ∀ {Θ} {νR νC : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
    (e : SealEnv νR νC) {V : Term Θ}
  → Value V → Value (castˢ e (subst∼ s c′) V)

------------------------------------------------------------------------
-- The link entry
------------------------------------------------------------------------

-- the new variable's two rows, at a left-only entry and its link entry
genToLink : ∀ d k w {Δ Δ′} {Ψs Ψt : Corr Δ Δ′} {Z Y₀} (x₀ : Ψs ∋ Z ↔ Y₀)
    (o : Ψt ∋ Z only) {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘL ΘR}
    (σL : suc ΘL ↪ᵗ ΔL w) (σR : ΘR ↪ᵗ ΔR w) (β : TyVar ΘR)
    (E : Entry (suc ΘL) ΘR)
  → leaf δs Z ≡ renE σL σR (linkE β E)
  → leaf δt Z ≡ renE σL σR E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ toRenameᵗ σR β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′}
  → CastRel d k (X⊑Y x₀) (X⊑★ o) w δs δt
      (λ V → V ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (λ V → V ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
genToLink d k w x₀ o {δs} {δt} σL σR β E@(sealᴸ _ _ _) es lt αeq s x eq νY
    vX = castRel λ vl vr a →
  unsealRel d k w o {δt} (renE σL σR E) lt αeq s x eq νY vX vl vr
    (entry-≡ d k w es (from (𝒱-XY d k x₀ w {δs}) a))

genFromLink : ∀ d k w {Δ Δ′} {Ψs Ψt : Corr Δ Δ′} {Z Y₀}
    (o : Ψs ∋ Z only) (x₀ : Ψt ∋ Z ↔ Y₀)
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘL ΘR}
    (σL : suc ΘL ↪ᵗ ΔL w) (σR : ΘR ↪ᵗ ΔR w) (β : TyVar ΘR)
    (E : Entry (suc ΘL) ΘR)
  → leaf δs Z ≡ renE σL σR E
  → leaf δt Z ≡ renE σL σR (linkE β E)
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ toRenameᵗ σR β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Bns} {μL : Env∼ (ΔL w)} {Z′}
  → CastRel d k (X⊑★ o) (X⊑Y x₀) w δs δt
      (λ V → V ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (λ V → V ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
genFromLink d k w o x₀ {δs} {δt} σL σR β E@(sealᴸ _ _ _) es lt αeq s x eq νY
    vX = castRel λ vl vr a →
  sealRel d k w x₀ {δt} (renE σL σR E) lt αeq s x eq νY vX vl vr
    (entry-≡ d k w es (from (𝒱-X★ d k o w {δs}) a))

------------------------------------------------------------------------
-- The hypotheses under a binder linked in the source
------------------------------------------------------------------------

-- the right name an `rvar` of the source reads as
linkName : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν ν′}
  → CastHyp Φs Φt d w δ ν ν′ → ∀ {Y} → Φs ∋ Y rv → TyVar (ΔR w)
linkName {w = w} h y = toRenameᵗ (ιʷ w) (proj₁ (rvN h (inj₁ y)))

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y} (y : Φs ∋ Y rv) (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) where

  private
    W₀ : World
    W₀ = leftW w t

    eO : W₀ ⊒ w
    eO = leftW⊒ w t

    rv = rvN h (inj₁ y)

    β₀ : TyVar (storeR w)
    β₀ = proj₁ rv

  -- the source's interpretation of the body: the link clause's
  δL : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δL = extOnlyI (linkE (linkName h y) (entryᴼ no))
    (srcI h ↑ᴼ no)

  private
    -- the `rvar`s under the binder
    rvL : ∀ {Y′} → link Y Φs ∋ Y′ rv ⊎ only Φt ∋ Y′ rv
      → RvAt W₀ (σR h Y′) (δr (δT h no t) Y′) (CastHyp.νCR h)
    rvL (inj₁ (rv-link y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₁ y′))
    rvL (inj₂ (rv-only y′)) =
      rvN-id {w = w} {νC = CastHyp.νCR h} (rights δ)
        (rvN h (inj₂ y′))

  -- the hypotheses under the binder, at `leftW w t`
  hypLink : CastHyp (link Y Φs) (only Φt) d W₀ (δT h no t) (extᵐ ν) ν′
  hypLink = record
    { σL = extsᵗ (σL h)
    ; sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = σR h
    ; sR = sR h
    ; eR = eR h
    ; es = entries δL
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = starFreeR h
    ; okR = okR h
    ; igR = igR h
    ; rvN = rvL
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (CastHyp.νR h) (CastHyp.νCR h)) where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eO

      hR : ∀ Y′ → toRenameᵗ (ρS e‴) (toRenameᵗ id↪ᵗ Y′)
        ≡ toRenameᵗ (ρS E) Y′
      hR = toRenameᵗ-∘′ (ρS e‴) id↪ᵗ

      kL₁ : EnvAt (ρL E) (CastHyp.νL h) (CastHyp.νCL h)
      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL

      kR₁ : EnvAt (ρS E) (CastHyp.νR h) (CastHyp.νCR h)
      kR₁ = envAt
        (λ Y′ → trans (cong (evE kR ‼_)
            (trans (sym (hR Y′))
              (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y′))))
          (keepE kR Y′))
        (λ Y′ → trans (cong (evC kR ‼_)
            (trans (sym (hR Y′))
              (cong (toRenameᵗ (ρS e‴)) (toRename-id-eq Y′))))
          (keepC kR Y′))
        (sealE kR)

      aL : Agree suc (atE kL₁ (sL h)) (atE kL (ext-SubstEnv∼ (sL h)))
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)

      kid : ∀ Y′ → CastHyp.νR h ‼ toRenameᵗ id↪ᵗ Y′ ≡ CastHyp.νR h ‼ Y′
      kid Y′ = cong (CastHyp.νR h ‼_) (toRename-id-eq Y′)

      aR : Agree (λ Y′ → Y′) (atE kR₁ (sR h)) (atE kR (sR h))
      aR = agree-ren {ν₂ = evE kR} {evE kR} (toRenameᵗ id↪ᵗ)
        (toRenameᵗ (ρS e‴)) (toRenameᵗ (ρS E)) kid (keepE kR) (keepE kR₁)
        refl hR (agree-id (sR h) kid)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δT h no t ⟪ entries δL ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ (srcI h) Z

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δT h no t ↑ᴵ e‴) (suc Z)
      lvt Z = leaf-∘ (ρL e‴) wk↪ᵗ (ρR e‴) id↪ᵗ δ Z

      -- the linked name in the store of w‴, sealed there
      β′ : TyVar (storeR w‴)
      β′ = toRenameᵗ (ρS e‴) β₀

      Tσ : renameᵗ (toRenameᵗ (ρS e‴)) (σR h Y) ≡ ＇ β′
      Tσ = cong (renameᵗ (toRenameᵗ (ρS e‴))) (proj₁ (proj₂ rv))

      mX : evC kR ‼ β′ ≡ X♯
      mX = trans (keepC kR β₀) (proj₂ (proj₂ (proj₂ rv)))

      mXF : flipᵐ (evC kR) ‼ β′ ≡ X♯
      mXF = trans (flipᵐ-‼ (evC kR) β′) (cong flipVar∼ mX)

      αeq : toRenameᵗ (ιʷ w‴) β′ ≡ toRenameᵗ (ρR e‴) (linkName h y)
      αeq = sym (coh e‴ β₀)

      -- the new variable: `id α` against the unseal `β ♭ ★`
      nT : ∀ k {v′} (eq′ : ν′ ‼ Y ≡ v′) (t′ : VarTo★ v′)
        → CastRel d k (X⊑Y (↔-link-here {Φ = Φs} {Y = Y}))
            (X⊑★ (only-here {Φ = Φt})) w‴
            ((δT h no t ⟪ entries δL ⟫) ↑ᴵ e‴) (δT h no t ↑ᴵ e‴)
            (castˢ (sealE kL)
              (SubstEnv∼.self (atE kL (ext-SubstEnv∼ (sL h))) zero))
            (castˢ (sealE kR) (toW (atE kR (sR h)) Y eq′ t′))
      nT k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ ta) V))
          (genToLink d k w‴ ↔-link-here only-here (ρL e‴) (ρR e‴)
            (linkName h y) (entryᴼ no) refl refl αeq (sealE kR)
            (sealE kR ‼ˢ β′) (proj₁ ta) refl mX)
        where
        ta = tagAt (sealE kR) (toW (atE kR (sR h)) Y eq′ t′) Tσ mX

      -- its flip: `id α` against the seal `β ♯ ★`
      nF : ∀ k {v′} (eq′ : flipᵐ ν′ ‼ Y ≡ v′) (t′ : ★ToVar v′)
        → CastRel d k (X⊑★ (only-here {Φ = Φt}))
            (X⊑Y (↔-link-here {Φ = Φs} {Y = Y})) w‴
            (δT h no t ↑ᴵ e‴) ((δT h no t ⟪ entries δL ⟫) ↑ᴵ e‴)
            (castˢ (flipˢ (sealE kL))
              (SubstEnv∼.self
                (flip-SubstEnv∼ (atE kL (ext-SubstEnv∼ (sL h)))) zero))
            (castˢ (flipˢ (sealE kR))
              (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′))
      nF k eq′ t′ =
        CastRel-map d k w‴ (λ V V′ a → a) (λ w₄ e₄ a → a) (λ V → refl)
          (λ V → sym (proj₂ (proj₂ pa) V))
          (genFromLink d k w‴ only-here ↔-link-here (ρL e‴) (ρR e‴)
            (linkName h y) (entryᴼ no) refl refl αeq (flipˢ (sealE kR))
            (flipˢ (sealE kR) ‼ˢ β′) (proj₁ pa) refl mXF)
        where
        pa = projAt (flipˢ (sealE kR))
          (fromW (flip-SubstEnv∼ (atE kR (sR h))) Y eq′ t′) Tσ mXF

      var₂ = VarI-extLink Y d w‴ lvs lvt aL aR (var h E kL₁ kR₁) nT

      varF₂ = VarI-extLinkF Y d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁) nF

module LinkO {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
    (T≢★ : T′ ≢ ★) (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv)
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′)
    (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′)
    (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (rights δ) (σR h) C′) (preA : PreB w (rights δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ᴸ y Anv z p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) c′) Vr

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n) (no : NewOnly w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr

    -- the link entry: the target's entry, sealed by the linked name
    nl : NewLink w′ (δr (srcI h ↑ᴵ e) Y)
    nl = newLink (linkName h′ y) (proj₁ (proj₂ (proj₂ (rvN h′ (inj₁ y)))))
      no

    -- the source's link clause there
    tr = to (link⇔ d n Anv z p₁ w) (proj₂ hyp) e le nl

    t : Entry (suc (ΔL w′)) (ΔR w′)
    t = proj₁ tr

    W₀ = leftW w′ t
    h₂ = hypLink h′ y no t

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) C′) Vr′
    typedH = Typedᴿ-only h′ no t {B = C′}
      (Typedᴿ-≡ (ren-rights (ρR e) (rights δ) C′)
        (Typedᴿ-mono e (proj₁ hyp)))

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ W₀ (srcI h₂) (Vl′ •) Vr′
    clauseH s≤ =
      (ℰ-down d s≤ p₁ W₀ (proj₂ tr))

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δT h′ no t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k p₁ r₁ w″ (CastHyp-↑ h₂ e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preC e)) e″)
          (PreB-↑ (PreB-only h′ no t (PreB-↑ preA e)) e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δT h′ no t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δT h′ no t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no))
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) c′) Vr′)
    body =
      ℰ-stepL≤ d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (λ s≤ → (core s≤))

    out : Σ[ t′ ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t′)
        (λ {m} le′ w″ e′ → 𝒱 d m r₁ w″
          (extOnlyI (entryᴼ no) ((δ ↑ᴵ e) ↑ᴼ no) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (castRen (ρS e) (sR h) (eR h) c′ Vr′))
      body

  -- both sides are values: the target's left-only clause
  goal : Value Rr → ℰ d n (∀⊑ Bnv zB r₁) w δ Ll Rr
  goal vR =
    ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vR
      (only→𝒱 d n Bnv zB r₁ T≢★ w (λ e le no → Clause.out e le no))

-- the row, for a right cast whose cast term is a value
linkToOnly : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (c′ : ν′ ⊢ C′ ∼ T′)
  → T′ ≢ ★ → ValueCast c′ → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (Anv : NonVar A)
    (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C′) (Bnv : NonVar B)
    (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′)
  → CaseAt (∀ᶜ c) c′ (∀⊑ᴸ y Anv z p₁) (∀⊑ Bnv zB r₁)
linkToOnly c c′ T≢★ vc ih y Anv z p₁ Bnv zB r₁ d n w h preC preA vl vr
    hyp =
  LinkO.goal c c′ T≢★ ih d n y Anv z p₁ Bnv zB r₁ w h preC preA vl vr hyp
    (vc (sR h) (eR h) vr)

-- right `↦`
linkToOnly↦ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C₁′ C₂′ T₁′ T₂′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B)
    (c₁′ : flipᵐ ν′ ⊢ T₁′ ∼ C₁′) (c₂′ : ν′ ⊢ C₂′ ∼ T₂′)
  → CastCase c (c₁′ ↦ c₂′)
  → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (Anv : NonVar A)
    (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ C₁′ ⇒ C₂′) (Bnv : NonVar B)
    (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T₁′ ⇒ T₂′)
  → CaseAt (∀ᶜ c) (c₁′ ↦ c₂′) (∀⊑ᴸ y Anv z p₁) (∀⊑ Bnv zB r₁)
linkToOnly↦ c c₁′ c₂′ =
  linkToOnly c (c₁′ ↦ c₂′) (λ ()) (λ s e v → v 《 fun 》)

-- right `∀ᶜ`
linkToOnly∀ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C₁′ T₁′ : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    (c₁′ : extᵐ ν′ ⊢ C₁′ ∼ T₁′)
  → CastCase c (∀ᶜ c₁′)
  → ∀ {Φs Φt : Corr Δ Δ′} {Y} (y : Φs ∋ Y rv) (Anv : NonVar A)
    (z : zero ∈ᵗ A) (p₁ : link Y Φs ⊢ A ⊑ `∀ C₁′) (Bnv : NonVar B)
    (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ `∀ T₁′)
  → CaseAt (∀ᶜ c) (∀ᶜ c₁′) (∀⊑ᴸ y Anv z p₁) (∀⊑ Bnv zB r₁)
linkToOnly∀ c c₁′ =
  linkToOnly c (∀ᶜ c₁′) (λ ()) (λ s e v → v 《 all 》)
