module proof.LR.Monotone where

-- File Charter:
--   * Kripke monotonicity and downward closure of the value relation
--     (notes/logrel-dgg.md, Section 6.9, lemma 2; Section 7).
--   * Monotonicity: values related in a world stay related, renamed, in
--     every future world under the transported interpretation.  The
--     function and `∀` clauses are monotone by their own quantification
--     over futures (composing the extensions, `⊒-trans`); `★`, entries
--     and runtime derivations by induction, following the definitions.
--   * Downward closure: values related at a stage are related at every
--     lower stage.
--   * The absurd clauses spell out the catch-all clauses of the
--     definitions, one per term or cast constructor.

open import Data.Fin using (zero)
open import Data.Nat using (_≤_; zero; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤-trans; ≤⇒≤′)
open import Data.Product using (_,_; map₂)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong;
  subst; trans)
open import Types
open import Consistency using (renameGround; toRenameᵗ; wk↪ᵗ; id↪ᵗ; Env∼; _‼_;
  _↪ᵗ_)
open import Coercion using (id; _↦_; ∀ᶜ_; _!; ？_; ν̅ᶜ_; νᶜ_; bot-elim;
  bot-intro; _♯_; _♭_; _⊢_⇝_; rename⇝)
open import CastTerms using (renameᵗᵐ; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•; $;
  _⊕[_]_; _⟨_⟩; blame; Term)
open import proof.TermRename using (renameᵗᵐ-∘)
open import Data.List using ([])
open import Data.Unit using (tt)
import Data.Vec as Vec
open import proof.LR.Precision
open import proof.LR.Iff using (to; from)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps
open import proof.LR.Clauses

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Shapes under renaming
------------------------------------------------------------------------

IsSeal-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (σ : Δ ⇒ʳ Δ′) (eqμ : ∀ X → μ′ ‼ (σ X) ≡ μ ‼ X) {X R R′}
    (s : μ ⊢ A ⇝ B)
  → R′ ≡ renameᵗ σ R → IsSeal X R s
  → IsSeal (σ X) R′ (rename⇝ {μ′ = μ′} σ eqμ s)
IsSeal-rename σ eqμ (_♯_ X′ R₀) eq (refl , refl) = refl , sym eq
IsSeal-rename σ eqμ (id a₀) eq ()
IsSeal-rename σ eqμ (c₀ ↦ d₀) eq ()
IsSeal-rename σ eqμ (∀ᶜ c₀) eq ()
IsSeal-rename σ eqμ (c₀ !) eq ()
IsSeal-rename σ eqμ (？ c₀) eq ()
IsSeal-rename σ eqμ (ν̅ᶜ_ c₀ h₀) eq ()
IsSeal-rename σ eqμ (νᶜ_ c₀ h₀) eq ()
IsSeal-rename σ eqμ bot-elim eq ()
IsSeal-rename σ eqμ bot-intro eq ()
IsSeal-rename σ eqμ (_♭_ X₀ R₀) eq ()

-- a store embedding and a scope embedding commute with two others (the
-- shape of `Coh`, for arbitrary store embeddings)
CohE : ∀ {Θ Θ′} → Θ ↪ᵗ Δ → Θ′ ↪ᵗ Δ′ → Θ ↪ᵗ Θ′ → Δ ↪ᵗ Δ′ → Set
CohE ι ι′ σS σR =
  ∀ X → toRenameᵗ σR (toRenameᵗ ι X) ≡ toRenameᵗ ι′ (toRenameᵗ σS X)

CohE-ty : ∀ {Θ Θ′} {ι : Θ ↪ᵗ Δ} {ι′ : Θ′ ↪ᵗ Δ′} {σS σR}
  → CohE ι ι′ σS σR → ∀ (T : Ty Θ)
  → renameᵗ (toRenameᵗ σR) (renameᵗ (toRenameᵗ ι) T)
    ≡ renameᵗ (toRenameᵗ ι′) (renameᵗ (toRenameᵗ σS) T)
CohE-ty {ι = ι} {ι′} {σS} {σR} h T =
  trans (renameᵗ-comp (toRenameᵗ ι) (toRenameᵗ σR) T)
    (trans (renameᵗ-cong T h)
      (sym (renameᵗ-comp (toRenameᵗ σS) (toRenameᵗ ι′) T)))

IsSealᴿ-rename : ∀ {Θ Θ′} {ι : Θ ↪ᵗ Δ} {ι′ : Θ′ ↪ᵗ Δ′} {σS σR}
    {A B : Ty Θ} → CohE ι ι′ σS σR → ∀ {Y : TyVar Δ} {R R′}
    {μ : Env∼ Θ} {μ′ : Env∼ Θ′}
    (eqμ : ∀ X → μ′ ‼ (toRenameᵗ σS X) ≡ μ ‼ X) (s : μ ⊢ A ⇝ B)
  → R′ ≡ renameᵗ (toRenameᵗ σR) R → IsSealᴿ ι Y R s
  → IsSealᴿ ι′ (toRenameᵗ σR Y) R′
      (rename⇝ {μ′ = μ′} (toRenameᵗ σS) eqμ s)
IsSealᴿ-rename {σR = σR} h eqμ (_♯_ Y′ R₀) eq (refl , refl) =
  sym (h Y′) , trans (sym (CohE-ty h R₀)) (sym eq)
IsSealᴿ-rename h eqμ (id a₀) eq ()
IsSealᴿ-rename h eqμ (c₀ ↦ d₀) eq ()
IsSealᴿ-rename h eqμ (∀ᶜ c₀) eq ()
IsSealᴿ-rename h eqμ (c₀ !) eq ()
IsSealᴿ-rename h eqμ (？ c₀) eq ()
IsSealᴿ-rename h eqμ (ν̅ᶜ_ c₀ h₀) eq ()
IsSealᴿ-rename h eqμ (νᶜ_ c₀ h₀) eq ()
IsSealᴿ-rename h eqμ bot-elim eq ()
IsSealᴿ-rename h eqμ bot-intro eq ()
IsSealᴿ-rename h eqμ (_♭_ X₀ R₀) eq ()

IsInjVarᴿ-rename : ∀ {Θ Θ′} {ι : Θ ↪ᵗ Δ} {ι′ : Θ′ ↪ᵗ Δ′} {σS σR}
    → CohE ι ι′ σS σR
    → ∀ {μ : Env∼ Θ} {μ′ : Env∼ Θ′} {A B : Ty Θ}
    (eq : ∀ X → μ′ ‼ (toRenameᵗ σS X) ≡ μ ‼ X) {Y} (c : μ ⊢ A ⇝ B)
  → IsInjVarᴿ ι Y c
  → IsInjVarᴿ ι′ (toRenameᵗ σR Y)
      (rename⇝ {μ′ = μ′} (toRenameᵗ σS) eq c)
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ＇ Y′ ⦄ c) refl = sym (h Y′)
IsInjVarᴿ-rename h eq (id a₀) ()
IsInjVarᴿ-rename h eq (c₀ ↦ d₀) ()
IsInjVarᴿ-rename h eq (∀ᶜ c₀) ()
IsInjVarᴿ-rename h eq (？ c₀) ()
IsInjVarᴿ-rename h eq (ν̅ᶜ_ c₀ h₀) ()
IsInjVarᴿ-rename h eq (νᶜ_ c₀ h₀) ()
IsInjVarᴿ-rename h eq (bot-elim) ()
IsInjVarᴿ-rename h eq (bot-intro) ()
IsInjVarᴿ-rename h eq (_♯_ X₀ R₀) ()
IsInjVarᴿ-rename h eq (_♭_ X₀ R₀) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ‵ ι₀ ⦄ c₀) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c₀) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInjBase-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) {ι} (c : μ ⊢ A ⇝ B)
  → IsInjBase ι c → IsInjBase ι (rename⇝ {μ′ = μ′} ρ eq c)
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) refl = refl
IsInjBase-rename ρ eq (id a₀) ()
IsInjBase-rename ρ eq (c₀ ↦ d₀) ()
IsInjBase-rename ρ eq (∀ᶜ c₀) ()
IsInjBase-rename ρ eq (？ c₀) ()
IsInjBase-rename ρ eq (ν̅ᶜ_ c₀ h₀) ()
IsInjBase-rename ρ eq (νᶜ_ c₀ h₀) ()
IsInjBase-rename ρ eq (bot-elim) ()
IsInjBase-rename ρ eq (bot-intro) ()
IsInjBase-rename ρ eq (_♯_ X₀ R₀) ()
IsInjBase-rename ρ eq (_♭_ X₀ R₀) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ＇ Y₀ ⦄ c₀) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c₀) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInj⇒-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) (c : μ ⊢ A ⇝ B)
  → IsInj⇒ c → IsInj⇒ (rename⇝ {μ′ = μ′} ρ eq c)
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c) tt = tt
IsInj⇒-rename ρ eq (id a₀) ()
IsInj⇒-rename ρ eq (c₀ ↦ d₀) ()
IsInj⇒-rename ρ eq (∀ᶜ c₀) ()
IsInj⇒-rename ρ eq (？ c₀) ()
IsInj⇒-rename ρ eq (ν̅ᶜ_ c₀ h₀) ()
IsInj⇒-rename ρ eq (νᶜ_ c₀ h₀) ()
IsInj⇒-rename ρ eq (bot-elim) ()
IsInj⇒-rename ρ eq (bot-intro) ()
IsInj⇒-rename ρ eq (_♯_ X₀ R₀) ()
IsInj⇒-rename ρ eq (_♭_ X₀ R₀) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ＇ Y₀ ⦄ c₀) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ‵ ι₀ ⦄ c₀) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInj∀-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) (c : μ ⊢ A ⇝ B)
  → IsInj∀ c → IsInj∀ (rename⇝ {μ′ = μ′} ρ eq c)
IsInj∀-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c) tt = tt
IsInj∀-rename ρ eq (id a₀) ()
IsInj∀-rename ρ eq (c₀ ↦ d₀) ()
IsInj∀-rename ρ eq (∀ᶜ c₀) ()
IsInj∀-rename ρ eq (？ c₀) ()
IsInj∀-rename ρ eq (ν̅ᶜ_ c₀ h₀) ()
IsInj∀-rename ρ eq (νᶜ_ c₀ h₀) ()
IsInj∀-rename ρ eq (bot-elim) ()
IsInj∀-rename ρ eq (bot-intro) ()
IsInj∀-rename ρ eq (_♯_ X₀ R₀) ()
IsInj∀-rename ρ eq (_♭_ X₀ R₀) ()
IsInj∀-rename ρ eq (_! ⦃ Gᵍ = ＇ Y₀ ⦄ c₀) ()
IsInj∀-rename ρ eq (_! ⦃ Gᵍ = ‵ ι₀ ⦄ c₀) ()
IsInj∀-rename ρ eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c₀) ()

-- the ground a left-only `∀`'s body predicts, under renaming
injFun-rename : ∀ (σ : Δ ↪ᵗ Δ′) {V : Term Δ}
  → injFun V → injFun (renameᵗᵐ σ V)
injFun-rename σ {V = W ⟨ c ⟩} i = IsInj⇒-rename _ _ c i
injFun-rename σ {V = ` x₀} ()
injFun-rename σ {V = ƛ M₀} ()
injFun-rename σ {V = L₀ · M₀} ()
injFun-rename σ {V = Λ M₀} ()
injFun-rename σ {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
injFun-rename σ {V = V₀ •} ()
injFun-rename σ {V = $ κ₀} ()
injFun-rename σ {V = L₀ ⊕[ op₀ ] M₀} ()
injFun-rename σ {V = blame} ()

injAll-rename : ∀ (σ : Δ ↪ᵗ Δ′) {V : Term Δ}
  → injAll V → injAll (renameᵗᵐ σ V)
injAll-rename σ {V = W ⟨ c ⟩} i = IsInj∀-rename _ _ c i
injAll-rename σ {V = ` x₀} ()
injAll-rename σ {V = ƛ M₀} ()
injAll-rename σ {V = L₀ · M₀} ()
injAll-rename σ {V = Λ M₀} ()
injAll-rename σ {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
injAll-rename σ {V = V₀ •} ()
injAll-rename σ {V = $ κ₀} ()
injAll-rename σ {V = L₀ ⊕[ op₀ ] M₀} ()
injAll-rename σ {V = blame} ()

injOf-rename : ∀ {Δ₀ Δ₀′} {Φ : Corr Δ₀ Δ₀′} {A B} (p : Φ ⊢ A ⊑ B)
    (σ : Δ ↪ᵗ Δ′) {V : Term Δ}
  → injOf p V → injOf p (renameᵗᵐ σ V)
injOf-rename (⇒⊑★ p q) σ {V} i = injFun-rename σ {V} i
injOf-rename (∀⊑ Anv z p) σ {V} i = injOf-rename p σ {V} i
injOf-rename (∀⊑★ p) σ {V} i = injAll-rename σ {V} i
injOf-rename ★⊑★ σ i = i
injOf-rename ι⊑ι σ i = i
injOf-rename (X⊑Y x) σ i = i
injOf-rename (⇒⊑⇒ p q) σ i = i
injOf-rename (∀⊑∀ p) σ i = i
injOf-rename ι⊑★ σ i = i
injOf-rename (X⊑★ x) σ i = i
injOf-rename (∀⊑ᴸ y Anv z p) σ i = i
injOf-rename bot-elim σ i = i
injOf-rename bot⊑★ σ i = i

baseInj-mono : ∀ {ΘL′ ΘR′} ι (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′) {Vl Vr}
  → baseInj ι Vl Vr
  → baseInj ι (renameᵗᵐ σL Vl) (renameᵗᵐ σR Vr)
baseInj-mono ι σL σR {Vl = $ κ} {Vr = W ⟨ c ⟩} (inj , eq) =
  IsInjBase-rename _ _ c inj , cong (renameᵗᵐ σR) eq
baseInj-mono ι σL σR {Vl = $ κ} {Vr = ` x₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = ƛ M₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = L₀ · M₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = Λ M₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = V₀ •} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = $ κ₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = L₀ ⊕[ op₀ ] M₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = blame} ()
baseInj-mono ι σL σR {Vl = ` x₀} ()
baseInj-mono ι σL σR {Vl = ƛ M₀} ()
baseInj-mono ι σL σR {Vl = L₀ · M₀} ()
baseInj-mono ι σL σR {Vl = Λ M₀} ()
baseInj-mono ι σL σR {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
baseInj-mono ι σL σR {Vl = V₀ •} ()
baseInj-mono ι σL σR {Vl = L₀ ⊕[ op₀ ] M₀} ()
baseInj-mono ι σL σR {Vl = W₀ ⟨ c₀ ⟩} ()
baseInj-mono ι σL σR {Vl = blame} ()

-- a chosen relation at every lower stage
atomDown* : ∀ {Θ Θ′} (R : AtomRel Θ Θ′) {k k′} → k′ ≤ k
  → ∀ {ΔL₀ Θ₀ ΔR₀} {ρl : Θ ↪ᵗ ΔL₀} {ρr : Θ′ ↪ᵗ ΔR₀} {ι : Θ₀ ↪ᵗ ΔR₀} {V V′}
  → atomRel R ρl ρr ι k V V′ → atomRel R ρl ρr ι k′ V V′
atomDown* R le = go R (≤⇒≤′ le)
  where
  go : ∀ {Θ Θ′} (R : AtomRel Θ Θ′) {k k′} → k′ ≤′ k
    → ∀ {ΔL₀ Θ₀ ΔR₀} {ρl : Θ ↪ᵗ ΔL₀} {ρr : Θ′ ↪ᵗ ΔR₀} {ι : Θ₀ ↪ᵗ ΔR₀}
        {V V′}
    → atomRel R ρl ρr ι k V V′
      → atomRel R ρl ρr ι k′ V V′
  go R ≤′-refl r = r
  go R (≤′-step le) r = go R le (atomDown R r)

------------------------------------------------------------------------
-- Monotonicity: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) {w w′} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr
  → funRel d n p q w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
funRel-mono d n {A′ = A′} p q e {δ} {Vl} {Vr} f =
  from (fun⇔ d n p q _) λ e′ lt Wl Wr vl vr a t →
    ℰᵍ-≡ (cong (_· Wl) (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
      (cong (_· Wr) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
      (ℰ-resp d _ q _ (sym (↑ᴵ-trans δ e′ e))
        (to (fun⇔ d n p q _) f (⊒-trans e′ e) lt Wl Wr vl vr
          (𝒱-resp d _ p _ (↑ᴵ-trans δ e′ e) a)
          (Typedᴿ-resp A′ (↑ᴵ-trans δ e′ e) t)))

allPair-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} → (p : pair Φ ⊢ A ⊑ B) →
    ∀ {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr
  → allPair d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allPair-mono d n p e {δ} {Vl} {Vr} f =
  from (pair⇔ d n p _) λ e′ lt new →
    map₂ (λ r → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
        (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
        (ℰ-resp d _ p _ (cong (λ η → extPairI (entryᴺ new) (＇ βᴺ new)
            (renI wk↪ᵗ (ρᴺ new) η))
          (sym (↑ᴵ-trans δ e′ e))) r))
      (to (pair⇔ d n p _) f (⊒-trans e′ e) lt new)

allDead-mono : ∀ d n {Φ : Corr Δ Δ′} {A} → (p : dead Φ ⊢ A ⊑ ★) →
    ∀ {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr
  → allDead d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDead-mono d n p e {δ} {Vl} {Vr} f =
  from (dead⇔ d n p _) λ e′ lt new →
    map₂ (λ r → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
        (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
        (ℰ-resp d _ p _ (cong (λ η → extOnlyI (entryᴺ new)
            (renI wk↪ᵗ (ρᴺ new) η))
          (sym (↑ᴵ-trans δ e′ e))) r))
      (to (dead⇔ d n p _) f (⊒-trans e′ e) lt new)

allOnly-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} → NonVar A → zero ∈ᵗ A
  → (p : only Φ ⊢ A ⊑ B) →
    ∀ {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr
  → allOnly d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnly-mono d n a z p e {δ} {Vl} {Vr} f =
  from (only⇔ d n a z p _) λ e′ lt new →
    map₂ (λ r → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
        ((sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
        (ℰ-resp d _ p _ (cong (λ η → extOnlyI (entryᴼ new)
            (renI wk↪ᵗ id↪ᵗ η))
          (sym (↑ᴵ-trans δ e′ e))) r))
      (to (only⇔ d n a z p _) f (⊒-trans e′ e) lt new)

allLink-mono : ∀ d n {Φ : Corr Δ Δ′} {A B Y} → NonVar A → zero ∈ᵗ A
  → (p : link Y Φ ⊢ A ⊑ B) →
    ∀ {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr
  → allLink d n Y p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allLink-mono d n {Y = Y} a z p e {δ} {Vl} {Vr} f =
  from (link⇔ d n a z p _) λ e′ lt new →
    map₂ (λ r → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
        ((sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
        (ℰ-resp d _ p _ (cong (λ η → extOnlyI (entryᴸ new)
            (renI wk↪ᵗ id↪ᵗ η))
          (sym (↑ᴵ-trans δ e′ e))) r))
      (to (link⇔ d n a z p _) f (⊒-trans e′ e) lt
        (NewLink-≡ (cong (λ η → δr η Y) (↑ᴵ-trans δ e′ e)) new))

funStar-mono : ∀ d n {Φ : Corr Δ Δ′} {A B}
    (p : Φ ⊢ A ⊑ ★) (q : Φ ⊢ B ⊑ ★) {w w′} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funStar d n p q w δ Vl Vr
  → funStar d n p q w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
funStar-mono d n p q e {Vr = Wr ⟨ c ⟩} (inj , f) =
  IsInj⇒-rename _ _ c inj , funRel-mono d n p q e f
funStar-mono d n p q e {Vr = ` x₀} ()
funStar-mono d n p q e {Vr = ƛ M₀} ()
funStar-mono d n p q e {Vr = L₀ · M₀} ()
funStar-mono d n p q e {Vr = Λ M₀} ()
funStar-mono d n p q e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
funStar-mono d n p q e {Vr = V₀ •} ()
funStar-mono d n p q e {Vr = $ κ₀} ()
funStar-mono d n p q e {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-mono d n p q e {Vr = blame} ()

allDeadStar-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDeadStar d n p w δ Vl Vr
  → allDeadStar d n p w′ (δ ↑ᴵ e)
      (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDeadStar-mono d n p e {Vr = Wr ⟨ c ⟩} (inj , f) =
  IsInj∀-rename _ _ c inj , allDead-mono d n p e f
allDeadStar-mono d n p e {Vr = ` x₀} ()
allDeadStar-mono d n p e {Vr = ƛ M₀} ()
allDeadStar-mono d n p e {Vr = L₀ · M₀} ()
allDeadStar-mono d n p e {Vr = Λ M₀} ()
allDeadStar-mono d n p e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
allDeadStar-mono d n p e {Vr = V₀ •} ()
allDeadStar-mono d n p e {Vr = $ κ₀} ()
allDeadStar-mono d n p e {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-mono d n p e {Vr = blame} ()

𝒮-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒮 d n p w δ Vl Vr
  → 𝒮 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
𝒮-mono d n (⇒⊑⇒ p q) e r = funRel-mono d n p q e r
𝒮-mono d n (⇒⊑★ p q) e r = funStar-mono d n p q e r
𝒮-mono d n (∀⊑∀ p) e r = allPair-mono d n p e r
𝒮-mono d n (∀⊑★ p) e r = allDeadStar-mono d n p e r
𝒮-mono d n (∀⊑ {B = ★} a z p) e (i , r) =
  injOf-rename p (ρS e) i , allOnly-mono d n a z p e r
𝒮-mono d n (∀⊑ {B = ＇ Y} a z p) e r = allOnly-mono d n a z p e r
𝒮-mono d n (∀⊑ {B = ‵ ι} a z p) e r = allOnly-mono d n a z p e r
𝒮-mono d n (∀⊑ {B = B ⇒ C} a z p) e r = allOnly-mono d n a z p e r
𝒮-mono d n (∀⊑ {B = `∀ B} a z p) e r = allOnly-mono d n a z p e r
𝒮-mono d n (∀⊑ᴸ y a z p) e r = allLink-mono d n a z p e r
𝒮-mono d n ι⊑ι e ()
𝒮-mono d n ι⊑★ e ()
𝒮-mono d n (X⊑Y x) e ()
𝒮-mono d n (X⊑★ x) e ()
𝒮-mono d n ★⊑★ e ()
𝒮-mono d n bot-elim e ()
𝒮-mono d n bot⊑★ e ()

------------------------------------------------------------------------
-- Monotonicity: induction on the left term and the interpretation
------------------------------------------------------------------------

mutual
  𝒱-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr
    → 𝒱 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒱-mono d n ★⊑★ e {Vl = Vl} {Vr} r = star-mono d n e {Vl} {Vr} r
  𝒱-mono d n ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  𝒱-mono d n (ι⊑★ {ι = ι}) e (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  𝒱-mono d n (X⊑Y {X = X} x) e {δ} {Vl = Vl} {Vr} r =
    to (𝒱-XY d n x _)
      (leaf-mono d n e δ X {Vl} {Vr}
        (from (𝒱-XY d n x _ {V = Vl} {Vr}) r))
  𝒱-mono d n (X⊑★ {X = X} x) e {δ} {Vl = Vl} {Vr} r =
    to (𝒱-X★ d n x _)
      (leaf-mono d n e δ X {Vl} {Vr}
        (from (𝒱-X★ d n x _ {V = Vl} {Vr}) r))
  𝒱-mono d n p@(⇒⊑⇒ p₁ q) e r = 𝒮-mono d n p e r
  𝒱-mono d n p@(⇒⊑★ p₁ q) e r = 𝒮-mono d n p e r
  𝒱-mono d n p@(∀⊑∀ p₁) e r = 𝒮-mono d n p e r
  𝒱-mono d n p@(∀⊑★ p₁) e r = 𝒮-mono d n p e r
  𝒱-mono d n p@(∀⊑ a z p₁) e r = 𝒮-mono d n p e r
  𝒱-mono d n p@(∀⊑ᴸ y a z p₁) e r = 𝒮-mono d n p e r
  𝒱-mono d n bot-elim e ()
  𝒱-mono d n bot⊑★ e ()

  leaf-mono : ∀ d n {w w′} (e : w′ ⊒ w)
      (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) X {Vl Vr}
    → SealedAt d n w (leaf δ X) Vl Vr
    → SealedAt d n w′ (leaf (δ ↑ᴵ e) X)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  leaf-mono d n {w′ = w′} e δ X {Vl} {Vr} r =
    subst (λ l → SealedAt d n w′ l _ _) (sym (leaf-ren (ρL e) (ρR e) δ X))
      (sealedAt-mono d n e (leaf δ X) {Vl} {Vr} r)

  sealedAt-mono : ∀ d n {w w′} (e : w′ ⊒ w) (en : Entry (ΔL w) (ΔR w)) {Vl Vr}
    → SealedAt d n w en Vl Vr
    → SealedAt d n w′ (renE (ρL e) (ρR e) en)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  sealedAt-mono d n e (sealᴸ α A D) {Vl = V ⟨ s ⟩} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) _ s refl is , 𝒱ᴿ-mono d n e D r
  sealedAt-mono d n e (sealᴸ α A D) {Vl = ` x₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = ƛ M₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = L₀ · M₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = Λ M₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = V₀ •} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = $ κ₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  sealedAt-mono d n e (sealᴸ α A D) {Vl = blame} ()

  𝒱ᴿ-mono : ∀ d n {w w′} (e : w′ ⊒ w) (D : RImp (ΔL w) (ΔR w)) {Vl Vr}
    → 𝒱ᴿ d n w D Vl Vr
    → 𝒱ᴿ d n w′ (renR (ρL e) (ρR e) D)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = V ⟨ s ⟩} (is , r) =
    IsSealᴿ-rename (coh e) _ s refl is , 𝒱ᴿ-mono d n e D r
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = ` x₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = ƛ M₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = L₀ · M₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = Λ M₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = V₀ •} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = $ κ₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒱ᴿ-mono d n e (sealᴿ D β B) {Vr = blame} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = V ⟨ c ⟩} (is , r) =
    IsInjVarᴿ-rename (coh e) _ c is , 𝒱ᴿ-mono d n e D r
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = ` x₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = ƛ M₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = L₀ · M₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = Λ M₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = V₀ •} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = $ κ₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒱ᴿ-mono d n e (tagᴿ D β) {Vr = blame} ()
  𝒱ᴿ-mono d n e (atom A A′ R ρl ρr) (lift r) =
    lift (atomMono R (ρL e) (ρR e) (ρS e) (coh e) r)
  𝒱ᴿ-mono d n e (clo p δ) r = 𝒱-mono d n p e r

  star-mono : ∀ d n {w w′} (e : w′ ⊒ w) {Vl Vr}
    → star d n w Vl Vr
    → star d n w′ (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  star-mono d n e {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-mono d n e g r
  star-mono d n e {Vl = ` x₀} ()
  star-mono d n e {Vl = ƛ M₀} ()
  star-mono d n e {Vl = L₀ · M₀} ()
  star-mono d n e {Vl = Λ M₀} ()
  star-mono d n e {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  star-mono d n e {Vl = V₀ •} ()
  star-mono d n e {Vl = $ κ₀} ()
  star-mono d n e {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-mono d n e {Vl = blame} ()
  star-mono d n e {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ν̅ᶜ_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ νᶜ_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-intro ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ _♯_ X₀ R₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ _♭_ X₀ R₀ ⟩} ()

  starGround-mono : ∀ d n {w w′} (e : w′ ⊒ w) {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr
    → starGround d n w′ (renameGround (toRenameᵗ (ρL e)) g)
        (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
  starGround-mono d n {w} {w′} e (＇ X) {W} {Vr} r =
    to (star-X d n w′ (toRenameᵗ (ρL e) X))
      (entry-≡ d n w′ (sym (tags≡ e X))
        (sealedAt-mono d n e (tag w X) {W} {Vr}
          (from (star-X d n w X {W} {Vr}) r)))
  starGround-mono d n e (‵ ι) (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  starGround-mono d n e ★⇒★ r = funStar-mono d n (★⊑★ {Φ = []}) ★⊑★ e r
  starGround-mono d n e ∀★ r =
    allDeadStar-mono d n (★⊑★ {Φ = dead []}) e r

------------------------------------------------------------------------
-- Downward closure: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr → funRel d n′ p q w δ Vl Vr
funRel-down d le p q w f =
  from (fun⇔ d _ p q w) λ e lt →
    to (fun⇔ d _ p q w) f e (≤-trans lt le)

allPair-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
  → (p : pair Φ ⊢ A ⊑ B) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr → allPair d n′ p w δ Vl Vr
allPair-down d le p w f =
  from (pair⇔ d _ p w) λ e lt →
    to (pair⇔ d _ p w) f e (≤-trans lt le)

allDead-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
  → (p : dead Φ ⊢ A ⊑ ★) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr → allDead d n′ p w δ Vl Vr
allDead-down d le p w f =
  from (dead⇔ d _ p w) λ e lt →
    to (dead⇔ d _ p w) f e (≤-trans lt le)

allOnly-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
  → NonVar A → zero ∈ᵗ A
  → (p : only Φ ⊢ A ⊑ B) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr → allOnly d n′ p w δ Vl Vr
allOnly-down d le a z p w f =
  from (only⇔ d _ a z p w) λ e lt →
    to (only⇔ d _ a z p w) f e (≤-trans lt le)

allLink-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B Y}
  → NonVar A → zero ∈ᵗ A
  → (p : link Y Φ ⊢ A ⊑ B) → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr → allLink d n′ Y p w δ Vl Vr
allLink-down d le a z p w f =
  from (link⇔ d _ a z p w) λ e lt →
    to (link⇔ d _ a z p w) f e (≤-trans lt le)

funStar-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : Φ ⊢ A ⊑ ★) (q : Φ ⊢ B ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funStar d n p q w δ Vl Vr → funStar d n′ p q w δ Vl Vr
funStar-down d le p q w {Vr = Wr ⟨ c ⟩} (inj , f) =
  inj , funRel-down d le p q w f
funStar-down d le p q w {Vr = ` x₀} ()
funStar-down d le p q w {Vr = ƛ M₀} ()
funStar-down d le p q w {Vr = L₀ · M₀} ()
funStar-down d le p q w {Vr = Λ M₀} ()
funStar-down d le p q w {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
funStar-down d le p q w {Vr = V₀ •} ()
funStar-down d le p q w {Vr = $ κ₀} ()
funStar-down d le p q w {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-down d le p q w {Vr = blame} ()

allDeadStar-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDeadStar d n p w δ Vl Vr → allDeadStar d n′ p w δ Vl Vr
allDeadStar-down d le p w {Vr = Wr ⟨ c ⟩} (inj , f) =
  inj , allDead-down d le p w f
allDeadStar-down d le p w {Vr = ` x₀} ()
allDeadStar-down d le p w {Vr = ƛ M₀} ()
allDeadStar-down d le p w {Vr = L₀ · M₀} ()
allDeadStar-down d le p w {Vr = Λ M₀} ()
allDeadStar-down d le p w {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
allDeadStar-down d le p w {Vr = V₀ •} ()
allDeadStar-down d le p w {Vr = $ κ₀} ()
allDeadStar-down d le p w {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-down d le p w {Vr = blame} ()

𝒮-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒮 d n p w δ Vl Vr → 𝒮 d n′ p w δ Vl Vr
𝒮-down d le (⇒⊑⇒ p q) w r = funRel-down d le p q w r
𝒮-down d le (⇒⊑★ p q) w r = funStar-down d le p q w r
𝒮-down d le (∀⊑∀ p) w r = allPair-down d le p w r
𝒮-down d le (∀⊑★ p) w r = allDeadStar-down d le p w r
𝒮-down d le (∀⊑ {B = ★} a z p) w (i , r) = i , allOnly-down d le a z p w r
𝒮-down d le (∀⊑ {B = ＇ Y} a z p) w r = allOnly-down d le a z p w r
𝒮-down d le (∀⊑ {B = ‵ ι} a z p) w r = allOnly-down d le a z p w r
𝒮-down d le (∀⊑ {B = B ⇒ C} a z p) w r = allOnly-down d le a z p w r
𝒮-down d le (∀⊑ {B = `∀ B} a z p) w r = allOnly-down d le a z p w r
𝒮-down d le (∀⊑ᴸ y a z p) w r = allLink-down d le a z p w r
𝒮-down d le ι⊑ι w ()
𝒮-down d le ι⊑★ w ()
𝒮-down d le (X⊑Y x) w ()
𝒮-down d le (X⊑★ x) w ()
𝒮-down d le ★⊑★ w ()
𝒮-down d le bot-elim w ()
𝒮-down d le bot⊑★ w ()

------------------------------------------------------------------------
-- Downward closure: induction on the left term and the interpretation
------------------------------------------------------------------------

mutual
  𝒱-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr → 𝒱 d n′ p w δ Vl Vr
  𝒱-down d le ★⊑★ w {Vl = Vl} {Vr} r = star-down d le w {Vl} {Vr} r
  𝒱-down d le ι⊑ι w r = r
  𝒱-down d le ι⊑★ w r = r
  𝒱-down d le (X⊑Y {X = X} x) w {δ} {Vl = Vl} {Vr} r =
    to (𝒱-XY d _ x w {V = Vl} {Vr})
      (sealedAt-down d le w (leaf δ X) {Vl} {Vr}
        (from (𝒱-XY d _ x w {V = Vl} {Vr}) r))
  𝒱-down d le (X⊑★ {X = X} x) w {δ} {Vl = Vl} {Vr} r =
    to (𝒱-X★ d _ x w {V = Vl} {Vr})
      (sealedAt-down d le w (leaf δ X) {Vl} {Vr}
        (from (𝒱-X★ d _ x w {V = Vl} {Vr}) r))
  𝒱-down d le p@(⇒⊑⇒ p₁ q) w r = 𝒮-down d le p w r
  𝒱-down d le p@(⇒⊑★ p₁ q) w r = 𝒮-down d le p w r
  𝒱-down d le p@(∀⊑∀ p₁) w r = 𝒮-down d le p w r
  𝒱-down d le p@(∀⊑★ p₁) w r = 𝒮-down d le p w r
  𝒱-down d le p@(∀⊑ a z p₁) w r = 𝒮-down d le p w r
  𝒱-down d le p@(∀⊑ᴸ y a z p₁) w r = 𝒮-down d le p w r
  𝒱-down d le bot-elim w ()
  𝒱-down d le bot⊑★ w ()

  sealedAt-down : ∀ d {n n′} (le : n′ ≤ n) w (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → SealedAt d n w en Vl Vr → SealedAt d n′ w en Vl Vr
  sealedAt-down d le w (sealᴸ α A D) {Vl = V ⟨ s ⟩} (is , r) =
    is , 𝒱ᴿ-down d le w D r
  sealedAt-down d le w (sealᴸ α A D) {Vl = ` x₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = ƛ M₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = L₀ · M₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = Λ M₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = V₀ •} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = $ κ₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  sealedAt-down d le w (sealᴸ α A D) {Vl = blame} ()

  𝒱ᴿ-down : ∀ d {n n′} (le : n′ ≤ n) w (D : RImp (ΔL w) (ΔR w)) {Vl Vr}
    → 𝒱ᴿ d n w D Vl Vr → 𝒱ᴿ d n′ w D Vl Vr
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = V ⟨ s ⟩} (is , r) =
    is , 𝒱ᴿ-down d le w D r
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = ` x₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = ƛ M₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = L₀ · M₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = Λ M₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = V₀ •} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = $ κ₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒱ᴿ-down d le w (sealᴿ D β B) {Vr = blame} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = V ⟨ c ⟩} (is , r) =
    is , 𝒱ᴿ-down d le w D r
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = ` x₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = ƛ M₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = L₀ · M₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = Λ M₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = V₀ •} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = $ κ₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  𝒱ᴿ-down d le w (tagᴿ D β) {Vr = blame} ()
  𝒱ᴿ-down d le w (atom A A′ R ρl ρr) (lift r) = lift (atomDown* R le r)
  𝒱ᴿ-down d le w (clo p δ) r = 𝒱-down d le p w r

  star-down : ∀ d {n n′} (le : n′ ≤ n) w {Vl Vr}
    → star d n w Vl Vr → star d n′ w Vl Vr
  star-down d le w {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-down d le w g r
  star-down d le w {Vl = ` x₀} ()
  star-down d le w {Vl = ƛ M₀} ()
  star-down d le w {Vl = L₀ · M₀} ()
  star-down d le w {Vl = Λ M₀} ()
  star-down d le w {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  star-down d le w {Vl = V₀ •} ()
  star-down d le w {Vl = $ κ₀} ()
  star-down d le w {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-down d le w {Vl = blame} ()
  star-down d le w {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ν̅ᶜ_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ νᶜ_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-intro ⟩} ()
  star-down d le w {Vl = W₀ ⟨ _♯_ X₀ R₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ _♭_ X₀ R₀ ⟩} ()

  starGround-down : ∀ d {n n′} (le : n′ ≤ n) w {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr → starGround d n′ w g W Vr
  starGround-down d le w (＇ X) {W} {Vr} r =
    to (star-X d _ w X {W} {Vr})
      (sealedAt-down d le w (tag w X) {W} {Vr}
        (from (star-X d _ w X {W} {Vr}) r))
  starGround-down d le w (‵ ι) r = r
  starGround-down d le w ★⇒★ r = funStar-down d le ★⊑★ ★⊑★ w r
  starGround-down d le w ∀★ r = allDeadStar-down d le ★⊑★ w r
