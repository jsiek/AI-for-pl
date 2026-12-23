module proof.LR.Monotone where

-- File Charter:
--   * Kripke monotonicity and downward closure of the value relation
--     (notes/logrel-dgg.md, Section 6.9, lemma 2; Section 7).
--   * Monotonicity: values related in a world stay related, renamed, in
--     every future world under the transported interpretation.  The
--     function and `∀` clauses are monotone by their own quantification
--     over futures (composing the extensions, `⊒-trans`); `★`, tags,
--     entries and contents by induction on the stage and the left term,
--     following the definitions.
--   * Downward closure: values related at a stage are related at every
--     lower stage.
--   * Every leaf of an interpretation is an entry, so both hold for
--     every interpretation.
--   * The absurd clauses spell out the catch-all clauses of the
--     definitions, one per term or cast constructor.

open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _≤_; z≤n; s≤s; _≤′_; ≤′-refl;
  ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (_,_; map₂)
open import Data.Unit using (tt)
open import Level using (lift)
open import Data.Vec using (Vec; lookup)
import Data.Vec as Vec
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

open import Types
open import Consistency using (Env∼; _‼_; renameGround; _↪ᵗ_;
  toRenameᵗ; wk↪ᵗ; id↪ᵗ)
open import Coercion using (_⊢_⇝_; id; _↦_; ∀ᶜ_; _!; ？_; ν̅ᶜ_; νᶜ_;
  bot-elim; bot-intro; _♯_; _♭_; rename⇝)
open import CastTerms using (Term; renameᵗᵐ; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩;
  _•; $; _⊕[_]_; _⟨_⟩; blame)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.LR.WorldProps
open import proof.LR.InterpProps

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

modeOf-map : ∀ {ΘR ΘR′} d (f : Wrap ΘR → Wrap ΘR′) (Ys : List (Wrap ΘR))
  → modeOf d (map f Ys) ≡ modeOf d Ys
modeOf-map ≺ f Ys = refl
modeOf-map ≻ f [] = refl
modeOf-map ≻ f (W ∷ Ys) = refl

------------------------------------------------------------------------
-- The interpretations of descriptors and of closed derivations
------------------------------------------------------------------------

envI-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    (env : Vec (Entry ΘL ΘR) Δ) (envR : Vec (Ty ΘR) Δ′)
  → transportI σL σR (envI env envR)
    ≈ᴵ envI (renameEntries σL σR env)
         (Vec.map (renameᵗ (toRenameᵗ σR)) envR)
δl≡ (envI-transport σL σR env envR) X =
  sym (trans (cong entryTy (lookup-renameEntries σL σR env X))
             (entryTy-rename σL σR (lookup env X)))
δr≡ (envI-transport σL σR env envR) Y =
  sym (lookup-map Y (renameᵗ (toRenameᵗ σR)) envR)
leaf≡ (envI-transport σL σR env envR) X =
  sym (lookup-renameEntries σL σR env X)

closedI-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
  → transportI σL σR closedI ≈ᴵ closedI
δl≡ (closedI-transport σL σR) ()
δr≡ (closedI-transport σL σR) ()
leaf≡ (closedI-transport σL σR) ()


------------------------------------------------------------------------
-- Stage-bounded helpers depend only on the stage
------------------------------------------------------------------------

------------------------------------------------------------------------
-- Stage-bounded helpers depend only on the stage
------------------------------------------------------------------------

𝒱≤-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) {Φ : Corr Δ Δ′}
    {A A′} (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱≤ d le₁ p w δ V V′ → 𝒱≤ d le₂ p w δ V V′
𝒱≤-cast d (≤′-step le₁) le₂ p w r = 𝒱≤-cast d le₁ le₂ p w r
𝒱≤-cast d ≤′-refl (≤′-step le₂) p w r = 𝒱≤-cast d ≤′-refl le₂ p w r
𝒱≤-cast d ≤′-refl ≤′-refl p w r = r


G≤→G : ∀ {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → G≤ le p w δ V V′ → G m p w δ V V′
G≤→G ≤′-refl p w r = r
G≤→G (≤′-step le) p w r = G≤→G le p w r

G→G≤ : ∀ {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → G m p w δ V V′ → G≤ le p w δ V V′
G→G≤ ≤′-refl p w r = r
G→G≤ (≤′-step le) p w r = G→G≤ le p w r

Gᵇ≤→Gᵇ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ≤ d le p w δ V V′ → Gᵇ d m p w δ V V′
Gᵇ≤→Gᵇ d ≤′-refl p w r = r
Gᵇ≤→Gᵇ d (≤′-step le) p w r = Gᵇ≤→Gᵇ d le p w r

Gᵇ→Gᵇ≤ : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ d m p w δ V V′ → Gᵇ≤ d le p w δ V V′
Gᵇ→Gᵇ≤ d ≤′-refl p w r = r
Gᵇ→Gᵇ≤ d (≤′-step le) p w r = Gᵇ→Gᵇ≤ d le p w r

Gᵇ≤-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) {Φ : Corr Δ Δ′}
    {A} (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ≤ d le₁ p w δ V V′ → Gᵇ≤ d le₂ p w δ V V′
Gᵇ≤-cast d le₁ le₂ p w r = Gᵇ→Gᵇ≤ d le₂ p w (Gᵇ≤→Gᵇ d le₁ p w r)


------------------------------------------------------------------------
-- Peeling a right wrapper
------------------------------------------------------------------------

-- one right wrapper
peelW-map : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR)
    {P P′ : Term Θ → Set₁}
  → (∀ {V} → P V → P′ V) → ∀ {V} → peelW ι W R P V → peelW ι W R P′ V
peelW-map ι (rseal Y) R f {V = V ⟨ s ⟩} (is , r) = is , f r
peelW-map ι (rseal Y) R f {V = ` x₀} ()
peelW-map ι (rseal Y) R f {V = ƛ M₀} ()
peelW-map ι (rseal Y) R f {V = L₀ · M₀} ()
peelW-map ι (rseal Y) R f {V = Λ M₀} ()
peelW-map ι (rseal Y) R f {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelW-map ι (rseal Y) R f {V = V₀ •} ()
peelW-map ι (rseal Y) R f {V = $ κ₀} ()
peelW-map ι (rseal Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-map ι (rseal Y) R f {V = blame} ()
peelW-map ι (rtag Y) R f {V = V ⟨ c ⟩} (is , r) = is , f r
peelW-map ι (rtag Y) R f {V = ` x₀} ()
peelW-map ι (rtag Y) R f {V = ƛ M₀} ()
peelW-map ι (rtag Y) R f {V = L₀ · M₀} ()
peelW-map ι (rtag Y) R f {V = Λ M₀} ()
peelW-map ι (rtag Y) R f {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelW-map ι (rtag Y) R f {V = V₀ •} ()
peelW-map ι (rtag Y) R f {V = $ κ₀} ()
peelW-map ι (rtag Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-map ι (rtag Y) R f {V = blame} ()

peelW-ren : ∀ {ΘR′ Θ Θ′} {ι : Θ ↪ᵗ ΘR} {ι′ : Θ′ ↪ᵗ ΘR′}
    {σR : ΘR ↪ᵗ ΘR′} (σS : Θ ↪ᵗ Θ′) → CohE ι ι′ σS σR
  → (W : Wrap ΘR) {R : Ty ΘR} {R′ : Ty ΘR′}
  → R′ ≡ renameᵗ (toRenameᵗ σR) R
  → {P : Term Θ → Set₁} {P′ : Term Θ′ → Set₁}
  → (∀ {V} → P V → P′ (renameᵗᵐ σS V))
  → ∀ {V} → peelW ι W R P V
  → peelW ι′ (renameWrap σR W) R′ P′ (renameᵗᵐ σS V)
peelW-ren σS h (rseal Y) eq f {V = V ⟨ s ⟩} (is , r) =
  IsSealᴿ-rename h _ s eq is , f r
peelW-ren σS h (rseal Y) eq f {V = ` x₀} ()
peelW-ren σS h (rseal Y) eq f {V = ƛ M₀} ()
peelW-ren σS h (rseal Y) eq f {V = L₀ · M₀} ()
peelW-ren σS h (rseal Y) eq f {V = Λ M₀} ()
peelW-ren σS h (rseal Y) eq f {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelW-ren σS h (rseal Y) eq f {V = V₀ •} ()
peelW-ren σS h (rseal Y) eq f {V = $ κ₀} ()
peelW-ren σS h (rseal Y) eq f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-ren σS h (rseal Y) eq f {V = blame} ()
peelW-ren σS h (rtag Y) eq f {V = V ⟨ c ⟩} (is , r) =
  IsInjVarᴿ-rename h _ c is , f r
peelW-ren σS h (rtag Y) eq f {V = ` x₀} ()
peelW-ren σS h (rtag Y) eq f {V = ƛ M₀} ()
peelW-ren σS h (rtag Y) eq f {V = L₀ · M₀} ()
peelW-ren σS h (rtag Y) eq f {V = Λ M₀} ()
peelW-ren σS h (rtag Y) eq f {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelW-ren σS h (rtag Y) eq f {V = V₀ •} ()
peelW-ren σS h (rtag Y) eq f {V = $ κ₀} ()
peelW-ren σS h (rtag Y) eq f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-ren σS h (rtag Y) eq f {V = blame} ()

-- a tag does not read its representation type
peelW-R : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (Y : TyVar ΘR) {R R′ : Ty ΘR}
    {Q : Term Θ → Set₁} {V}
  → peelW ι (rtag Y) R Q V → peelW ι (rtag Y) R′ Q V
peelW-R ι Y {V = V ⟨ c ⟩} r = r
peelW-R ι Y {V = ` x₀} ()
peelW-R ι Y {V = ƛ M₀} ()
peelW-R ι Y {V = L₀ · M₀} ()
peelW-R ι Y {V = Λ M₀} ()
peelW-R ι Y {V = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelW-R ι Y {V = V₀ •} ()
peelW-R ι Y {V = $ κ₀} ()
peelW-R ι Y {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-R ι Y {V = blame} ()

------------------------------------------------------------------------
-- Monotonicity: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) {w w′} (e : w′ ⊒ w)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr
  → funRel d n p q w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
funRel-mono d n {A′ = A′} p q e {δ} {Vl} {Vr} f e′ le Wl Wr vl vr a t =
  ℰᵍ-≡ (cong (_· Wl) (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong (_· Wr) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) q w″
          (↑ᴵ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) e″))
      (f (⊒-trans e′ e) le Wl Wr vl vr
        (𝒱≤-resp d le p _ (↑ᴵ-trans δ e′ e) a)
        (Typedᴿ-resp A′ (↑ᴵ-trans δ e′ e) t)))

allPair-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr
  → allPair d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allPair-mono d n p e {δ} {Vl} {Vr} f e′ le np =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extPairI-resp
            (↑ᴾ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) np)) e″))
      h))
    (f (⊒-trans e′ e) le np)

allOnly-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr
  → allOnly d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnly-mono d n p e {δ} {Vl} {Vr} f e′ le no =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp
            (↑ᴼ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) no)) e″))
      h))
    (f (⊒-trans e′ e) le no)

allLink-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} {Y} (p : link Y Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr
  → allLink d n Y p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allLink-mono d n {Y = Y} p e {δ} {Vl} {Vr} f e′ le nl =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp (transportI-resp wk↪ᵗ id↪ᵗ
            (≈ᴵ-sym (↑ᴵ-trans δ e′ e)))) e″))
      h))
    (f (⊒-trans e′ e) le (NewLink-≡ (δr≡ (↑ᴵ-trans δ e′ e) Y) nl))

allOnlyG-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : only Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr
  → allOnlyG d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnlyG-mono d zero p e f = f
allOnlyG-mono d (suc k) p e {δ} {Vl} {Vr} f e′ le no =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        Gᵇ≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp
            (↑ᴼ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) no)) e″))
      h))
    (f (⊒-trans e′ e) le no)

allDead-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr
  → allDead d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDead-mono d n p e {δ} {Vl} {Vr} f e′ le np =
  map₂ (λ h → ℰᵍ-≡ (cong _• (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
    (cong _• (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp
            (↑ᴾ-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) np)) e″))
      h))
    (f (⊒-trans e′ e) le np)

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

starFun-mono : ∀ d k {w w′} (e : w′ ⊒ w) {W Vr}
  → funStar d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  → funStar d k (★⊑★ {Φ = []}) ★⊑★ w′ closedI
      (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
starFun-mono ≺ k e {Vr = Wr ⟨ c ⟩} (inj , r) =
  IsInj⇒-rename _ _ c inj ,
  funRel-resp ≺ k ★⊑★ ★⊑★ _ (closedI-transport (ρL e) (ρR e))
    (funRel-mono ≺ k ★⊑★ ★⊑★ e r)
starFun-mono ≻ k e {Vr = Wr ⟨ c ⟩} (inj , r) =
  IsInj⇒-rename _ _ c inj ,
  funRel-resp ≻ k ★⊑★ ★⊑★ _ (closedI-transport (ρL e) (ρR e))
    (funRel-mono ≻ k ★⊑★ ★⊑★ e r)
starFun-mono ≺ k e {Vr = ` x₀} ()
starFun-mono ≺ k e {Vr = ƛ M₀} ()
starFun-mono ≺ k e {Vr = L₀ · M₀} ()
starFun-mono ≺ k e {Vr = Λ M₀} ()
starFun-mono ≺ k e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
starFun-mono ≺ k e {Vr = V₀ •} ()
starFun-mono ≺ k e {Vr = $ κ₀} ()
starFun-mono ≺ k e {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-mono ≺ k e {Vr = blame} ()
starFun-mono ≻ k e {Vr = ` x₀} ()
starFun-mono ≻ k e {Vr = ƛ M₀} ()
starFun-mono ≻ k e {Vr = L₀ · M₀} ()
starFun-mono ≻ k e {Vr = Λ M₀} ()
starFun-mono ≻ k e {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
starFun-mono ≻ k e {Vr = V₀ •} ()
starFun-mono ≻ k e {Vr = $ κ₀} ()
starFun-mono ≻ k e {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-mono ≻ k e {Vr = blame} ()

-- the body of a left-only `∀` into `★`
Gᵇ-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ d n p w δ Vl Vr
  → Gᵇ d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
Gᵇ-mono d zero p e r = r
Gᵇ-mono d (suc k) (⇒⊑★ p q) e r = funStar-mono d k p q e r
Gᵇ-mono d (suc k) (∀⊑ Anv z p) e (i , r) =
  injOf-rename p (ρS e) i , allOnlyG-mono d (suc k) p e r
Gᵇ-mono d (suc k) (∀⊑★ p) e r = allDeadStar-mono d k p e r
Gᵇ-mono d (suc k) ★⊑★ e ()
Gᵇ-mono d (suc k) ι⊑★ e ()
Gᵇ-mono d (suc k) (X⊑★ x) e ()
Gᵇ-mono d (suc k) bot⊑★ e ()
Gᵇ-mono d (suc k) (∀⊑ᴸ y Anv z p) e ()

------------------------------------------------------------------------
-- Monotonicity: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr
    → 𝒱 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒱-mono ≺ n ★⊑★ e {Vl = Vl} {Vr} r = star-mono ≺ n e {Vl} {Vr} r
  𝒱-mono ≻ n ★⊑★ e r = G-mono n ★⊑★ e r
  𝒱-mono ≺ n ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  𝒱-mono ≻ n ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  𝒱-mono ≺ n (X⊑Y {X = X} x) e {δ} r = entry-mono ≺ n e (leaf δ X) r
  𝒱-mono ≻ n (X⊑Y {X = X} x) e {δ} r = entry-mono ≻ n e (leaf δ X) r
  𝒱-mono ≺ n (⇒⊑⇒ p q) e r = funRel-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑⇒ p q) e r = funRel-mono ≻ n p q e r
  𝒱-mono ≺ n (∀⊑∀ p) e r = allPair-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑∀ p) e r = allPair-mono ≻ n p e r
  𝒱-mono ≺ n (⇒⊑★ p q) e r = funStar-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑★ p q) e r = G-mono n (⇒⊑★ p q) e r
  𝒱-mono ≺ n (ι⊑★ {ι = ι}) e (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  𝒱-mono ≻ n ι⊑★ e r = G-mono n ι⊑★ e r
  𝒱-mono ≺ n (X⊑★ {X = X} x) e {δ} r = entry-mono ≺ n e (leaf δ X) r
  𝒱-mono ≻ n (X⊑★ {X = X} x) e {δ} r = entry-mono ≻ n e (leaf δ X) r
  𝒱-mono ≺ n (∀⊑ {B = ★} Anv z p) e (i , r) =
    injOf-rename p (ρS e) i , allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ＇ Y} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ‵ ι} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = B ⇒ C} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = `∀ B} Anv z p) e r = allOnly-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ★} Anv z p) e r = G-mono n (∀⊑ Anv z p) e r
  𝒱-mono ≻ n (∀⊑ {B = ＇ Y} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ‵ ι} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = B ⇒ C} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = `∀ B} Anv z p) e r = allOnly-mono ≻ n p e r
  𝒱-mono ≺ n (∀⊑★ p) e r = allDeadStar-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑★ p) e r = G-mono n (∀⊑★ p) e r
  𝒱-mono ≺ n (∀⊑ᴸ y Anv z p) e r = allLink-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑ᴸ y Anv z p) e r = allLink-mono ≻ n p e r
  𝒱-mono ≺ n bot-elim e ()
  𝒱-mono ≻ n bot-elim e ()
  𝒱-mono ≺ n bot⊑★ e ()
  𝒱-mono ≻ n bot⊑★ e ()

  G-mono : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → G n p w δ Vl Vr
    → G n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  G-mono zero p e r = r
  G-mono (suc k) ★⊑★ e {Vl = Vl} {Vr} r =
    star-mono ≻ (suc k) e {Vl} {Vr} r
  G-mono (suc k) ι⊑ι e (lift (κ , refl , refl)) =
    lift (κ , refl , refl)
  G-mono (suc k) (X⊑Y {X = X} x) e {δ} r =
    entry-mono ≻ k e (leaf δ X) r
  G-mono (suc k) (⇒⊑⇒ p q) e r = funRel-mono ≻ k p q e r
  G-mono (suc k) (∀⊑∀ p) e r = allPair-mono ≻ k p e r
  G-mono (suc k) (⇒⊑★ p q) e r = funStar-mono ≻ k p q e r
  G-mono (suc k) (ι⊑★ {ι = ι}) e (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  G-mono (suc k) (X⊑★ {X = X} x) e {δ} r =
    entry-mono ≻ (suc k) e (leaf δ X) r
  G-mono (suc k) (∀⊑ {B = ★} Anv z p) e (i , r) =
    injOf-rename p (ρS e) i , allOnlyG-mono ≻ (suc k) p e r
  G-mono (suc k) (∀⊑ {B = ＇ Y} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = ‵ ι} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = B ⇒ C} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑ {B = `∀ B} Anv z p) e {Vl = Vl} {Vr} r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} r
  G-mono (suc k) (∀⊑★ p) e r = allDeadStar-mono ≻ k p e r
  G-mono (suc k) (∀⊑ᴸ y Anv z p) e r = allLink-mono ≻ k p e r
  G-mono (suc k) bot-elim e ()
  G-mono (suc k) bot⊑★ e ()

  entry-mono : ∀ d n {w w′} (e : w′ ⊒ w) (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → entry d n w en Vl Vr
    → entry d n w′ (renameEntry (ρL e) (ρR e) en)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  entry-mono d n {w′ = w′} e (seals X Xs Ys c) {Vl = V ⟨ s ⟩} {Vr} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) _ s
      (repL-rename (ρL e) (ρR e) Xs c) is ,
    subst (λ m → peelL d n w′ m (map (renameVar (ρL e)) Xs)
                   (map (renameWrap (ρR e)) Ys) (renameDesc (ρL e) (ρR e) c)
                   (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) Vr))
      (sym (modeOf-map d (renameWrap (ρR e)) Ys))
      (peelL-mono d n e (modeOf d Ys) Xs Ys c r)
  entry-mono d n e (seals X Xs Ys c) {Vl = ` x₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = ƛ M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = L₀ · M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = Λ M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = V₀ •} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = $ κ₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = blame} ()

  peelL-mono : ∀ d n {w w′} (e : w′ ⊒ w) m Xs Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelL d n w m Xs Ys c Vl Vr
    → peelL d n w′ m (map (renameVar (ρL e)) Xs)
        (map (renameWrap (ρR e)) Ys) (renameDesc (ρL e) (ρR e) c)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  peelL-mono d n e m [] Ys c r = peelR-mono d n e m Ys c r
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = V ⟨ s ⟩} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) _ s
      (repL-rename (ρL e) (ρR e) Xs c) is ,
    peelL-mono d n e m Xs Ys c r
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = ` x₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = ƛ M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = L₀ · M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = Λ M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = V₀ •} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = $ κ₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = L₀ ⊕[ op₀ ] M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = blame} ()

  peelR-mono : ∀ d n {w w′} (e : w′ ⊒ w) m Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelR d n w m Ys c Vl Vr
    → peelR d n w′ m (map (renameWrap (ρR e)) Ys)
        (renameDesc (ρL e) (ρR e) c)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  peelR-mono d n e m [] c r = contents-mono d n e m c r
  peelR-mono d n e m (W ∷ Ys) c r =
    peelW-ren (ρS e) (coh e) W (repR-rename (ρL e) (ρR e) Ys c)
      (λ r′ → peelR-mono d n e m Ys c r′) r

  contents-mono : ∀ d n {w w′} (e : w′ ⊒ w) m
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → contents d n w m c Vl Vr
    → contents d n w′ m (renameDesc (ρL e) (ρR e) c)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  contents-mono d zero e later c r = r
  contents-mono d (suc k) e later (atom A A′ R ρl ρr) (lift r) =
    lift (atomMono R (ρL e) (ρR e) (ρS e) (coh e) r)
  contents-mono d zero e guarded (atom A A′ R ρl ρr) r = tt
  contents-mono d (suc k) e guarded (atom A A′ R ρl ρr) (lift r) =
    lift (atomMono R (ρL e) (ρR e) (ρS e) (coh e) r)
  contents-mono d (suc k) e later (desc p env envR) r =
    𝒱-resp d k p _ (envI-transport (ρL e) (ρR e) env envR)
      (𝒱-mono d k p e r)
  contents-mono d zero e guarded (desc p env envR) r = r
  contents-mono d (suc k) e guarded (desc p env envR) r =
    G-resp (suc k) p _ (envI-transport (ρL e) (ρR e) env envR)
      (G-mono (suc k) p e r)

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
    subst (λ t → tagRel d n w′ t (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr))
      (sym (tags≡ e X))
      (tagRel-mono d n e (tag w X) r)
  starGround-mono d n e (‵ ι) (lift r) =
    lift (baseInj-mono ι (ρL e) (ρS e) r)
  starGround-mono d zero e ★⇒★ r = r
  starGround-mono d (suc k) e ★⇒★ r = starFun-mono d k e r
  starGround-mono d zero e ∀★ r = r
  starGround-mono d (suc k) e ∀★ r =
    allDeadStar-resp d k (★⊑★ {Φ = dead []}) _
      (closedI-transport (ρL e) (ρR e))
      (allDeadStar-mono d k ★⊑★ e r)

  tagRel-mono : ∀ d n {w w′} (e : w′ ⊒ w) (t : Tag (ΔL w) (ΔR w)) {W Vr}
    → tagRel d n w t W Vr
    → tagRel d n w′ (renameTag (ρL e) (ρR e) t)
        (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
  tagRel-mono d n e (just Y , en) {Vr = Wr ⟨ c ⟩} (inj , r) =
    IsInjVarᴿ-rename (coh e) _ c inj , entry-mono d n e en r
  tagRel-mono d n e (just Y , en) {Vr = ` x₀} ()
  tagRel-mono d n e (just Y , en) {Vr = ƛ M₀} ()
  tagRel-mono d n e (just Y , en) {Vr = L₀ · M₀} ()
  tagRel-mono d n e (just Y , en) {Vr = Λ M₀} ()
  tagRel-mono d n e (just Y , en) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  tagRel-mono d n e (just Y , en) {Vr = V₀ •} ()
  tagRel-mono d n e (just Y , en) {Vr = $ κ₀} ()
  tagRel-mono d n e (just Y , en) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  tagRel-mono d n e (just Y , en) {Vr = blame} ()
  tagRel-mono d n e (nothing , en) r = entry-mono d n e en r

------------------------------------------------------------------------
-- Downward closure: the clauses that quantify over futures
------------------------------------------------------------------------

funRel-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → funRel d n p q w δ Vl Vr → funRel d n′ p q w δ Vl Vr
funRel-down d le p q w f e le₁ Wl Wr vl vr a t =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) q w″)
    (f e le₂ Wl Wr vl vr (𝒱≤-cast d le₁ le₂ p _ a) t)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allPair-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : pair Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allPair d n p w δ Vl Vr → allPair d n′ p w δ Vl Vr
allPair-down d le p w f e le₁ np =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ np)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnly-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : only Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr → allOnly d n′ p w δ Vl Vr
allOnly-down d le p w f e le₁ no =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ no)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allLink-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B} {Y}
    (p : link Y Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allLink d n Y p w δ Vl Vr → allLink d n′ Y p w δ Vl Vr
allLink-down d le p w f e le₁ nl =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ nl)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnlyG-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : only Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr → allOnlyG d n′ p w δ Vl Vr
allOnlyG-down d z≤n p w f = tt
allOnlyG-down d (s≤s le) p w f e le₁ no =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      Gᵇ≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ no)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ (s≤s le))

allDead-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr → allDead d n′ p w δ Vl Vr
allDead-down d le p w f e le₁ np =
  map₂ (ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    ) (f e le₂ np)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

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

Gᵇ-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ d n p w δ Vl Vr → Gᵇ d n′ p w δ Vl Vr
Gᵇ-down d z≤n p w r = tt
Gᵇ-down d (s≤s le) (⇒⊑★ p q) w r = funStar-down d le p q w r
Gᵇ-down d (s≤s le) (∀⊑ Anv z p) w (i , r) =
  i , allOnlyG-down d (s≤s le) p w r
Gᵇ-down d (s≤s le) (∀⊑★ p) w r = allDeadStar-down d le p w r
Gᵇ-down d (s≤s le) ★⊑★ w ()
Gᵇ-down d (s≤s le) ι⊑★ w ()
Gᵇ-down d (s≤s le) (X⊑★ x) w ()
Gᵇ-down d (s≤s le) bot⊑★ w ()
Gᵇ-down d (s≤s le) (∀⊑ᴸ y Anv z p) w ()

------------------------------------------------------------------------
-- Downward closure: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → 𝒱 d n p w δ Vl Vr → 𝒱 d n′ p w δ Vl Vr
  𝒱-down ≺ le ★⊑★ w {Vl = Vl} {Vr} r = star-down ≺ le w {Vl} {Vr} r
  𝒱-down ≻ le ★⊑★ w r = G-down le ★⊑★ w r
  𝒱-down ≺ le ι⊑ι w r = r
  𝒱-down ≻ le ι⊑ι w r = r
  𝒱-down ≺ le (X⊑Y {X = X} x) w {δ} r = entry-down ≺ le w (leaf δ X) r
  𝒱-down ≻ le (X⊑Y {X = X} x) w {δ} r = entry-down ≻ le w (leaf δ X) r
  𝒱-down ≺ le (⇒⊑⇒ p q) w r = funRel-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑⇒ p q) w r = funRel-down ≻ le p q w r
  𝒱-down ≺ le (∀⊑∀ p) w r = allPair-down ≺ le p w r
  𝒱-down ≻ le (∀⊑∀ p) w r = allPair-down ≻ le p w r
  𝒱-down ≺ le (⇒⊑★ p q) w r = funStar-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑★ p q) w r = G-down le (⇒⊑★ p q) w r
  𝒱-down ≺ le ι⊑★ w r = r
  𝒱-down ≻ le ι⊑★ w r = G-down le ι⊑★ w r
  𝒱-down ≺ le (X⊑★ {X = X} x) w {δ} r = entry-down ≺ le w (leaf δ X) r
  𝒱-down ≻ le (X⊑★ {X = X} x) w {δ} r = entry-down ≻ le w (leaf δ X) r
  𝒱-down ≺ le (∀⊑ {B = ★} Anv z p) w (i , r) =
    i , allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ＇ Y} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ‵ ι} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = B ⇒ C} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = `∀ B} Anv z p) w r = allOnly-down ≺ le p w r
  𝒱-down ≻ le (∀⊑ {B = ★} Anv z p) w r = G-down le (∀⊑ Anv z p) w r
  𝒱-down ≻ le (∀⊑ {B = ＇ Y} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = ‵ ι} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = B ⇒ C} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = `∀ B} Anv z p) w r = allOnly-down ≻ le p w r
  𝒱-down ≺ le (∀⊑★ p) w r = allDeadStar-down ≺ le p w r
  𝒱-down ≻ le (∀⊑★ p) w r = G-down le (∀⊑★ p) w r
  𝒱-down ≺ le (∀⊑ᴸ y Anv z p) w r = allLink-down ≺ le p w r
  𝒱-down ≻ le (∀⊑ᴸ y Anv z p) w r = allLink-down ≻ le p w r
  𝒱-down ≺ le bot-elim w ()
  𝒱-down ≻ le bot-elim w ()
  𝒱-down ≺ le bot⊑★ w ()
  𝒱-down ≻ le bot⊑★ w ()

  G-down : ∀ {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → G n p w δ Vl Vr → G n′ p w δ Vl Vr
  G-down z≤n p w r = tt
  G-down (s≤s le) ★⊑★ w {Vl = Vl} {Vr} r =
    star-down ≻ (s≤s le) w {Vl} {Vr} r
  G-down (s≤s le) ι⊑ι w r = r
  G-down (s≤s le) (X⊑Y {X = X} x) w {δ} r =
    entry-down ≻ le w (leaf δ X) r
  G-down (s≤s le) (⇒⊑⇒ p q) w r = funRel-down ≻ le p q w r
  G-down (s≤s le) (∀⊑∀ p) w r = allPair-down ≻ le p w r
  G-down (s≤s le) (⇒⊑★ p q) w r = funStar-down ≻ le p q w r
  G-down (s≤s le) ι⊑★ w r = r
  G-down (s≤s le) (X⊑★ {X = X} x) w {δ} r =
    entry-down ≻ (s≤s le) w (leaf δ X) r
  G-down (s≤s le) (∀⊑ {B = ★} Anv z p) w (i , r) =
    i , allOnlyG-down ≻ (s≤s le) p w r
  G-down (s≤s le) (∀⊑ {B = ＇ Y} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = ‵ ι} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = B ⇒ C} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑ {B = `∀ B} Anv z p) w {Vl = Vl} {Vr} r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} r
  G-down (s≤s le) (∀⊑★ p) w r = allDeadStar-down ≻ le p w r
  G-down (s≤s le) (∀⊑ᴸ y Anv z p) w r = allLink-down ≻ le p w r
  G-down (s≤s le) bot-elim w ()
  G-down (s≤s le) bot⊑★ w ()

  entry-down : ∀ d {n n′} (le : n′ ≤ n) w (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → entry d n w en Vl Vr → entry d n′ w en Vl Vr
  entry-down d le w (seals X Xs Ys c) {Vl = V ⟨ s ⟩} (is , r) =
    is , peelL-down d le w (modeOf d Ys) Xs Ys c r
  entry-down d le w (seals X Xs Ys c) {Vl = ` x₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = ƛ M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = L₀ · M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = Λ M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  entry-down d le w (seals X Xs Ys c) {Vl = V₀ •} ()
  entry-down d le w (seals X Xs Ys c) {Vl = $ κ₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = blame} ()

  peelL-down : ∀ d {n n′} (le : n′ ≤ n) w m Xs Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelL d n w m Xs Ys c Vl Vr → peelL d n′ w m Xs Ys c Vl Vr
  peelL-down d le w m [] Ys c r = peelR-down d le w m Ys c r
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = V ⟨ s ⟩} (is , r) =
    is , peelL-down d le w m Xs Ys c r
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = ` x₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = ƛ M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = L₀ · M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = Λ M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = V₀ •} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = $ κ₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = L₀ ⊕[ op₀ ] M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = blame} ()

  peelR-down : ∀ d {n n′} (le : n′ ≤ n) w m Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelR d n w m Ys c Vl Vr → peelR d n′ w m Ys c Vl Vr
  peelR-down d le w m [] c r = contents-down d le w m c r
  peelR-down d le w m (W ∷ Ys) c r =
    peelW-map (ιʷ w) W (repR Ys c)
      (λ r′ → peelR-down d le w m Ys c r′) r

  contents-down : ∀ d {n n′} (le : n′ ≤ n) w m
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → contents d n w m c Vl Vr → contents d n′ w m c Vl Vr
  contents-down d (z≤n {zero}) w later c r = r
  contents-down d (z≤n {suc k}) w later c r = tt
  contents-down d (s≤s le) w later (atom A A′ R ρl ρr) (lift r) =
    lift (atomDown* R le r)
  contents-down d (z≤n {zero}) w guarded (atom A A′ R ρl ρr) r = r
  contents-down d (z≤n {suc k}) w guarded (atom A A′ R ρl ρr) r = tt
  contents-down d (s≤s le) w guarded (atom A A′ R ρl ρr) (lift r) =
    lift (atomDown* R le r)
  contents-down d (s≤s le) w later (desc p env envR) r =
    𝒱-down d le p w r
  contents-down d (z≤n {zero}) w guarded (desc p env envR) r = r
  contents-down d (z≤n {suc k}) w guarded (desc p env envR) r = tt
  contents-down d (s≤s le) w guarded (desc p env envR) r =
    G-down (s≤s le) p w r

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
  starGround-down d le w (＇ X) r = tagRel-down d le w (tag w X) r
  starGround-down d le w (‵ ι) r = r
  starGround-down d z≤n w ★⇒★ r = tt
  starGround-down d (s≤s le) w ★⇒★ r = funStar-down d le ★⊑★ ★⊑★ w r
  starGround-down d z≤n w ∀★ r = tt
  starGround-down d (s≤s le) w ∀★ r = allDeadStar-down d le ★⊑★ w r

  tagRel-down : ∀ d {n n′} (le : n′ ≤ n) w (t : Tag (ΔL w) (ΔR w)) {W Vr}
    → tagRel d n w t W Vr → tagRel d n′ w t W Vr
  tagRel-down d le w (just Y , en) {Vr = Wr ⟨ c ⟩} (inj , r) =
    inj , entry-down d le w en r
  tagRel-down d le w (just Y , en) {Vr = ` x₀} ()
  tagRel-down d le w (just Y , en) {Vr = ƛ M₀} ()
  tagRel-down d le w (just Y , en) {Vr = L₀ · M₀} ()
  tagRel-down d le w (just Y , en) {Vr = Λ M₀} ()
  tagRel-down d le w (just Y , en) {Vr = ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
  tagRel-down d le w (just Y , en) {Vr = V₀ •} ()
  tagRel-down d le w (just Y , en) {Vr = $ κ₀} ()
  tagRel-down d le w (just Y , en) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  tagRel-down d le w (just Y , en) {Vr = blame} ()
  tagRel-down d le w (nothing , en) r = entry-down d le w en r

