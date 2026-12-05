module proof.LR.Monotone where

-- File Charter:
--   * Kripke monotonicity and downward closure of the value relation
--     (notes/logrel-dgg.md, Section 6.9, lemma 2; Section 7).
--   * Monotonicity: values related in a world stay related, renamed, in
--     every future world under the transported interpretation.  The
--     function and `∀` clauses are monotone by their own quantification
--     over futures; `★`, tags, entries and contents by induction on the
--     stage and the left term, following the definitions.
--   * Downward closure: values related at a stage are related at every
--     lower stage.
--   * Both need the semantic leaves of the interpretation to be monotone
--     and downward closed (`GoodI`).  The leaves the relation builds
--     itself (`leafBelow`, `leafG`, `⊤Ω`) are, by these lemmas at lower
--     stages on the descriptors' own interpretations, which have no
--     semantic leaves.
--   * The absurd clauses spell out the catch-all clauses of the
--     definitions, one per term or cast constructor.

open import Data.Empty using (⊥; ⊥-elim)
import Data.Fin as Fin
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s; _≤′_; ≤′-refl;
  ≤′-step; _≤?_)
open import Data.Nat.Properties using (≤⇒≤′; ≤-trans)
open import Data.Product using (_,_; _×_)
open import Data.Unit using (tt)
open import Data.Vec using (Vec; lookup) renaming ([] to []ᵛ; _∷_ to _∷ᵛ_)
import Data.Vec as Vec
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (Env∼; _‼_; _⊢_∼_; id; _↦_; ∀ᶜ_; _!; ？_;
  inst_; gen_; bot-elim; bot-intro; rename∼; renameGround; _↪ᵗ_;
  toRenameᵗ; id↪ᵗ)
open import Conversion using (Conv↓; seal; _↦↓_; `∀↓_; id↓; rename↓)
open import CastTerms using (Term; renameᵗᵐ; `_; ƛ_; _·_; Λ_; _⦂∀_[_];
  $; _⊕[_]_; _⟨_⟩; _↑_; _↓_; blame)
open import proof.DGG.CenterRename using (_∘↪_)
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

IsSeal-rename : ∀ {A B : Ty Δ} (σ : Δ ⇒ʳ Δ′) {X R R′} (s : Conv↓ Δ A B)
  → R′ ≡ renameᵗ σ R → IsSeal X R s → IsSeal (σ X) R′ (rename↓ σ s)
IsSeal-rename σ (seal X′ R₀) eq (refl , refl) = refl , sym eq
IsSeal-rename σ (c ↦↓ d) eq ()
IsSeal-rename σ (`∀↓ c) eq ()
IsSeal-rename σ (id↓ A) eq ()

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
    (s : Conv↓ Θ A B)
  → R′ ≡ renameᵗ (toRenameᵗ σR) R → IsSealᴿ ι Y R s
  → IsSealᴿ ι′ (toRenameᵗ σR Y) R′ (rename↓ (toRenameᵗ σS) s)
IsSealᴿ-rename {σR = σR} h (seal Y′ R₀) eq (refl , refl) =
  sym (h Y′) , trans (sym (CohE-ty h R₀)) (sym eq)
IsSealᴿ-rename h (c ↦↓ d) eq ()
IsSealᴿ-rename h (`∀↓ c) eq ()
IsSealᴿ-rename h (id↓ A) eq ()

IsInjVarᴿ-rename : ∀ {Θ Θ′} {ι : Θ ↪ᵗ Δ} {ι′ : Θ′ ↪ᵗ Δ′} {σS σR}
    → CohE ι ι′ σS σR
    → ∀ {μ : Env∼ Θ} {μ′ : Env∼ Θ′} {A B : Ty Θ}
    (eq : ∀ X → μ′ ‼ (toRenameᵗ σS X) ≡ μ ‼ X) {Y} (c : μ ⊢ A ∼ B)
  → IsInjVarᴿ ι Y c
  → IsInjVarᴿ ι′ (toRenameᵗ σR Y)
      (rename∼ {μ′ = μ′} (toRenameᵗ σS) eq c)
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ＇ Y′ ⦄ c) refl = sym (h Y′)
IsInjVarᴿ-rename h eq (id a₀) ()
IsInjVarᴿ-rename h eq (c₀ ↦ d₀) ()
IsInjVarᴿ-rename h eq (∀ᶜ c₀) ()
IsInjVarᴿ-rename h eq (？ c₀) ()
IsInjVarᴿ-rename h eq (inst_ c₀ h₀) ()
IsInjVarᴿ-rename h eq (gen_ c₀ h₀) ()
IsInjVarᴿ-rename h eq (bot-elim) ()
IsInjVarᴿ-rename h eq (bot-intro) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ‵ ι₀ ⦄ c₀) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c₀) ()
IsInjVarᴿ-rename h eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInjBase-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) {ι} (c : μ ⊢ A ∼ B)
  → IsInjBase ι c → IsInjBase ι (rename∼ {μ′ = μ′} ρ eq c)
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) refl = refl
IsInjBase-rename ρ eq (id a₀) ()
IsInjBase-rename ρ eq (c₀ ↦ d₀) ()
IsInjBase-rename ρ eq (∀ᶜ c₀) ()
IsInjBase-rename ρ eq (？ c₀) ()
IsInjBase-rename ρ eq (inst_ c₀ h₀) ()
IsInjBase-rename ρ eq (gen_ c₀ h₀) ()
IsInjBase-rename ρ eq (bot-elim) ()
IsInjBase-rename ρ eq (bot-intro) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ＇ Y₀ ⦄ c₀) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c₀) ()
IsInjBase-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInj⇒-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) (c : μ ⊢ A ∼ B)
  → IsInj⇒ c → IsInj⇒ (rename∼ {μ′ = μ′} ρ eq c)
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ★⇒★ ⦄ c) tt = tt
IsInj⇒-rename ρ eq (id a₀) ()
IsInj⇒-rename ρ eq (c₀ ↦ d₀) ()
IsInj⇒-rename ρ eq (∀ᶜ c₀) ()
IsInj⇒-rename ρ eq (？ c₀) ()
IsInj⇒-rename ρ eq (inst_ c₀ h₀) ()
IsInj⇒-rename ρ eq (gen_ c₀ h₀) ()
IsInj⇒-rename ρ eq (bot-elim) ()
IsInj⇒-rename ρ eq (bot-intro) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ＇ Y₀ ⦄ c₀) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ‵ ι₀ ⦄ c₀) ()
IsInj⇒-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c₀) ()

IsInj∀-rename : ∀ {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B : Ty Δ}
    (ρ : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ (ρ X) ≡ μ ‼ X) (c : μ ⊢ A ∼ B)
  → IsInj∀ c → IsInj∀ (rename∼ {μ′ = μ′} ρ eq c)
IsInj∀-rename ρ eq (_! ⦃ Gᵍ = ∀★ ⦄ c) tt = tt
IsInj∀-rename ρ eq (id a₀) ()
IsInj∀-rename ρ eq (c₀ ↦ d₀) ()
IsInj∀-rename ρ eq (∀ᶜ c₀) ()
IsInj∀-rename ρ eq (？ c₀) ()
IsInj∀-rename ρ eq (inst_ c₀ h₀) ()
IsInj∀-rename ρ eq (gen_ c₀ h₀) ()
IsInj∀-rename ρ eq (bot-elim) ()
IsInj∀-rename ρ eq (bot-intro) ()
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
injFun-rename σ {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
injFun-rename σ {V = $ κ₀} ()
injFun-rename σ {V = L₀ ⊕[ op₀ ] M₀} ()
injFun-rename σ {V = M₀ ↑ c₀} ()
injFun-rename σ {V = M₀ ↓ c₀} ()
injFun-rename σ {V = blame} ()

injAll-rename : ∀ (σ : Δ ↪ᵗ Δ′) {V : Term Δ}
  → injAll V → injAll (renameᵗᵐ σ V)
injAll-rename σ {V = W ⟨ c ⟩} i = IsInj∀-rename _ _ c i
injAll-rename σ {V = ` x₀} ()
injAll-rename σ {V = ƛ M₀} ()
injAll-rename σ {V = L₀ · M₀} ()
injAll-rename σ {V = Λ M₀} ()
injAll-rename σ {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
injAll-rename σ {V = $ κ₀} ()
injAll-rename σ {V = L₀ ⊕[ op₀ ] M₀} ()
injAll-rename σ {V = M₀ ↑ c₀} ()
injAll-rename σ {V = M₀ ↓ c₀} ()
injAll-rename σ {V = blame} ()

injOf-rename : ∀ {Δ₀ Δ₀′} {Φ : Corr Δ₀ Δ₀′} {A B} (p : Φ ⊢ A ⊑ B)
    (σ : Δ ↪ᵗ Δ′) {V : Term Δ}
  → injOf p V → injOf p (renameᵗᵐ σ V)
injOf-rename (⇒⊑★ p q) σ {V} i = injFun-rename σ {V} i
injOf-rename (∀⊑ Anv z p) σ {V} i = injOf-rename p σ {V} i
injOf-rename ∀★⊑★ σ {V} i = injAll-rename σ {V} i
injOf-rename (∀⊑★ ns p) σ {V} i = injAll-rename σ {V} i
injOf-rename ★⊑★ σ i = i
injOf-rename ι⊑ι σ i = i
injOf-rename (X⊑Y x) σ i = i
injOf-rename (⇒⊑⇒ p q) σ i = i
injOf-rename (∀⊑∀ p) σ i = i
injOf-rename ι⊑★ σ i = i
injOf-rename (X⊑★ x) σ i = i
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
leaf≈ (envI-transport σL σR env envR) X =
  syn≈ (sym (lookup-renameEntries σL σR env X))

closedI-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
  → transportI σL σR closedI ≈ᴵ closedI
δl≡ (closedI-transport σL σR) ()
δr≡ (closedI-transport σL σR) ()
leaf≈ (closedI-transport σL σR) ()

------------------------------------------------------------------------
-- Good leaves: monotone and downward closed
------------------------------------------------------------------------

MonoΩ : RelΩ ΘL ΘR → Set
MonoΩ R = ∀ k w τL τR {w′} (e : w′ ⊒ w) {V V′}
  → R k w τL τR V V′
  → R k w′ (ρL e ∘↪ τL) (ρR e ∘↪ τR)
      (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′)

DownΩ : RelΩ ΘL ΘR → Set
DownΩ R = ∀ {k k′} → k′ ≤ k → ∀ w τL τR {V V′}
  → R k w τL τR V V′ → R k′ w τL τR V V′

data GoodLeaf {ΘL ΘR} : Leaf ΘL ΘR → Set₁ where
  good-syn : ∀ {en} → GoodLeaf (syn en)
  good-sem : ∀ {R} → MonoΩ R → DownΩ R → GoodLeaf (sem R)

GoodI : Interp Δ Δ′ ΘL ΘR → Set₁
GoodI δ = ∀ X → GoodLeaf (leaf δ X)

good-envI : ∀ {env : Vec (Entry ΘL ΘR) Δ} {envR : Vec (Ty ΘR) Δ′}
  → GoodI (envI env envR)
good-envI X = good-syn

good-closedI : GoodI (closedI {ΘL} {ΘR})
good-closedI ()

------------------------------------------------------------------------
-- Stage-bounded helpers depend only on the stage
------------------------------------------------------------------------

𝒱≤-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) {Φ : Corr Δ Δ′}
    {A A′} (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱≤ d le₁ p w δ V V′ → 𝒱≤ d le₂ p w δ V V′
𝒱≤-cast d (≤′-step le₁) le₂ p w r = 𝒱≤-cast d le₁ le₂ p w r
𝒱≤-cast d ≤′-refl (≤′-step le₂) p w r = 𝒱≤-cast d ≤′-refl le₂ p w r
𝒱≤-cast d ≤′-refl ≤′-refl p w r = r

𝒱<→𝒱 : ∀ d {m n} (lt : suc m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱< d lt p w δ V V′ → 𝒱 d m p w δ V V′
𝒱<→𝒱 d ≤′-refl p w r = r
𝒱<→𝒱 d (≤′-step lt) p w r = 𝒱<→𝒱 d lt p w r

𝒱→𝒱< : ∀ d {m n} (lt : suc m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d m p w δ V V′ → 𝒱< d lt p w δ V V′
𝒱→𝒱< d ≤′-refl p w r = r
𝒱→𝒱< d (≤′-step lt) p w r = 𝒱→𝒱< d lt p w r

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

starAt-cast : ∀ d {m a b} (le₁ : m ≤′ a) (le₂ : m ≤′ b) w {V V′}
  → starAt d le₁ w V V′ → starAt d le₂ w V V′
starAt-cast ≺ (≤′-step le₁) le₂ w r = starAt-cast ≺ le₁ le₂ w r
starAt-cast ≺ ≤′-refl (≤′-step le₂) w r = starAt-cast ≺ ≤′-refl le₂ w r
starAt-cast ≺ ≤′-refl ≤′-refl w r = r
starAt-cast ≻ (≤′-step le₁) le₂ w r = starAt-cast ≻ le₁ le₂ w r
starAt-cast ≻ ≤′-refl (≤′-step le₂) w r = starAt-cast ≻ ≤′-refl le₂ w r
starAt-cast ≻ ≤′-refl ≤′-refl w r = r

-- the semantic leaves depend on the bound, not on its proof
leafBelow-≈ : ∀ d {n′ a b} (le₁ : n′ ≤′ a) (le₂ : n′ ≤′ b)
    (c : Desc ΘL ΘR)
  → sem (leafBelow d le₁ c) ≈ˡ sem (leafBelow d le₂ c)
leafBelow-≈ d {n′} le₁ le₂ c = sem≈ (to le₁ le₂) (to le₂ le₁)
  where
  cast : ∀ {m x y} (lt₁ : suc m ≤′ x) (lt₂ : suc m ≤′ y) w
      (c′ : Desc (ΔL w) (ΔR w)) {V V′}
    → descBelow d lt₁ w c′ V V′ → descBelow d lt₂ w c′ V V′
  cast lt₁ lt₂ w (desc p env envR) r =
    𝒱→𝒱< d lt₂ p w (𝒱<→𝒱 d lt₁ p w r)

  to : ∀ {x y} (l₁ : n′ ≤′ x) (l₂ : n′ ≤′ y) k w τL τR V V′
    → leafBelow d l₁ c k w τL τR V V′ → leafBelow d l₂ c k w τL τR V V′
  to l₁ l₂ k w τL τR V V′ r with suc k ≤? n′
  ... | yes lt = cast _ _ w (renameDesc τL τR c) r
  ... | no _ = r

leafG-≈ : ∀ {n′ a b} (le₁ : n′ ≤′ a) (le₂ : n′ ≤′ b) (c : Desc ΘL ΘR)
  → sem (leafG le₁ c) ≈ˡ sem (leafG le₂ c)
leafG-≈ {n′ = n′} le₁ le₂ c = sem≈ (to le₁ le₂) (to le₂ le₁)
  where
  cast : ∀ {m x y} (l₁ : m ≤′ x) (l₂ : m ≤′ y) w
      (c′ : Desc (ΔL w) (ΔR w)) {V V′}
    → descG l₁ w c′ V V′ → descG l₂ w c′ V V′
  cast l₁ l₂ w (desc p env envR) r = G→G≤ l₂ p w (G≤→G l₁ p w r)

  to : ∀ {x y} (l₁ : n′ ≤′ x) (l₂ : n′ ≤′ y) k w τL τR V V′
    → leafG l₁ c k w τL τR V V′ → leafG l₂ c k w τL τR V V′
  to l₁ l₂ k w τL τR V V′ r with k ≤? n′
  ... | yes le = cast _ _ w (renameDesc τL τR c) r
  ... | no _ = r

laterΩ-≈ : ∀ {R R′ : RelΩ ΘL ΘR} → sem R ≈ˡ sem R′
  → sem (laterΩ R) ≈ˡ sem (laterΩ R′)
laterΩ-≈ (sem≈ to from) = sem≈ (go to) (go from)
  where
  go : ∀ {R R′ : RelΩ ΘL ΘR}
    → (∀ k w τL τR V V′ → R k w τL τR V V′ → R′ k w τL τR V V′)
    → ∀ k w τL τR V V′ → laterΩ R k w τL τR V V′
    → laterΩ R′ k w τL τR V V′
  go t zero w τL τR V V′ r = r
  go t (suc k) w τL τR V V′ r = t k w τL τR V V′ r

onlyLeaf-≈ : ∀ d {n′ a b} (le₁ : n′ ≤′ a) (le₂ : n′ ≤′ b)
    (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR)
  → sem (onlyLeaf d le₁ Ys c) ≈ˡ sem (onlyLeaf d le₂ Ys c)
onlyLeaf-≈ ≺ le₁ le₂ Ys c = leafBelow-≈ ≺ le₁ le₂ c
onlyLeaf-≈ ≻ le₁ le₂ [] c = leafG-≈ le₁ le₂ c
onlyLeaf-≈ ≻ le₁ le₂ (W ∷ Ys) c = laterΩ-≈ (leafBelow-≈ ≻ le₁ le₂ c)

------------------------------------------------------------------------
-- Peeling a list of seals
------------------------------------------------------------------------

peelSL-map : ∀ {Θ} (Xs : List (TyVar ΘL)) (c : Desc ΘL ΘR)
    {P P′ : Term ΘL → Term Θ → Set}
  → (∀ {V V′} → P V V′ → P′ V V′)
  → ∀ {V V′} → peelSL Xs c P V V′ → peelSL Xs c P′ V V′
peelSL-map [] c f r = f r
peelSL-map (X ∷ Xs) c f {V = V ↓ s} (is , r) = is , peelSL-map Xs c f r
peelSL-map (X ∷ Xs) c f {V = ` x₀} ()
peelSL-map (X ∷ Xs) c f {V = ƛ M₀} ()
peelSL-map (X ∷ Xs) c f {V = L₀ · M₀} ()
peelSL-map (X ∷ Xs) c f {V = Λ M₀} ()
peelSL-map (X ∷ Xs) c f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelSL-map (X ∷ Xs) c f {V = $ κ₀} ()
peelSL-map (X ∷ Xs) c f {V = L₀ ⊕[ op₀ ] M₀} ()
peelSL-map (X ∷ Xs) c f {V = W₀ ⟨ c₀ ⟩} ()
peelSL-map (X ∷ Xs) c f {V = M₀ ↑ c₀} ()
peelSL-map (X ∷ Xs) c f {V = blame} ()

-- one right wrapper
peelW-map : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR)
    {P P′ : Term Θ → Set}
  → (∀ {V} → P V → P′ V) → ∀ {V} → peelW ι W R P V → peelW ι W R P′ V
peelW-map ι (rseal Y) R f {V = V ↓ s} (is , r) = is , f r
peelW-map ι (rseal Y) R f {V = ` x₀} ()
peelW-map ι (rseal Y) R f {V = ƛ M₀} ()
peelW-map ι (rseal Y) R f {V = L₀ · M₀} ()
peelW-map ι (rseal Y) R f {V = Λ M₀} ()
peelW-map ι (rseal Y) R f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-map ι (rseal Y) R f {V = $ κ₀} ()
peelW-map ι (rseal Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-map ι (rseal Y) R f {V = W₀ ⟨ c₀ ⟩} ()
peelW-map ι (rseal Y) R f {V = M₀ ↑ c₀} ()
peelW-map ι (rseal Y) R f {V = blame} ()
peelW-map ι (rtag Y) R f {V = V ⟨ c ⟩} (is , r) = is , f r
peelW-map ι (rtag Y) R f {V = ` x₀} ()
peelW-map ι (rtag Y) R f {V = ƛ M₀} ()
peelW-map ι (rtag Y) R f {V = L₀ · M₀} ()
peelW-map ι (rtag Y) R f {V = Λ M₀} ()
peelW-map ι (rtag Y) R f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-map ι (rtag Y) R f {V = $ κ₀} ()
peelW-map ι (rtag Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-map ι (rtag Y) R f {V = M₀ ↑ c₀} ()
peelW-map ι (rtag Y) R f {V = M₀ ↓ c₀} ()
peelW-map ι (rtag Y) R f {V = blame} ()

peelW-ren : ∀ {ΘR′ Θ Θ′} {ι : Θ ↪ᵗ ΘR} {ι′ : Θ′ ↪ᵗ ΘR′}
    {σR : ΘR ↪ᵗ ΘR′} (σS : Θ ↪ᵗ Θ′) → CohE ι ι′ σS σR
  → (W : Wrap ΘR) {R : Ty ΘR} {R′ : Ty ΘR′}
  → R′ ≡ renameᵗ (toRenameᵗ σR) R
  → {P : Term Θ → Set} {P′ : Term Θ′ → Set}
  → (∀ {V} → P V → P′ (renameᵗᵐ σS V))
  → ∀ {V} → peelW ι W R P V
  → peelW ι′ (renameWrap σR W) R′ P′ (renameᵗᵐ σS V)
peelW-ren σS h (rseal Y) eq f {V = V ↓ s} (is , r) =
  IsSealᴿ-rename h s eq is , f r
peelW-ren σS h (rseal Y) eq f {V = ` x₀} ()
peelW-ren σS h (rseal Y) eq f {V = ƛ M₀} ()
peelW-ren σS h (rseal Y) eq f {V = L₀ · M₀} ()
peelW-ren σS h (rseal Y) eq f {V = Λ M₀} ()
peelW-ren σS h (rseal Y) eq f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-ren σS h (rseal Y) eq f {V = $ κ₀} ()
peelW-ren σS h (rseal Y) eq f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-ren σS h (rseal Y) eq f {V = W₀ ⟨ c₀ ⟩} ()
peelW-ren σS h (rseal Y) eq f {V = M₀ ↑ c₀} ()
peelW-ren σS h (rseal Y) eq f {V = blame} ()
peelW-ren σS h (rtag Y) eq f {V = V ⟨ c ⟩} (is , r) =
  IsInjVarᴿ-rename h _ c is , f r
peelW-ren σS h (rtag Y) eq f {V = ` x₀} ()
peelW-ren σS h (rtag Y) eq f {V = ƛ M₀} ()
peelW-ren σS h (rtag Y) eq f {V = L₀ · M₀} ()
peelW-ren σS h (rtag Y) eq f {V = Λ M₀} ()
peelW-ren σS h (rtag Y) eq f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-ren σS h (rtag Y) eq f {V = $ κ₀} ()
peelW-ren σS h (rtag Y) eq f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-ren σS h (rtag Y) eq f {V = M₀ ↑ c₀} ()
peelW-ren σS h (rtag Y) eq f {V = M₀ ↓ c₀} ()
peelW-ren σS h (rtag Y) eq f {V = blame} ()

-- the parts of one right wrapper
peelW-pair : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR) {A : Set}
    {Q : Term Θ → Set} {V}
  → peelW ι W R (λ V₁ → A × Q V₁) V → A × peelW ι W R Q V
peelW-pair ι (rseal Y) R {V = V ↓ s} (is , a , q) = a , is , q
peelW-pair ι (rseal Y) R {V = ` x₀} ()
peelW-pair ι (rseal Y) R {V = ƛ M₀} ()
peelW-pair ι (rseal Y) R {V = L₀ · M₀} ()
peelW-pair ι (rseal Y) R {V = Λ M₀} ()
peelW-pair ι (rseal Y) R {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-pair ι (rseal Y) R {V = $ κ₀} ()
peelW-pair ι (rseal Y) R {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-pair ι (rseal Y) R {V = W₀ ⟨ c₀ ⟩} ()
peelW-pair ι (rseal Y) R {V = M₀ ↑ c₀} ()
peelW-pair ι (rseal Y) R {V = blame} ()
peelW-pair ι (rtag Y) R {V = V ⟨ c ⟩} (is , a , q) = a , is , q
peelW-pair ι (rtag Y) R {V = ` x₀} ()
peelW-pair ι (rtag Y) R {V = ƛ M₀} ()
peelW-pair ι (rtag Y) R {V = L₀ · M₀} ()
peelW-pair ι (rtag Y) R {V = Λ M₀} ()
peelW-pair ι (rtag Y) R {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-pair ι (rtag Y) R {V = $ κ₀} ()
peelW-pair ι (rtag Y) R {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-pair ι (rtag Y) R {V = M₀ ↑ c₀} ()
peelW-pair ι (rtag Y) R {V = M₀ ↓ c₀} ()
peelW-pair ι (rtag Y) R {V = blame} ()

peelW-⊥ : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR)
    {Q : Term Θ → Set} → (∀ {V} → Q V → ⊥) → ∀ {V} → peelW ι W R Q V → ⊥
peelW-⊥ ι (rseal Y) R f {V = V ↓ s} (is , q) = f q
peelW-⊥ ι (rseal Y) R f {V = ` x₀} ()
peelW-⊥ ι (rseal Y) R f {V = ƛ M₀} ()
peelW-⊥ ι (rseal Y) R f {V = L₀ · M₀} ()
peelW-⊥ ι (rseal Y) R f {V = Λ M₀} ()
peelW-⊥ ι (rseal Y) R f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-⊥ ι (rseal Y) R f {V = $ κ₀} ()
peelW-⊥ ι (rseal Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-⊥ ι (rseal Y) R f {V = W₀ ⟨ c₀ ⟩} ()
peelW-⊥ ι (rseal Y) R f {V = M₀ ↑ c₀} ()
peelW-⊥ ι (rseal Y) R f {V = blame} ()
peelW-⊥ ι (rtag Y) R f {V = V ⟨ c ⟩} (is , q) = f q
peelW-⊥ ι (rtag Y) R f {V = ` x₀} ()
peelW-⊥ ι (rtag Y) R f {V = ƛ M₀} ()
peelW-⊥ ι (rtag Y) R f {V = L₀ · M₀} ()
peelW-⊥ ι (rtag Y) R f {V = Λ M₀} ()
peelW-⊥ ι (rtag Y) R f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-⊥ ι (rtag Y) R f {V = $ κ₀} ()
peelW-⊥ ι (rtag Y) R f {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-⊥ ι (rtag Y) R f {V = M₀ ↑ c₀} ()
peelW-⊥ ι (rtag Y) R f {V = M₀ ↓ c₀} ()
peelW-⊥ ι (rtag Y) R f {V = blame} ()

-- a tag does not read its representation type
peelW-R : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (Y : TyVar ΘR) {R R′ : Ty ΘR}
    {Q : Term Θ → Set} {V}
  → peelW ι (rtag Y) R Q V → peelW ι (rtag Y) R′ Q V
peelW-R ι Y {V = V ⟨ c ⟩} r = r
peelW-R ι Y {V = ` x₀} ()
peelW-R ι Y {V = ƛ M₀} ()
peelW-R ι Y {V = L₀ · M₀} ()
peelW-R ι Y {V = Λ M₀} ()
peelW-R ι Y {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelW-R ι Y {V = $ κ₀} ()
peelW-R ι Y {V = L₀ ⊕[ op₀ ] M₀} ()
peelW-R ι Y {V = M₀ ↑ c₀} ()
peelW-R ι Y {V = M₀ ↓ c₀} ()
peelW-R ι Y {V = blame} ()

-- a right wrapper commutes with peeling left seals
peelSL-W→ : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR)
    (Xs : List (TyVar ΘL)) (c : Desc ΘL ΘR) {P : Term ΘL → Term Θ → Set}
    {V V′}
  → peelSL Xs c (λ V₁ → peelW ι W R (P V₁)) V V′
  → peelW ι W R (peelSL Xs c P V) V′
peelSL-W→ ι W R [] c r = r
peelSL-W→ ι W R (X ∷ Xs) c {V = V ↓ s} (is , r) =
  peelW-map ι W R (λ q → is , q) (peelSL-W→ ι W R Xs c r)
peelSL-W→ ι W R (X ∷ Xs) c {V = ` x₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = ƛ M₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = L₀ · M₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = Λ M₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = $ κ₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = L₀ ⊕[ op₀ ] M₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = W₀ ⟨ c₀ ⟩} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = M₀ ↑ c₀} ()
peelSL-W→ ι W R (X ∷ Xs) c {V = blame} ()

peelSL-W← : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (W : Wrap ΘR) (R : Ty ΘR)
    (Xs : List (TyVar ΘL)) (c : Desc ΘL ΘR) {P : Term ΘL → Term Θ → Set}
    {V V′}
  → peelW ι W R (peelSL Xs c P V) V′
  → peelSL Xs c (λ V₁ → peelW ι W R (P V₁)) V V′
peelSL-W← ι W R [] c r = r
peelSL-W← ι W R (X ∷ Xs) c {V = V ↓ s} r with peelW-pair ι W R r
peelSL-W← ι W R (X ∷ Xs) c {V = V ↓ s} r | is , q =
  is , peelSL-W← ι W R Xs c q
peelSL-W← ι W R (X ∷ Xs) c {V = ` x₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = ƛ M₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = L₀ · M₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = Λ M₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = L₀ ⦂∀ C₀ [ T₀ ]} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = $ κ₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = L₀ ⊕[ op₀ ] M₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = W₀ ⟨ c₀ ⟩} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = M₀ ↑ c₀} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)
peelSL-W← ι W R (X ∷ Xs) c {V = blame} r =
  ⊥-elim (peelW-⊥ ι W R (λ ()) r)

peelSR-map : ∀ {Θ} (ι : Θ ↪ᵗ ΘR) (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR)
    {P P′ : Term ΘL → Term Θ → Set}
  → (∀ {V V′} → P V V′ → P′ V V′)
  → ∀ {V V′} → peelSR ι Ys c P V V′ → peelSR ι Ys c P′ V V′
peelSR-map ι [] c f r = f r
peelSR-map ι (W ∷ Ys) c f r =
  peelW-map ι W (repR Ys c) (peelSR-map ι Ys c f) r

-- renaming the values, the seals and the descriptor
peelSL-ren : ∀ {ΘL′ ΘR′ Θ Θ′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    (σS : Θ ↪ᵗ Θ′) (Xs : List (TyVar ΘL)) (c : Desc ΘL ΘR)
    {P : Term ΘL → Term Θ → Set} {P′ : Term ΘL′ → Term Θ′ → Set}
  → (∀ {V V′} → P V V′ → P′ (renameᵗᵐ σL V) (renameᵗᵐ σS V′))
  → ∀ {V V′} → peelSL Xs c P V V′
  → peelSL (map (renameVar σL) Xs) (renameDesc σL σR c) P′
      (renameᵗᵐ σL V) (renameᵗᵐ σS V′)
peelSL-ren σL σR σS [] c f r = f r
peelSL-ren σL σR σS (X ∷ Xs) c f {V = V ↓ s} (is , r) =
  IsSeal-rename (toRenameᵗ σL) s (repL-rename σL σR Xs c) is ,
  peelSL-ren σL σR σS Xs c f r
peelSL-ren σL σR σS (X ∷ Xs) c f {V = ` x₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = ƛ M₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = L₀ · M₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = Λ M₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = L₀ ⦂∀ C₀ [ T₀ ]} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = $ κ₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = L₀ ⊕[ op₀ ] M₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = W₀ ⟨ c₀ ⟩} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = M₀ ↑ c₀} ()
peelSL-ren σL σR σS (X ∷ Xs) c f {V = blame} ()

peelSR-ren : ∀ {ΘL′ ΘR′ Θ Θ′} {ι : Θ ↪ᵗ ΘR} {ι′ : Θ′ ↪ᵗ ΘR′}
    (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′) (σS : Θ ↪ᵗ Θ′)
  → CohE ι ι′ σS σR
  → (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR)
    {P : Term ΘL → Term Θ → Set} {P′ : Term ΘL′ → Term Θ′ → Set}
  → (∀ {V V′} → P V V′ → P′ (renameᵗᵐ σL V) (renameᵗᵐ σS V′))
  → ∀ {V V′} → peelSR ι Ys c P V V′
  → peelSR ι′ (map (renameWrap σR) Ys) (renameDesc σL σR c) P′
      (renameᵗᵐ σL V) (renameᵗᵐ σS V′)
peelSR-ren σL σR σS h [] c f r = f r
peelSR-ren σL σR σS h (W ∷ Ys) c f r =
  peelW-ren σS h W (repR-rename σL σR Ys c)
    (peelSR-ren σL σR σS h Ys c f) r

-- the sealed descriptor's leaf, with its peeling made explicit
peelS-map : ∀ (s : SDesc ΘL ΘR) {ΘL′ ΘR′ Θ} {ι : Θ ↪ᵗ ΘR′}
    {τL : ΘL ↪ᵗ ΘL′} {τR : ΘR ↪ᵗ ΘR′} {P P′ : Term ΘL′ → Term Θ → Set}
  → (∀ {V V′} → P V V′ → P′ V V′)
  → ∀ {V V′}
  → peelSL (map (renameVar τL) (sealsL s)) (renameDesc τL τR (core s))
      (peelSR ι (map (renameWrap τR) (sealsR s))
        (renameDesc τL τR (core s)) P)
      V V′
  → peelSL (map (renameVar τL) (sealsL s)) (renameDesc τL τR (core s))
      (peelSR ι (map (renameWrap τR) (sealsR s))
        (renameDesc τL τR (core s)) P′)
      V V′
peelS-map (sdesc Xs Ys c) {ι = ι} {τL = τL} {τR = τR} f =
  peelSL-map (map (renameVar τL) Xs) (renameDesc τL τR c)
    (peelSR-map ι (map (renameWrap τR) Ys) (renameDesc τL τR c) f)

leafBelowS-≈ : ∀ d {n′ a b} (le₁ : n′ ≤′ a) (le₂ : n′ ≤′ b)
    (s : SDesc ΘL ΘR)
  → sem (leafBelowS d le₁ s) ≈ˡ sem (leafBelowS d le₂ s)
leafBelowS-≈ d le₁ le₂ s@(sdesc Xs Ys c) with leafBelow-≈ d le₁ le₂ c
leafBelowS-≈ d le₁ le₂ s@(sdesc Xs Ys c) | sem≈ to from =
  sem≈ (λ k w τL τR V V′ → peelS-map s (to k w τL τR _ _))
       (λ k w τL τR V V′ → peelS-map s (from k w τL τR _ _))

onlyLeafS-≈ : ∀ d {n′ a b} (le₁ : n′ ≤′ a) (le₂ : n′ ≤′ b)
    (c : SDesc ΘL ΘR)
  → sem (onlyLeafS d le₁ c) ≈ˡ sem (onlyLeafS d le₂ c)
onlyLeafS-≈ d le₁ le₂ s@(sdesc Xs Ys c) with onlyLeaf-≈ d le₁ le₂ Ys c
onlyLeafS-≈ d le₁ le₂ s@(sdesc Xs Ys c) | sem≈ to from =
  sem≈ (λ k w τL τR V V′ → peelS-map s (to k w τL τR _ _))
       (λ k w τL τR V V′ → peelS-map s (from k w τL τR _ _))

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
allPair-mono d n {A = A} {B = B} p e {δ} {Vl} {Vr} f e′ le c wf
    T₀ eqT B₀ eqB =
  ℰᵍ-≡
    (cong₂ (λ M C → M ⦂∀ C [ leftTyS c ])
      (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl))
      (substᵗ-cong A (exts-cong (λ X → sym (δl≡ (↑ᴵ-trans δ e′ e) X)))))
    (cong (λ M → M ⦂∀ B₀ [ T₀ ]) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extPairI-resp ≈ˡ-refl (≈ᴵ-sym (↑ᴵ-trans δ e′ e))) e″))
      (f (⊒-trans e′ e) le c wf T₀ eqT B₀
        (trans
          (substᵗ-cong B
            (exts-cong (λ Y → sym (δr≡ (↑ᴵ-trans δ e′ e) Y))))
          eqB)))

allOnly-mono : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr
  → allOnly d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnly-mono d n {A = A} p e {δ} {Vl} {Vr} f e′ le c oc =
  ℰᵍ-≡
    (cong₂ (λ M C → M ⦂∀ C [ leftTyS c ])
      (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl))
      (substᵗ-cong A (exts-cong (λ X → sym (δl≡ (↑ᴵ-trans δ e′ e) X)))))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp ≈ˡ-refl (≈ᴵ-sym (↑ᴵ-trans δ e′ e))) e″))
      (f (⊒-trans e′ e) le c oc))

allOnlyG-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : only Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr
  → allOnlyG d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allOnlyG-mono d zero p e f = f
allOnlyG-mono d (suc k) {A = A} p e {δ} {Vl} {Vr} f e′ le c oc =
  ℰᵍ-≡
    (cong₂ (λ M C → M ⦂∀ C [ leftTyS c ])
      (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl))
      (substᵗ-cong A (exts-cong (λ X → sym (δl≡ (↑ᴵ-trans δ e′ e) X)))))
    (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        Gᵇ≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp ≈ˡ-refl (≈ᴵ-sym (↑ᴵ-trans δ e′ e))) e″))
      (f (⊒-trans e′ e) le c oc))

allDead-mono : ∀ d n {Φ : Corr Δ Δ′} {A} (p : dead Φ ⊢ A ⊑ ★)
    {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr
  → allDead d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
allDead-mono d n {A = A} p e {δ} {Vl} {Vr} f e′ le c wf T₀ eqT =
  ℰᵍ-≡
    (cong₂ (λ M C → M ⦂∀ C [ leftTyS c ])
      (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl))
      (substᵗ-cong A (exts-cong (λ X → sym (δl≡ (↑ᴵ-trans δ e′ e) X)))))
    (cong (λ M → M ⦂∀ ★ [ T₀ ]) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Vr)))
    (ℰᵍ-map d _ _
      (λ le′ w″ e″ V V′ →
        𝒱≤-resp d (≤′-trans le′ le) p w″
          (↑ᴵ-resp (extOnlyI-resp ≈ˡ-refl (≈ᴵ-sym (↑ᴵ-trans δ e′ e))) e″))
      (f (⊒-trans e′ e) le c wf T₀ eqT))

starAll-mono : ∀ d n {w w′} (e : w′ ⊒ w) {Vl Vr}
  → starAll d n w Vl Vr
  → starAll d n w′ (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
starAll-mono d n e {Vl} {Vr = Wr ⟨ c ⟩} (inj , f) =
  IsInj∀-rename _ _ c inj ,
  λ e′ le c₀ wf T₀ eqT →
    ℰᵍ-≡
      (cong (λ M → M ⦂∀ ★ [ leftTyS c₀ ])
        (sym (renameᵗᵐ-∘ (ρL e′) (ρL e) Vl)))
      (cong (λ M → M ⦂∀ ★ [ T₀ ]) (sym (renameᵗᵐ-∘ (ρS e′) (ρS e) Wr)))
      (f (⊒-trans e′ e) le c₀ wf T₀ eqT)
starAll-mono d n e {Vr = ` x₀} ()
starAll-mono d n e {Vr = ƛ M₀} ()
starAll-mono d n e {Vr = L₀ · M₀} ()
starAll-mono d n e {Vr = Λ M₀} ()
starAll-mono d n e {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starAll-mono d n e {Vr = $ κ₀} ()
starAll-mono d n e {Vr = L₀ ⊕[ op₀ ] M₀} ()
starAll-mono d n e {Vr = M₀ ↑ c₀} ()
starAll-mono d n e {Vr = M₀ ↓ c₀} ()
starAll-mono d n e {Vr = blame} ()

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
funStar-mono d n p q e {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
funStar-mono d n p q e {Vr = $ κ₀} ()
funStar-mono d n p q e {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-mono d n p q e {Vr = M₀ ↑ c₀} ()
funStar-mono d n p q e {Vr = M₀ ↓ c₀} ()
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
allDeadStar-mono d n p e {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
allDeadStar-mono d n p e {Vr = $ κ₀} ()
allDeadStar-mono d n p e {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-mono d n p e {Vr = M₀ ↑ c₀} ()
allDeadStar-mono d n p e {Vr = M₀ ↓ c₀} ()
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
baseInj-mono ι σL σR {Vl = $ κ} {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = $ κ₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = L₀ ⊕[ op₀ ] M₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = M₀ ↑ c₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = M₀ ↓ c₀} ()
baseInj-mono ι σL σR {Vl = $ κ} {Vr = blame} ()
baseInj-mono ι σL σR {Vl = ` x₀} ()
baseInj-mono ι σL σR {Vl = ƛ M₀} ()
baseInj-mono ι σL σR {Vl = L₀ · M₀} ()
baseInj-mono ι σL σR {Vl = Λ M₀} ()
baseInj-mono ι σL σR {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
baseInj-mono ι σL σR {Vl = L₀ ⊕[ op₀ ] M₀} ()
baseInj-mono ι σL σR {Vl = W₀ ⟨ c₀ ⟩} ()
baseInj-mono ι σL σR {Vl = M₀ ↑ c₀} ()
baseInj-mono ι σL σR {Vl = M₀ ↓ c₀} ()
baseInj-mono ι σL σR {Vl = blame} ()

starFun-mono : ∀ d k {w w′} (e : w′ ⊒ w) {W Vr}
  → starFun d k w W Vr
  → starFun d k w′ (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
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
starFun-mono ≺ k e {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starFun-mono ≺ k e {Vr = $ κ₀} ()
starFun-mono ≺ k e {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-mono ≺ k e {Vr = M₀ ↑ c₀} ()
starFun-mono ≺ k e {Vr = M₀ ↓ c₀} ()
starFun-mono ≺ k e {Vr = blame} ()
starFun-mono ≻ k e {Vr = ` x₀} ()
starFun-mono ≻ k e {Vr = ƛ M₀} ()
starFun-mono ≻ k e {Vr = L₀ · M₀} ()
starFun-mono ≻ k e {Vr = Λ M₀} ()
starFun-mono ≻ k e {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starFun-mono ≻ k e {Vr = $ κ₀} ()
starFun-mono ≻ k e {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-mono ≻ k e {Vr = M₀ ↑ c₀} ()
starFun-mono ≻ k e {Vr = M₀ ↓ c₀} ()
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
Gᵇ-mono d (suc k) ∀★⊑★ e r = starAll-mono d k e r
Gᵇ-mono d (suc k) (∀⊑★ ns p) e r = allDeadStar-mono d k p e r
Gᵇ-mono d (suc k) ★⊑★ e ()
Gᵇ-mono d (suc k) ι⊑★ e ()
Gᵇ-mono d (suc k) (X⊑★ x) e ()
Gᵇ-mono d (suc k) bot⊑★ e ()

------------------------------------------------------------------------
-- Monotonicity: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-mono : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → GoodI δ → 𝒱 d n p w δ Vl Vr
    → 𝒱 d n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  𝒱-mono ≺ n ★⊑★ e {Vl = Vl} {Vr} g r = star-mono ≺ n e {Vl} {Vr} r
  𝒱-mono ≻ n ★⊑★ e g r = G-mono n ★⊑★ e g r
  𝒱-mono ≺ n ι⊑ι e g (κ , refl , refl) = κ , refl , refl
  𝒱-mono ≻ n ι⊑ι e g (κ , refl , refl) = κ , refl , refl
  𝒱-mono ≺ n (X⊑Y {X = X} x) e g r = leafRel-mono ≺ n e (g X) r
  𝒱-mono ≻ n (X⊑Y {X = X} x) e g r = leafRel-mono ≻ n e (g X) r
  𝒱-mono ≺ n (⇒⊑⇒ p q) e g r = funRel-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑⇒ p q) e g r = funRel-mono ≻ n p q e r
  𝒱-mono ≺ n (∀⊑∀ p) e g r = allPair-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑∀ p) e g r = allPair-mono ≻ n p e r
  𝒱-mono ≺ n (⇒⊑★ p q) e g r = funStar-mono ≺ n p q e r
  𝒱-mono ≻ n (⇒⊑★ p q) e g r = G-mono n (⇒⊑★ p q) e g r
  𝒱-mono ≺ n (ι⊑★ {ι = ι}) e g r = baseInj-mono ι (ρL e) (ρS e) r
  𝒱-mono ≻ n ι⊑★ e g r = G-mono n ι⊑★ e g r
  𝒱-mono ≺ n (X⊑★ {X = X} x) e g r = leafRel-mono ≺ n e (g X) r
  𝒱-mono ≻ n (X⊑★ {X = X} x) e g r = leafRel-mono ≻ n e (g X) r
  𝒱-mono ≺ n (∀⊑ {B = ★} Anv z p) e g (i , r) =
    injOf-rename p (ρS e) i , allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ＇ Y} Anv z p) e g r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = ‵ ι} Anv z p) e g r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = B ⇒ C} Anv z p) e g r = allOnly-mono ≺ n p e r
  𝒱-mono ≺ n (∀⊑ {B = `∀ B} Anv z p) e g r = allOnly-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ★} Anv z p) e g r = G-mono n (∀⊑ Anv z p) e g r
  𝒱-mono ≻ n (∀⊑ {B = ＇ Y} Anv z p) e g r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = ‵ ι} Anv z p) e g r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = B ⇒ C} Anv z p) e g r = allOnly-mono ≻ n p e r
  𝒱-mono ≻ n (∀⊑ {B = `∀ B} Anv z p) e g r = allOnly-mono ≻ n p e r
  𝒱-mono ≺ n ∀★⊑★ e g r = starAll-mono ≺ n e r
  𝒱-mono ≻ n ∀★⊑★ e g r = G-mono n ∀★⊑★ e g r
  𝒱-mono ≺ n (∀⊑★ ns p) e g r = allDeadStar-mono ≺ n p e r
  𝒱-mono ≻ n (∀⊑★ ns p) e g r = G-mono n (∀⊑★ ns p) e g r
  𝒱-mono ≺ n bot-elim e g ()
  𝒱-mono ≻ n bot-elim e g ()
  𝒱-mono ≺ n bot⊑★ e g ()
  𝒱-mono ≻ n bot⊑★ e g ()

  G-mono : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
      {w w′} (e : w′ ⊒ w) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → GoodI δ → G n p w δ Vl Vr
    → G n p w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  G-mono zero p e g r = r
  G-mono (suc k) ★⊑★ e {Vl = Vl} {Vr} g r =
    star-mono ≻ (suc k) e {Vl} {Vr} r
  G-mono (suc k) ι⊑ι e g (κ , refl , refl) = κ , refl , refl
  G-mono (suc k) (X⊑Y {X = X} x) e g r = leafRel-mono ≻ k e (g X) r
  G-mono (suc k) (⇒⊑⇒ p q) e g r = funRel-mono ≻ k p q e r
  G-mono (suc k) (∀⊑∀ p) e g r = allPair-mono ≻ k p e r
  G-mono (suc k) (⇒⊑★ p q) e g r = funStar-mono ≻ k p q e r
  G-mono (suc k) (ι⊑★ {ι = ι}) e g r = baseInj-mono ι (ρL e) (ρS e) r
  G-mono (suc k) (X⊑★ {X = X} x) e g r =
    leafRel-mono ≻ (suc k) e (g X) r
  G-mono (suc k) (∀⊑ {B = ★} Anv z p) e g (i , r) =
    injOf-rename p (ρS e) i , allOnlyG-mono ≻ (suc k) p e r
  G-mono (suc k) (∀⊑ {B = ＇ Y} Anv z p) e {Vl = Vl} {Vr} g r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} g r
  G-mono (suc k) (∀⊑ {B = ‵ ι} Anv z p) e {Vl = Vl} {Vr} g r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} g r
  G-mono (suc k) (∀⊑ {B = B ⇒ C} Anv z p) e {Vl = Vl} {Vr} g r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} g r
  G-mono (suc k) (∀⊑ {B = `∀ B} Anv z p) e {Vl = Vl} {Vr} g r =
    𝒱-mono ≻ k (∀⊑ Anv z p) e {Vl = Vl} {Vr} g r
  G-mono (suc k) ∀★⊑★ e g r = starAll-mono ≻ k e r
  G-mono (suc k) (∀⊑★ ns p) e g r = allDeadStar-mono ≻ k p e r
  G-mono (suc k) bot-elim e g ()
  G-mono (suc k) bot⊑★ e g ()

  leafRel-mono : ∀ d n {w w′} (e : w′ ⊒ w) {l : Leaf (ΔL w) (ΔR w)}
      {Vl Vr}
    → GoodLeaf l → leafRel d n w l Vl Vr
    → leafRel d n w′ (transportLeaf (ρL e) (ρR e) l)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  leafRel-mono d n e (good-syn {en = en}) r = entry-mono d n e en r
  leafRel-mono d n {w′ = w′} e {Vl = Vl} {Vr} (good-sem {R = R} mono down) r =
    subst₂ (λ a b → R n w′ a b (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr))
      (trans (∘↪-idʳ (ρL e)) (sym (∘↪-idˡ (ρL e))))
      (trans (∘↪-idʳ (ρR e)) (sym (∘↪-idˡ (ρR e))))
      (mono n _ id↪ᵗ id↪ᵗ e r)

  entry-mono : ∀ d n {w w′} (e : w′ ⊒ w) (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → entry d n w en Vl Vr
    → entry d n w′ (renameEntry (ρL e) (ρR e) en)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  entry-mono d n {w′ = w′} e (seals X Xs Ys c) {Vl = V ↓ s} {Vr} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) s (repL-rename (ρL e) (ρR e) Xs c) is ,
    subst (λ m → peelL d n w′ m (map (renameVar (ρL e)) Xs)
                   (map (renameWrap (ρR e)) Ys) (renameDesc (ρL e) (ρR e) c)
                   (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) Vr))
      (sym (modeOf-map d (renameWrap (ρR e)) Ys))
      (peelL-mono d n e (modeOf d Ys) Xs Ys c r)
  entry-mono d n e (seals X Xs Ys c) {Vl = ` x₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = ƛ M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = L₀ · M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = Λ M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = $ κ₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = W₀ ⟨ c₀ ⟩} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = M₀ ↑ c₀} ()
  entry-mono d n e (seals X Xs Ys c) {Vl = blame} ()

  peelL-mono : ∀ d n {w w′} (e : w′ ⊒ w) m Xs Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelL d n w m Xs Ys c Vl Vr
    → peelL d n w′ m (map (renameVar (ρL e)) Xs)
        (map (renameWrap (ρR e)) Ys) (renameDesc (ρL e) (ρR e) c)
        (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  peelL-mono d n e m [] Ys c r = peelR-mono d n e m Ys c r
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = V ↓ s} (is , r) =
    IsSeal-rename (toRenameᵗ (ρL e)) s (repL-rename (ρL e) (ρR e) Xs c) is ,
    peelL-mono d n e m Xs Ys c r
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = ` x₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = ƛ M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = L₀ · M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = Λ M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = $ κ₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = L₀ ⊕[ op₀ ] M₀} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = W₀ ⟨ c₀ ⟩} ()
  peelL-mono d n e m (X ∷ Xs) Ys c {Vl = M₀ ↑ c₀} ()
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
  contents-mono d (suc k) e later (desc p env envR) r =
    𝒱-resp d k p _ (envI-transport (ρL e) (ρR e) env envR)
      (𝒱-mono d k p e (good-envI {env = env} {envR = envR}) r)
  contents-mono d zero e guarded (desc p env envR) r = r
  contents-mono d (suc k) e guarded (desc p env envR) r =
    G-resp (suc k) p _ (envI-transport (ρL e) (ρR e) env envR)
      (G-mono (suc k) p e (good-envI {env = env} {envR = envR}) r)

  star-mono : ∀ d n {w w′} (e : w′ ⊒ w) {Vl Vr}
    → star d n w Vl Vr
    → star d n w′ (renameᵗᵐ (ρL e) Vl) (renameᵗᵐ (ρS e) Vr)
  star-mono d n e {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-mono d n e g r
  star-mono d n e {Vl = ` x₀} ()
  star-mono d n e {Vl = ƛ M₀} ()
  star-mono d n e {Vl = L₀ · M₀} ()
  star-mono d n e {Vl = Λ M₀} ()
  star-mono d n e {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  star-mono d n e {Vl = $ κ₀} ()
  star-mono d n e {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-mono d n e {Vl = M₀ ↑ c₀} ()
  star-mono d n e {Vl = M₀ ↓ c₀} ()
  star-mono d n e {Vl = blame} ()
  star-mono d n e {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ inst_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ gen_ c₀ h₀ ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-mono d n e {Vl = W₀ ⟨ bot-intro ⟩} ()

  starGround-mono : ∀ d n {w w′} (e : w′ ⊒ w) {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr
    → starGround d n w′ (renameGround (toRenameᵗ (ρL e)) g)
        (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr)
  starGround-mono d n {w} {w′} e (＇ X) {W} {Vr} r =
    subst (λ t → tagRel d n w′ t (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) Vr))
      (sym (tags≡ e X))
      (tagRel-mono d n e (tag w X) r)
  starGround-mono d n e (‵ ι) r = baseInj-mono ι (ρL e) (ρS e) r
  starGround-mono d zero e ★⇒★ r = r
  starGround-mono d (suc k) e ★⇒★ r = starFun-mono d k e r
  starGround-mono d zero e ∀★ r = r
  starGround-mono d (suc k) e ∀★ r = starAll-mono d k e r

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
  tagRel-mono d n e (just Y , en) {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
  tagRel-mono d n e (just Y , en) {Vr = $ κ₀} ()
  tagRel-mono d n e (just Y , en) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  tagRel-mono d n e (just Y , en) {Vr = M₀ ↑ c₀} ()
  tagRel-mono d n e (just Y , en) {Vr = M₀ ↓ c₀} ()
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
allPair-down d le p w f e le₁ c wf T₀ eqT B₀ eqB =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ r →
      𝒱≤-resp d (≤′-trans le′ le₁) p w″
        (↑ᴵ-resp (extPairI-resp (leafBelowS-≈ d le₂ le₁ c) ≈ᴵ-refl) e′)
        (𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″ r))
    (f e le₂ c wf T₀ eqT B₀ eqB)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnly-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A B}
    (p : only Φ ⊢ A ⊑ B) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnly d n p w δ Vl Vr → allOnly d n′ p w δ Vl Vr
allOnly-down d le p w f e le₁ c oc =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ r →
      𝒱≤-resp d (≤′-trans le′ le₁) p w″
        (↑ᴵ-resp (extOnlyI-resp (onlyLeafS-≈ d le₂ le₁ c) ≈ᴵ-refl) e′)
        (𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″ r))
    (f e le₂ c oc)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

allOnlyG-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : only Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allOnlyG d n p w δ Vl Vr → allOnlyG d n′ p w δ Vl Vr
allOnlyG-down d z≤n p w f = tt
allOnlyG-down d (s≤s le) p w f e le₁ c oc =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ r →
      Gᵇ≤-resp d (≤′-trans le′ le₁) p w″
        (↑ᴵ-resp (extOnlyI-resp
          (onlyLeafS-≈ d (∸1-≤′ le₂) (∸1-≤′ le₁) c) ≈ᴵ-refl) e′)
        (Gᵇ≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″ r))
    (f e le₂ c oc)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ (s≤s le))

allDead-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : dead Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → allDead d n p w δ Vl Vr → allDead d n′ p w δ Vl Vr
allDead-down d le p w f e le₁ c wf T₀ eqT =
  ℰᵍ-map d _ _
    (λ le′ w″ e′ V V′ →
      𝒱≤-cast d (≤′-trans le′ le₂) (≤′-trans le′ le₁) p w″)
    (f e le₂ c wf T₀ eqT)
  where le₂ = ≤′-trans le₁ (≤⇒≤′ le)

starAll-down : ∀ d {n n′} (le : n′ ≤ n) w {Vl Vr}
  → starAll d n w Vl Vr → starAll d n′ w Vl Vr
starAll-down d le w {Vr = Wr ⟨ c ⟩} (inj , f) =
  inj ,
  λ e le₁ c₀ wf T₀ eqT →
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        starAt-cast d (≤′-trans le′ (≤′-trans le₁ (≤⇒≤′ le)))
          (≤′-trans le′ le₁) w″)
      (f e (≤′-trans le₁ (≤⇒≤′ le)) c₀ wf T₀ eqT)
starAll-down d le w {Vr = ` x₀} ()
starAll-down d le w {Vr = ƛ M₀} ()
starAll-down d le w {Vr = L₀ · M₀} ()
starAll-down d le w {Vr = Λ M₀} ()
starAll-down d le w {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starAll-down d le w {Vr = $ κ₀} ()
starAll-down d le w {Vr = L₀ ⊕[ op₀ ] M₀} ()
starAll-down d le w {Vr = M₀ ↑ c₀} ()
starAll-down d le w {Vr = M₀ ↓ c₀} ()
starAll-down d le w {Vr = blame} ()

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
funStar-down d le p q w {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
funStar-down d le p q w {Vr = $ κ₀} ()
funStar-down d le p q w {Vr = L₀ ⊕[ op₀ ] M₀} ()
funStar-down d le p q w {Vr = M₀ ↑ c₀} ()
funStar-down d le p q w {Vr = M₀ ↓ c₀} ()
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
allDeadStar-down d le p w {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
allDeadStar-down d le p w {Vr = $ κ₀} ()
allDeadStar-down d le p w {Vr = L₀ ⊕[ op₀ ] M₀} ()
allDeadStar-down d le p w {Vr = M₀ ↑ c₀} ()
allDeadStar-down d le p w {Vr = M₀ ↓ c₀} ()
allDeadStar-down d le p w {Vr = blame} ()

starFun-down : ∀ d {k k′} (le : k′ ≤ k) w {W Vr}
  → starFun d k w W Vr → starFun d k′ w W Vr
starFun-down ≺ le w {Vr = Wr ⟨ c ⟩} (inj , r) =
  inj , funRel-down ≺ le ★⊑★ ★⊑★ w r
starFun-down ≻ le w {Vr = Wr ⟨ c ⟩} (inj , r) =
  inj , funRel-down ≻ le ★⊑★ ★⊑★ w r
starFun-down ≺ le w {Vr = ` x₀} ()
starFun-down ≺ le w {Vr = ƛ M₀} ()
starFun-down ≺ le w {Vr = L₀ · M₀} ()
starFun-down ≺ le w {Vr = Λ M₀} ()
starFun-down ≺ le w {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starFun-down ≺ le w {Vr = $ κ₀} ()
starFun-down ≺ le w {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-down ≺ le w {Vr = M₀ ↑ c₀} ()
starFun-down ≺ le w {Vr = M₀ ↓ c₀} ()
starFun-down ≺ le w {Vr = blame} ()
starFun-down ≻ le w {Vr = ` x₀} ()
starFun-down ≻ le w {Vr = ƛ M₀} ()
starFun-down ≻ le w {Vr = L₀ · M₀} ()
starFun-down ≻ le w {Vr = Λ M₀} ()
starFun-down ≻ le w {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
starFun-down ≻ le w {Vr = $ κ₀} ()
starFun-down ≻ le w {Vr = L₀ ⊕[ op₀ ] M₀} ()
starFun-down ≻ le w {Vr = M₀ ↑ c₀} ()
starFun-down ≻ le w {Vr = M₀ ↓ c₀} ()
starFun-down ≻ le w {Vr = blame} ()

Gᵇ-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A}
    (p : Φ ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Gᵇ d n p w δ Vl Vr → Gᵇ d n′ p w δ Vl Vr
Gᵇ-down d z≤n p w r = tt
Gᵇ-down d (s≤s le) (⇒⊑★ p q) w r = funStar-down d le p q w r
Gᵇ-down d (s≤s le) (∀⊑ Anv z p) w (i , r) =
  i , allOnlyG-down d (s≤s le) p w r
Gᵇ-down d (s≤s le) ∀★⊑★ w r = starAll-down d le w r
Gᵇ-down d (s≤s le) (∀⊑★ ns p) w r = allDeadStar-down d le p w r
Gᵇ-down d (s≤s le) ★⊑★ w ()
Gᵇ-down d (s≤s le) ι⊑★ w ()
Gᵇ-down d (s≤s le) (X⊑★ x) w ()
Gᵇ-down d (s≤s le) bot⊑★ w ()

------------------------------------------------------------------------
-- Downward closure: induction on the stage and the left term
------------------------------------------------------------------------

mutual
  𝒱-down : ∀ d {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → GoodI δ → 𝒱 d n p w δ Vl Vr → 𝒱 d n′ p w δ Vl Vr
  𝒱-down ≺ le ★⊑★ w {Vl = Vl} {Vr} g r = star-down ≺ le w {Vl} {Vr} r
  𝒱-down ≻ le ★⊑★ w g r = G-down le ★⊑★ w g r
  𝒱-down ≺ le ι⊑ι w g r = r
  𝒱-down ≻ le ι⊑ι w g r = r
  𝒱-down ≺ le (X⊑Y {X = X} x) w g r = leafRel-down ≺ le w (g X) r
  𝒱-down ≻ le (X⊑Y {X = X} x) w g r = leafRel-down ≻ le w (g X) r
  𝒱-down ≺ le (⇒⊑⇒ p q) w g r = funRel-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑⇒ p q) w g r = funRel-down ≻ le p q w r
  𝒱-down ≺ le (∀⊑∀ p) w g r = allPair-down ≺ le p w r
  𝒱-down ≻ le (∀⊑∀ p) w g r = allPair-down ≻ le p w r
  𝒱-down ≺ le (⇒⊑★ p q) w g r = funStar-down ≺ le p q w r
  𝒱-down ≻ le (⇒⊑★ p q) w g r = G-down le (⇒⊑★ p q) w g r
  𝒱-down ≺ le ι⊑★ w g r = r
  𝒱-down ≻ le ι⊑★ w g r = G-down le ι⊑★ w g r
  𝒱-down ≺ le (X⊑★ {X = X} x) w g r = leafRel-down ≺ le w (g X) r
  𝒱-down ≻ le (X⊑★ {X = X} x) w g r = leafRel-down ≻ le w (g X) r
  𝒱-down ≺ le (∀⊑ {B = ★} Anv z p) w g (i , r) =
    i , allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ＇ Y} Anv z p) w g r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = ‵ ι} Anv z p) w g r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = B ⇒ C} Anv z p) w g r = allOnly-down ≺ le p w r
  𝒱-down ≺ le (∀⊑ {B = `∀ B} Anv z p) w g r = allOnly-down ≺ le p w r
  𝒱-down ≻ le (∀⊑ {B = ★} Anv z p) w g r = G-down le (∀⊑ Anv z p) w g r
  𝒱-down ≻ le (∀⊑ {B = ＇ Y} Anv z p) w g r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = ‵ ι} Anv z p) w g r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = B ⇒ C} Anv z p) w g r = allOnly-down ≻ le p w r
  𝒱-down ≻ le (∀⊑ {B = `∀ B} Anv z p) w g r = allOnly-down ≻ le p w r
  𝒱-down ≺ le ∀★⊑★ w g r = starAll-down ≺ le w r
  𝒱-down ≻ le ∀★⊑★ w g r = G-down le ∀★⊑★ w g r
  𝒱-down ≺ le (∀⊑★ ns p) w g r = allDeadStar-down ≺ le p w r
  𝒱-down ≻ le (∀⊑★ ns p) w g r = G-down le (∀⊑★ ns p) w g r
  𝒱-down ≺ le bot-elim w g ()
  𝒱-down ≻ le bot-elim w g ()
  𝒱-down ≺ le bot⊑★ w g ()
  𝒱-down ≻ le bot⊑★ w g ()

  G-down : ∀ {n n′} (le : n′ ≤ n) {Φ : Corr Δ Δ′} {A A′}
      (p : Φ ⊢ A ⊑ A′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
    → GoodI δ → G n p w δ Vl Vr → G n′ p w δ Vl Vr
  G-down z≤n p w g r = tt
  G-down (s≤s le) ★⊑★ w {Vl = Vl} {Vr} g r =
    star-down ≻ (s≤s le) w {Vl} {Vr} r
  G-down (s≤s le) ι⊑ι w g r = r
  G-down (s≤s le) (X⊑Y {X = X} x) w g r = leafRel-down ≻ le w (g X) r
  G-down (s≤s le) (⇒⊑⇒ p q) w g r = funRel-down ≻ le p q w r
  G-down (s≤s le) (∀⊑∀ p) w g r = allPair-down ≻ le p w r
  G-down (s≤s le) (⇒⊑★ p q) w g r = funStar-down ≻ le p q w r
  G-down (s≤s le) ι⊑★ w g r = r
  G-down (s≤s le) (X⊑★ {X = X} x) w g r =
    leafRel-down ≻ (s≤s le) w (g X) r
  G-down (s≤s le) (∀⊑ {B = ★} Anv z p) w g (i , r) =
    i , allOnlyG-down ≻ (s≤s le) p w r
  G-down (s≤s le) (∀⊑ {B = ＇ Y} Anv z p) w {Vl = Vl} {Vr} g r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} g r
  G-down (s≤s le) (∀⊑ {B = ‵ ι} Anv z p) w {Vl = Vl} {Vr} g r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} g r
  G-down (s≤s le) (∀⊑ {B = B ⇒ C} Anv z p) w {Vl = Vl} {Vr} g r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} g r
  G-down (s≤s le) (∀⊑ {B = `∀ B} Anv z p) w {Vl = Vl} {Vr} g r =
    𝒱-down ≻ le (∀⊑ Anv z p) w {Vl = Vl} {Vr} g r
  G-down (s≤s le) ∀★⊑★ w g r = starAll-down ≻ le w r
  G-down (s≤s le) (∀⊑★ ns p) w g r = allDeadStar-down ≻ le p w r
  G-down (s≤s le) bot-elim w g ()
  G-down (s≤s le) bot⊑★ w g ()

  leafRel-down : ∀ d {n n′} (le : n′ ≤ n) w {l : Leaf (ΔL w) (ΔR w)}
      {Vl Vr}
    → GoodLeaf l → leafRel d n w l Vl Vr → leafRel d n′ w l Vl Vr
  leafRel-down d le w (good-syn {en = en}) r = entry-down d le w en r
  leafRel-down d le w (good-sem mono down) r = down le w id↪ᵗ id↪ᵗ r

  entry-down : ∀ d {n n′} (le : n′ ≤ n) w (en : Entry (ΔL w) (ΔR w))
      {Vl Vr}
    → entry d n w en Vl Vr → entry d n′ w en Vl Vr
  entry-down d le w (seals X Xs Ys c) {Vl = V ↓ s} (is , r) =
    is , peelL-down d le w (modeOf d Ys) Xs Ys c r
  entry-down d le w (seals X Xs Ys c) {Vl = ` x₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = ƛ M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = L₀ · M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = Λ M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  entry-down d le w (seals X Xs Ys c) {Vl = $ κ₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = L₀ ⊕[ op₀ ] M₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = W₀ ⟨ c₀ ⟩} ()
  entry-down d le w (seals X Xs Ys c) {Vl = M₀ ↑ c₀} ()
  entry-down d le w (seals X Xs Ys c) {Vl = blame} ()

  peelL-down : ∀ d {n n′} (le : n′ ≤ n) w m Xs Ys
      (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
    → peelL d n w m Xs Ys c Vl Vr → peelL d n′ w m Xs Ys c Vl Vr
  peelL-down d le w m [] Ys c r = peelR-down d le w m Ys c r
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = V ↓ s} (is , r) =
    is , peelL-down d le w m Xs Ys c r
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = ` x₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = ƛ M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = L₀ · M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = Λ M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = $ κ₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = L₀ ⊕[ op₀ ] M₀} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = W₀ ⟨ c₀ ⟩} ()
  peelL-down d le w m (X ∷ Xs) Ys c {Vl = M₀ ↑ c₀} ()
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
  contents-down d (s≤s le) w later (desc p env envR) r =
    𝒱-down d le p w (good-envI {env = env} {envR = envR}) r
  contents-down d (z≤n {zero}) w guarded (desc p env envR) r = r
  contents-down d (z≤n {suc k}) w guarded (desc p env envR) r = tt
  contents-down d (s≤s le) w guarded (desc p env envR) r =
    G-down (s≤s le) p w (good-envI {env = env} {envR = envR}) r

  star-down : ∀ d {n n′} (le : n′ ≤ n) w {Vl Vr}
    → star d n w Vl Vr → star d n′ w Vl Vr
  star-down d le w {Vl = W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩} r =
    starGround-down d le w g r
  star-down d le w {Vl = ` x₀} ()
  star-down d le w {Vl = ƛ M₀} ()
  star-down d le w {Vl = L₀ · M₀} ()
  star-down d le w {Vl = Λ M₀} ()
  star-down d le w {Vl = L₀ ⦂∀ C₀ [ T₀ ]} ()
  star-down d le w {Vl = $ κ₀} ()
  star-down d le w {Vl = L₀ ⊕[ op₀ ] M₀} ()
  star-down d le w {Vl = M₀ ↑ c₀} ()
  star-down d le w {Vl = M₀ ↓ c₀} ()
  star-down d le w {Vl = blame} ()
  star-down d le w {Vl = W₀ ⟨ id a₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ c₀ ↦ d₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ∀ᶜ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ ？ c₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ inst_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ gen_ c₀ h₀ ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-elim ⟩} ()
  star-down d le w {Vl = W₀ ⟨ bot-intro ⟩} ()

  starGround-down : ∀ d {n n′} (le : n′ ≤ n) w {G} (g : Ground G) {W Vr}
    → starGround d n w g W Vr → starGround d n′ w g W Vr
  starGround-down d le w (＇ X) r = tagRel-down d le w (tag w X) r
  starGround-down d le w (‵ ι) r = r
  starGround-down d z≤n w ★⇒★ r = tt
  starGround-down d (s≤s le) w ★⇒★ r = starFun-down d le w r
  starGround-down d z≤n w ∀★ r = tt
  starGround-down d (s≤s le) w ∀★ r = starAll-down d le w r

  tagRel-down : ∀ d {n n′} (le : n′ ≤ n) w (t : Tag (ΔL w) (ΔR w)) {W Vr}
    → tagRel d n w t W Vr → tagRel d n′ w t W Vr
  tagRel-down d le w (just Y , en) {Vr = Wr ⟨ c ⟩} (inj , r) =
    inj , entry-down d le w en r
  tagRel-down d le w (just Y , en) {Vr = ` x₀} ()
  tagRel-down d le w (just Y , en) {Vr = ƛ M₀} ()
  tagRel-down d le w (just Y , en) {Vr = L₀ · M₀} ()
  tagRel-down d le w (just Y , en) {Vr = Λ M₀} ()
  tagRel-down d le w (just Y , en) {Vr = L₀ ⦂∀ C₀ [ T₀ ]} ()
  tagRel-down d le w (just Y , en) {Vr = $ κ₀} ()
  tagRel-down d le w (just Y , en) {Vr = L₀ ⊕[ op₀ ] M₀} ()
  tagRel-down d le w (just Y , en) {Vr = M₀ ↑ c₀} ()
  tagRel-down d le w (just Y , en) {Vr = M₀ ↓ c₀} ()
  tagRel-down d le w (just Y , en) {Vr = blame} ()
  tagRel-down d le w (nothing , en) r = entry-down d le w en r

------------------------------------------------------------------------
-- The leaves the relation builds are good
------------------------------------------------------------------------

descBelow-mono : ∀ d {m n} (lt : suc m ≤′ n) {w w′} (e : w′ ⊒ w)
    (c : Desc (ΔL w) (ΔR w)) {V V′}
  → descBelow d lt w c V V′
  → descBelow d lt w′ (renameDesc (ρL e) (ρR e) c)
      (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′)
descBelow-mono d {m} lt e (desc p env envR) r =
  𝒱→𝒱< d lt p _
    (𝒱-resp d m p _ (envI-transport (ρL e) (ρR e) env envR)
      (𝒱-mono d m p e (good-envI {env = env} {envR = envR}) (𝒱<→𝒱 d lt p _ r)))

descBelow-down : ∀ d {m n m′ n′} (lt : suc m ≤′ n) (lt′ : suc m′ ≤′ n′)
  → m′ ≤ m → ∀ w (c : Desc (ΔL w) (ΔR w)) {V V′}
  → descBelow d lt w c V V′ → descBelow d lt′ w c V V′
descBelow-down d lt lt′ le w (desc p env envR) r =
  𝒱→𝒱< d lt′ p w
    (𝒱-down d le p w (good-envI {env = env} {envR = envR})
      (𝒱<→𝒱 d lt p w r))

leafBelow-mono : ∀ d {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → MonoΩ (leafBelow d le c)
leafBelow-mono d {n′} le c k w τL τR {w′} e {V} {V′} r with suc k ≤? n′
... | yes lt =
  subst (λ c′ → descBelow d (≤′-trans (≤⇒≤′ lt) le) w′ c′
                  (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′))
    (renameDesc-∘ (ρL e) τL (ρR e) τR c)
    (descBelow-mono d _ e (renameDesc τL τR c) r)
... | no _ = r

leafBelow-down : ∀ d {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → DownΩ (leafBelow d le c)
leafBelow-down d {n′} le c {k} {k′} k′≤k w τL τR r
    with suc k ≤? n′ | suc k′ ≤? n′
... | yes lt | yes lt′ =
  descBelow-down d _ _ k′≤k w (renameDesc τL τR c) r
... | yes lt | no ¬lt′ = ⊥-elim (¬lt′ (≤-trans (s≤s k′≤k) lt))
... | no _ | _ = ⊥-elim r

descG-mono : ∀ {m n} (le : m ≤′ n) {w w′} (e : w′ ⊒ w)
    (c : Desc (ΔL w) (ΔR w)) {V V′}
  → descG le w c V V′
  → descG le w′ (renameDesc (ρL e) (ρR e) c)
      (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′)
descG-mono {m} le e (desc p env envR) r =
  G→G≤ le p _
    (G-resp m p _ (envI-transport (ρL e) (ρR e) env envR)
      (G-mono m p e (good-envI {env = env} {envR = envR}) (G≤→G le p _ r)))

descG-down : ∀ {m n m′ n′} (le : m ≤′ n) (le′ : m′ ≤′ n′)
  → m′ ≤ m → ∀ w (c : Desc (ΔL w) (ΔR w)) {V V′}
  → descG le w c V V′ → descG le′ w c V V′
descG-down le le′ m′≤m w (desc p env envR) r =
  G→G≤ le′ p w
    (G-down m′≤m p w (good-envI {env = env} {envR = envR})
      (G≤→G le p w r))

leafG-mono : ∀ {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → MonoΩ (leafG le c)
leafG-mono {n′ = n′} le c k w τL τR {w′} e {V} {V′} r with k ≤? n′
... | yes k≤n′ =
  subst (λ c′ → descG (≤′-trans (≤⇒≤′ k≤n′) le) w′ c′
                  (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′))
    (renameDesc-∘ (ρL e) τL (ρR e) τR c)
    (descG-mono _ e (renameDesc τL τR c) r)
... | no _ = r

leafG-down : ∀ {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → DownΩ (leafG le c)
leafG-down {n′ = n′} le c {k} {k′} k′≤k w τL τR r with k ≤? n′ | k′ ≤? n′
... | yes k≤n′ | yes k′≤n′ =
  descG-down _ _ k′≤k w (renameDesc τL τR c) r
... | yes k≤n′ | no ¬k′≤n′ = ⊥-elim (¬k′≤n′ (≤-trans k′≤k k≤n′))
... | no _ | _ = ⊥-elim r

leafBelow-good : ∀ d {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → GoodLeaf (sem (leafBelow d le c))
leafBelow-good d le c =
  good-sem (leafBelow-mono d le c) (leafBelow-down d le c)

leafG-good : ∀ {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR)
  → GoodLeaf (sem (leafG le c))
leafG-good le c = good-sem (leafG-mono le c) (leafG-down le c)


leafBelowS-mono : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → MonoΩ (leafBelowS d le c)
leafBelowS-mono d le (sdesc Xs Ys c) k w τL τR {w′} e {V} {V′} r =
  subst₂ (λ Xs′ c′ →
           peelSL Xs′ c′
             (peelSR (ιʷ w′) (map (renameWrap (ρR e ∘↪ τR)) Ys)
               (renameDesc (ρL e ∘↪ τL) (ρR e ∘↪ τR) c)
               (leafBelow d le c k w′ (ρL e ∘↪ τL) (ρR e ∘↪ τR)))
             (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′))
    (map-renameVar-∘ (ρL e) τL Xs)
    (renameDesc-∘ (ρL e) τL (ρR e) τR c)
    (peelSL-ren (ρL e) (ρR e) (ρS e) (map (renameVar τL) Xs)
      (renameDesc τL τR c)
      (λ {W} {W′} r′ →
        subst₂ (λ Ys′ c′ →
                 peelSR (ιʷ w′) Ys′ c′
                   (leafBelow d le c k w′ (ρL e ∘↪ τL) (ρR e ∘↪ τR))
                   (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) W′))
          (map-renameWrap-∘ (ρR e) τR Ys)
          (renameDesc-∘ (ρL e) τL (ρR e) τR c)
          (peelSR-ren (ρL e) (ρR e) (ρS e) (coh e) (map (renameWrap τR) Ys)
            (renameDesc τL τR c)
            (λ r″ → leafBelow-mono d le c k w τL τR e r″) r′))
      r)

leafBelowS-down : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → DownΩ (leafBelowS d le c)
leafBelowS-down d le c k′≤k w τL τR r =
  peelS-map c (leafBelow-down d le (core c) k′≤k w τL τR) r

leafBelowS-good : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → GoodLeaf (sem (leafBelowS d le c))
leafBelowS-good d le c =
  good-sem (leafBelowS-mono d le c) (leafBelowS-down d le c)

laterΩ-mono : ∀ {R : RelΩ ΘL ΘR} → MonoΩ R → MonoΩ (laterΩ R)
laterΩ-mono m zero w τL τR e r = r
laterΩ-mono m (suc k) w τL τR e r = m k w τL τR e r

laterΩ-down : ∀ {R : RelΩ ΘL ΘR} → DownΩ R → DownΩ (laterΩ R)
laterΩ-down dn {k} {zero} k′≤k w τL τR r = tt
laterΩ-down dn {suc k} {suc k′} (s≤s k′≤k) w τL τR r = dn k′≤k w τL τR r

onlyLeaf-mono : ∀ d {n′ n} (le : n′ ≤′ n) (Ys : List (Wrap ΘR))
    (c : Desc ΘL ΘR)
  → MonoΩ (onlyLeaf d le Ys c)
onlyLeaf-mono ≺ le Ys c = leafBelow-mono ≺ le c
onlyLeaf-mono ≻ le [] c = leafG-mono le c
onlyLeaf-mono ≻ le (W ∷ Ys) c = laterΩ-mono (leafBelow-mono ≻ le c)

onlyLeaf-down : ∀ d {n′ n} (le : n′ ≤′ n) (Ys : List (Wrap ΘR))
    (c : Desc ΘL ΘR)
  → DownΩ (onlyLeaf d le Ys c)
onlyLeaf-down ≺ le Ys c = leafBelow-down ≺ le c
onlyLeaf-down ≻ le [] c = leafG-down le c
onlyLeaf-down ≻ le (W ∷ Ys) c = laterΩ-down (leafBelow-down ≻ le c)

onlyLeaf-good : ∀ d {n′ n} (le : n′ ≤′ n) (Ys : List (Wrap ΘR))
    (c : Desc ΘL ΘR)
  → GoodLeaf (sem (onlyLeaf d le Ys c))
onlyLeaf-good d le Ys c =
  good-sem (onlyLeaf-mono d le Ys c) (onlyLeaf-down d le Ys c)

onlyLeafS-mono : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → MonoΩ (onlyLeafS d le c)
onlyLeafS-mono d le (sdesc Xs Ys c) k w τL τR {w′} e {V} {V′} r =
  subst₂ (λ Xs′ c′ →
           peelSL Xs′ c′
             (peelSR (ιʷ w′) (map (renameWrap (ρR e ∘↪ τR)) Ys)
               (renameDesc (ρL e ∘↪ τL) (ρR e ∘↪ τR) c)
               (onlyLeaf d le Ys c k w′ (ρL e ∘↪ τL) (ρR e ∘↪ τR)))
             (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′))
    (map-renameVar-∘ (ρL e) τL Xs)
    (renameDesc-∘ (ρL e) τL (ρR e) τR c)
    (peelSL-ren (ρL e) (ρR e) (ρS e) (map (renameVar τL) Xs)
      (renameDesc τL τR c)
      (λ {W} {W′} r′ →
        subst₂ (λ Ys′ c′ →
                 peelSR (ιʷ w′) Ys′ c′
                   (onlyLeaf d le Ys c k w′ (ρL e ∘↪ τL) (ρR e ∘↪ τR))
                   (renameᵗᵐ (ρL e) W) (renameᵗᵐ (ρS e) W′))
          (map-renameWrap-∘ (ρR e) τR Ys)
          (renameDesc-∘ (ρL e) τL (ρR e) τR c)
          (peelSR-ren (ρL e) (ρR e) (ρS e) (coh e) (map (renameWrap τR) Ys)
            (renameDesc τL τR c)
            (λ r″ → onlyLeaf-mono d le Ys c k w τL τR e r″) r′))
      r)

onlyLeafS-down : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → DownΩ (onlyLeafS d le c)
onlyLeafS-down d le c k′≤k w τL τR r =
  peelS-map c (onlyLeaf-down d le (sealsR c) (core c) k′≤k w τL τR) r

onlyLeafS-good : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR)
  → GoodLeaf (sem (onlyLeafS d le c))
onlyLeafS-good d le c =
  good-sem (onlyLeafS-mono d le c) (onlyLeafS-down d le c)

⊤Ω-good : GoodLeaf (sem (⊤Ω {ΘL} {ΘR}))
⊤Ω-good = good-sem (λ k w τL τR e r → r) (λ le w τL τR r → r)

------------------------------------------------------------------------
-- Good interpretations stay good
------------------------------------------------------------------------

GoodLeaf-transport : ∀ {ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′)
    {l : Leaf ΘL ΘR}
  → GoodLeaf l → GoodLeaf (transportLeaf σL σR l)
GoodLeaf-transport σL σR good-syn = good-syn
GoodLeaf-transport σL σR (good-sem {R = R} mono down) =
  good-sem
    (λ k w τL τR {w′} e {V} {V′} r →
      subst₂ (λ a b → R k w′ a b (renameᵗᵐ (ρL e) V) (renameᵗᵐ (ρS e) V′))
        (sym (∘↪-assoc (ρL e) τL σL)) (sym (∘↪-assoc (ρR e) τR σR))
        (mono k w (τL ∘↪ σL) (τR ∘↪ σR) e r))
    (λ le w τL τR r → down le w (τL ∘↪ σL) (τR ∘↪ σR) r)

GoodI-↑ : ∀ {w w′ : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → GoodI δ → (e : w′ ⊒ w) → GoodI (δ ↑ᴵ e)
GoodI-↑ g e X = GoodLeaf-transport (ρL e) (ρR e) (g X)

GoodI-extPairI : ∀ {T T′} {l : Leaf ΘL ΘR} {δ : Interp Δ Δ′ ΘL ΘR}
  → GoodLeaf l → GoodI δ → GoodI (extPairI T T′ l δ)
GoodI-extPairI gl g Fin.zero = gl
GoodI-extPairI gl g (Fin.suc X) = g X

GoodI-extOnlyI : ∀ {T} {l : Leaf ΘL ΘR} {δ : Interp Δ Δ′ ΘL ΘR}
  → GoodLeaf l → GoodI δ → GoodI (extOnlyI T l δ)
GoodI-extOnlyI gl g Fin.zero = gl
GoodI-extOnlyI gl g (Fin.suc X) = g X

GoodI-extDeadI : ∀ {T} {δ : Interp Δ Δ′ ΘL ΘR}
  → GoodI δ → GoodI (extDeadI T δ)
GoodI-extDeadI g Fin.zero = ⊤Ω-good
GoodI-extDeadI g (Fin.suc X) = g X
