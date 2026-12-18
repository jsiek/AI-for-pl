module proof.LR.TyAppReveal where

-- File Charter:
--   * The type application's reveal (notes/step2-design.md, F1 and the
--     Local choice on the type application's reveal): the instance of
--     `proof.LR.RevealSubst` at `singleˢ q` (`•⊑•`) and at `singleOˢ q`
--     (`•⊑`), under the type argument's new names.
--   * The new names: the right store binds the right type argument, and
--     the new left name's entry is the premise q's descriptor over the
--     fundamental lemma's entries, moved to the new world (`Env`); it is
--     well formed because those entries are right-sealed by their
--     partners (`FundI`).
--   * The allocations: on both sides (`νPair`), or on the left only
--     (`νOnly≺`, `νOnly≻`), arriving at the world with the new names.
--   * `tyAppPair` and `tyAppOnly`: values related at `∀⊑∀ p` (at
--     `∀⊑ a z p`), instantiated at the premise's types, are related at
--     r.  The bodies' reveals are generated reveals at any spot, so the
--     compatibility lemmas only rename the programs' coercions
--     (`ν-ren`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; pred; _<_; s≤s; z≤n; _≤′_;
  ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import Data.Vec using (Vec; lookup; tabulate)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst₂)

open import Types
open import Consistency using (Env∼; _↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
  renameEnv∼-preserves) renaming (keep to keepᵗ)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import proof.TermRename using (_≈ᶜ_; νPacked; renameᵗᵐ-id)
open import Coercion
open import TyStore using (Z∋)
open import CastTerms using (Term; Value; `_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•;
  $; _⊕[_]_; _⟨_⟩; blame)
open import Reduction using (bind; ν-step; ↠-refl; ↠-step)
open import proof.LR.Steps using (none; more)
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.Precision
open import proof.LR.PrecisionSubst using (singleˢ; singleOˢ; substᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (step1; coh-step; ∘↪-idˡ; ⊒-refl;
  renameTy-∘; entryTy-rename; leftTy-rename; rightTy-rename)
open import proof.LR.InterpProps
open import proof.LR.Monotone using (𝒱≤-cast; 𝒱-down)
open import proof.LR.Expression using (ℰ-anti-≺; ℰ-anti-≻; ℰᵍ-bind₂)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★; 𝒱≻★-G;
  envI-↑)
open import proof.LR.Semantic using (FundI; entL; rsealP; noOrphan)
import proof.LR.Semantic as Sem
open import proof.LR.ConvSyntax using (Spot; spotᵐ; spot‼; rev; sealᶜ;
  renₛ; sealₛ; 〖〗-rename; ⟨⟩-pk; replaceTy-self; replaceTy-other)
open import proof.LR.ConvBase using (sealedL; sealedR; onlyStage; ℰ-zero;
  ℰ-≡)
open import proof.LR.ConvLemma using (m-pair; m-left; RId; PreM;
  PreM-just; PreM-nothing; PreM-↑; PreB; pre≡; _,ᵖ_; _↑ˢ_; coh-ty)
open import proof.LR.RevealSubst

private
  variable
    Δ Δ′ Θ Θ′ : TyCtx

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

lookup-tab : ∀ {A : Set} {k} (f : TyVar k → A) (i : TyVar k)
  → lookup (tabulate f) i ≡ f i
lookup-tab f zero = refl
lookup-tab f (suc i) = lookup-tab (λ j → f (suc j)) i

-- a type read at variables is the renamed type
var-ty : ∀ (ρ : Δ ⇒ʳ Δ′) {σ : Δ ⇒ˢ Δ′} → (∀ X → σ X ≡ ＇ ρ X)
  → (A : Ty Δ) → substᵗ σ A ≡ renameᵗ ρ A
var-ty ρ h A = trans (substᵗ-cong A h) (subst-varᵗ ρ A)

-- and renamed once more
var-ty∘ : ∀ (π : Θ ↪ᵗ Θ′) (η : Δ ↪ᵗ Θ) {σ : Δ ⇒ˢ Θ}
  → (∀ Z → σ Z ≡ ＇ toRenameᵗ η Z) → (A : Ty Δ)
  → substᵗ (λ Z → renameᵗ (toRenameᵗ π) (σ Z)) A
    ≡ renameᵗ (toRenameᵗ π) (renameᵗ (toRenameᵗ η) A)
var-ty∘ π η h A =
  trans (var-ty (λ Z → toRenameᵗ π (toRenameᵗ η Z))
          (λ Z → cong (renameᵗ (toRenameᵗ π)) (h Z)) A)
    (sym (renameᵗ-comp (toRenameᵗ η) (toRenameᵗ π) A))

keep-shift : ∀ (π : Δ ↪ᵗ Θ) (T : Ty Δ)
  → renameᵗ (toRenameᵗ (keepᵗ π)) (⇑ᵗ T) ≡ ⇑ᵗ (renameᵗ (toRenameᵗ π) T)
keep-shift π T =
  trans (renameᵗ-comp suc (toRenameᵗ (keepᵗ π)) T)
    (sym (renameᵗ-comp (toRenameᵗ π) suc T))

IsSeal-≡ : ∀ {μ : Env∼ Θ} {A B} {X : TyVar Θ} {R R′} {s : μ ⊢ A ⇝ B}
  → R ≡ R′ → IsSeal X R s → IsSeal X R′ s
IsSeal-≡ refl i = i

-- the precision of the expression relation, by uniqueness
ℰ-unique : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (r : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → A ≡ B → A′ ≡ B′ → ℰ d n p w δ Ml Mr → ℰ d n r w δ Ml Mr
ℰ-unique d n p r w refl refl x with ⊑-unique p r
ℰ-unique d n p r w refl refl x | refl = x

------------------------------------------------------------------------
-- Generated reveals under renamings
------------------------------------------------------------------------

ren-rev : ∀ (ρ : Θ ↪ᵗ Θ′) {α : TyVar Θ} (s : Spot α) R B
  → renameᵐ⇝ ρ (rev s R B)
    ≈ᶜ rev (renₛ ρ s) (renameᵗ (toRenameᵗ ρ) R) (renameᵗ (toRenameᵗ ρ) B)
ren-rev ρ {α} s R B =
  〖〗-rename (toRenameᵗ ρ) (toRenameᵗ-injective ρ)
    (renameEnv∼-preserves ρ (spotᵐ s)) α R B (spot‼ s)

ren-≈ : ∀ (ρ : Θ ↪ᵗ Θ′) {μ : Env∼ Θ} {A B A′ B′} {c : μ ⊢ A ⇝ B}
    {c′ : μ ⊢ A′ ⇝ B′}
  → c ≈ᶜ c′ → renameᵐ⇝ ρ c ≈ᶜ renameᵐ⇝ ρ c′
ren-≈ ρ refl = refl

rev-≡ : ∀ {α : TyVar Θ} (s : Spot α) {R R′ B B′}
  → R ≡ R′ → B ≡ B′ → rev s R B ≈ᶜ rev s R′ B′
rev-≡ s refl refl = refl

νcong : ∀ {T T′ : Ty Θ} {V : Term Θ} {μ : Env∼ (suc Θ)} {A B A′ B′}
    {c : μ ⊢ A ⇝ B} {c′ : μ ⊢ A′ ⇝ B′}
  → T ≡ T′ → c ≈ᶜ c′ → (ν:= T ∙ V ⟨ c ⟩) ≡ (ν:= T′ ∙ V ⟨ c′ ⟩)
νcong {V = V} refl eq = cong (νPacked _ V) eq

-- the type application's binder, renamed twice: a generated reveal
ν-ren : ∀ (π : Θ ↪ᵗ Θ′) (η : Δ ↪ᵗ Θ) (T : Ty Δ) (A : Ty (suc Δ))
    (V : Term Θ′)
  → (ν:= renameᵗ (toRenameᵗ π) (renameᵗ (toRenameᵗ η) T) ∙ V
       ⟨ renameᵐ⇝ (keepᵗ π) (renameᵐ⇝ (keepᵗ η) 〖 zero , ⇑ᵗ T ↑ A 〗♯) ⟩)
    ≡ (ν:= renameᵗ (toRenameᵗ (π ∘↪ η)) T ∙ V
       ⟨ rev (renₛ (keepᵗ π) (renₛ (keepᵗ η) (sealₛ zero)))
           (⇑ᵗ (renameᵗ (toRenameᵗ (π ∘↪ η)) T))
           (renameᵗ (toRenameᵗ (keepᵗ (π ∘↪ η))) A) ⟩)
ν-ren π η T A V =
  νcong (renameTy-∘ π η T)
    (trans (ren-≈ (keepᵗ π) (ren-rev (keepᵗ η) (sealₛ zero) (⇑ᵗ T) A))
      (trans (ren-rev (keepᵗ π) (renₛ (keepᵗ η) (sealₛ zero))
               (renameᵗ (toRenameᵗ (keepᵗ η)) (⇑ᵗ T))
               (renameᵗ (toRenameᵗ (keepᵗ η)) A))
        (rev-≡ (renₛ (keepᵗ π) (renₛ (keepᵗ η) (sealₛ zero)))
          (trans (renameTy-∘ (keepᵗ π) (keepᵗ η) (⇑ᵗ T))
            (keep-shift (π ∘↪ η) T))
          (renameTy-∘ (keepᵗ π) (keepᵗ η) A))))

------------------------------------------------------------------------
-- The allocations
------------------------------------------------------------------------

-- the tags of the world with a new left name, along the left store's
-- embedding
okNew : ∀ (w : World) {Δ₁} (ρ : ΔR w ↪ᵗ Δ₁) t (π : ΔL w ↪ᵗ suc (ΔL w))
  → π ≡ wk↪ᵗ
  → ∀ X → newTags w ρ t (toRenameᵗ π X) ≡ renameTag π ρ (tag w X)
okNew w ρ t π refl X =
  cong (λ Y → renameTag wk↪ᵗ ρ (tag w Y)) (toRename-id-eq X)

-- both sides allocate the type argument; the right's step is the new
-- pair's
νPair : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (np : NewPair w)
    (t : Tag (suc (ΔL w)) (ΔRᴺ np)) {Tl Vl Vr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
    {μR : Env∼ (suc (storeR w))} {CR BR} {cR : μR ⊢ CR ⇝ BR}
  → Value Vl → Value Vr
  → ℰ d n p (pairW w np t) (δ ↑ᴾ np) ((Vl •) ⟨ cL ⟩) ((Vr •) ⟨ cR ⟩)
  → ℰ d (suc n) p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) (ν:= Ar np ∙ Vr ⟨ cR ⟩)
νPair ≺ n p w {δ} np t vl vr r =
  ℰ-anti-≺ p (more (ν-step vl) none) (↠-step (ν-step vr) ↠-refl)
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≺ n p (pairW w np t) (transportI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ)
      r)
νPair ≻ n p w {δ} np t vl vr r =
  ℰ-anti-≻ p (↠-step (ν-step vl) ↠-refl) (more (ν-step vr) none)
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≻ n p (pairW w np t) (transportI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ)
      r)

-- only the left allocates: counted in `≺`, not in `≻`
νOnly≺ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Tag (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≺ n p (onlyW w no t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≺ (suc n) p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≺ n p w {δ} no t vl r =
  ℰ-anti-≺ p (more (ν-step vl) none) ↠-refl (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≺ n p (onlyW w no t) (transportI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ)
      r)

νOnly≻ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Tag (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≻ n p (onlyW w no t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≻ n p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≻ n p w {δ} no t vl r =
  ℰ-anti-≻ p (↠-step (ν-step vl) ↠-refl) none (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≻ n p (onlyW w no t) (transportI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ)
      r)

------------------------------------------------------------------------
-- Reading a new name's entry
------------------------------------------------------------------------

-- the left value of an entry is sealed
entrySealL : ∀ {d n} {w : World} {X Xs Ys c} {α : TyVar (ΔL w)} {R}
    {P : Term (ΔL w) → Term (storeR w) → Set} {Vl Vr}
  → (∀ {V} {μ : Env∼ (ΔL w)} {A B} {s : μ ⊢ A ⇝ B}
       → IsSeal X (repL Xs c) s × peelL d n w (modeOf d Ys) Xs Ys c V Vr
       → IsSeal α R s × P V Vr)
  → entry d n w (seals X Xs Ys c) Vl Vr → sealedL α R P Vl Vr
entrySealL {Vl = V ⟨ s ⟩} f r = f r
entrySealL {Vl = ` x} f ()
entrySealL {Vl = ƛ M} f ()
entrySealL {Vl = L · M} f ()
entrySealL {Vl = Λ M} f ()
entrySealL {Vl = ν:= T ∙ L ⟨ c ⟩} f ()
entrySealL {Vl = V •} f ()
entrySealL {Vl = $ κ} f ()
entrySealL {Vl = L ⊕[ op ] M} f ()
entrySealL {Vl = blame} f ()

-- the right value under a right seal is sealed at the store variable
peelSealR : ∀ {ΘL Θ ΘR} {ι : Θ ↪ᵗ ΘR} {α : TyVar Θ} {Y R R₀}
    {P : Term Θ → Set} {Q : Term ΘL → Term Θ → Set} {Vl Vr}
  → toRenameᵗ ι α ≡ Y → renameᵗ (toRenameᵗ ι) R₀ ≡ R
  → (∀ {W} → P W → Q Vl W)
  → peelW ι (rseal Y) R P Vr → sealedR α R₀ Q Vl Vr
peelSealR {ι = ι} {Vr = W ⟨ _♯_ Y′ R′ ⟩} eα eR f ((eY , eR′) , r) =
  (toRenameᵗ-injective ι (trans eY (sym eα)) ,
   renameᵗ-injective (toRenameᵗ-injective ι) (trans eR′ (sym eR))) , f r
peelSealR {Vr = W ⟨ id a₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ c₀ ↦ d₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ ∀ᶜ c₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ c₀ ! ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ ？ c₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ ν̅ᶜ_ c₀ h₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ νᶜ_ c₀ h₀ ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ bot-elim ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ bot-intro ⟩} eα eR f (() , r)
peelSealR {Vr = W ⟨ _♭_ X₀ R₀ ⟩} eα eR f (() , r)
peelSealR {Vr = ` x} eα eR f ()
peelSealR {Vr = ƛ M} eα eR f ()
peelSealR {Vr = L · M} eα eR f ()
peelSealR {Vr = Λ M} eα eR f ()
peelSealR {Vr = ν:= T ∙ L ⟨ c ⟩} eα eR f ()
peelSealR {Vr = V •} eα eR f ()
peelSealR {Vr = $ κ} eα eR f ()
peelSealR {Vr = L ⊕[ op ] M} eα eR f ()
peelSealR {Vr = blame} eα eR f ()

------------------------------------------------------------------------
-- The premise's descriptor over the fundamental lemma's entries
------------------------------------------------------------------------

-- in the world with a new left name, the right scope embedded along ρ₁
module Env {Φ : Corr Δ Δ′} (T : Ty Δ) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ)
    {Δ₁} (ρ₁ : ΔR w ↪ᵗ Δ₁) where

  Tl : Ty (ΔL w)
  Tl = renameᵗ (toRenameᵗ ηL) T

  δ₁ : Interp Δ Δ′ (suc (ΔL w)) Δ₁
  δ₁ = transportI wk↪ᵗ ρ₁ δ

  env₁ : Vec (Entry (suc (ΔL w)) Δ₁) Δ
  env₁ = tabulate (leaf δ₁)

  envR₁ : Vec (Ty Δ₁) Δ′
  envR₁ = tabulate (δr δ₁)

  δlw : ∀ X → δl δ₁ X ≡ ＇ suc (toRenameᵗ ηL X)
  δlw X = trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ)) (Sem.δl≡ f X))
    (cong ＇_ (toRename-wk-eq _))

  hδ : δ₁ ≈ᴵ envI env₁ envR₁
  δl≡ hδ X =
    sym (trans (cong entryTy (lookup-tab (leaf δ₁) X))
      (trans (entryTy-rename wk↪ᵗ ρ₁ (leaf δ X))
        (cong (renameᵗ (toRenameᵗ wk↪ᵗ))
          (trans (cong entryTy (Sem.leaf≡ f X))
            (trans (entL f X) (sym (Sem.δl≡ f X)))))))
  δr≡ hδ Y = sym (lookup-tab (δr δ₁) Y)
  leaf≡ hδ X = sym (lookup-tab (leaf δ₁) X)

  wf₁ : ∀ {A′} (q : Φ ⊢ T ⊑ A′) → WFDesc (desc q env₁ envR₁)
  wf₁ q =
    (λ {Z} {Y′} z →
       subst₂ RSealed
         (sym (trans (lookup-tab (leaf δ₁) Z)
           (cong (renameEntry wk↪ᵗ ρ₁) (Sem.leaf≡ f Z))))
         (sym (trans (lookup-tab (δr δ₁) Y′)
           (cong (renameᵗ (toRenameᵗ ρ₁)) (Sem.δr≡ f Y′))))
         (ren (rsealP f z))) ,
    (λ o → ⊥-elim (noOrphan f o))
    where
    ren : ∀ {e U} → RSealed e U
      → RSealed (renameEntry wk↪ᵗ ρ₁ e) (renameᵗ (toRenameᵗ ρ₁) U)
    ren rsealed = rsealed

  -- the left type argument, in the new world
  tlEq : substᵗ (δl δ₁) T ≡ ⇑ᵗ Tl
  tlEq = trans (var-ty (λ X → suc (toRenameᵗ ηL X)) δlw T)
    (sym (renameᵗ-comp (toRenameᵗ ηL) suc T))

  leftc : ∀ {A′} (q : Φ ⊢ T ⊑ A′) → leftTy (desc q env₁ envR₁) ≡ ⇑ᵗ Tl
  leftc q = trans (substᵗ-cong T (λ X → sym (δl≡ hδ X))) tlEq

  -- the left sides of the hypotheses: the bound variable is the new left
  -- name (α = 0), the others are renamed
  lvar : ∀ Z → (＇ zero •ˢ δl δ₁) Z ≡ ＇ toRenameᵗ (keepᵗ ηL) Z
  lvar zero = refl
  lvar (suc Z) = δlw Z

  tyL₀ : ∀ Z → replaceTy zero (⇑ᵗ Tl) ((＇ zero •ˢ δl δ₁) Z)
    ≡ (⇑ᵗ Tl •ˢ δl δ₁) Z
  tyL₀ zero = replaceTy-self zero (⇑ᵗ Tl)
  tyL₀ (suc Z) =
    trans (cong (replaceTy zero (⇑ᵗ Tl)) (δlw Z))
      (trans (replaceTy-other {X = zero} (⇑ᵗ Tl) (λ ())) (sym (δlw Z)))

  varL₀ : ∀ Z → Z ≢ zero
    → RId (just (zero , ⇑ᵗ Tl)) ((＇ zero •ˢ δl δ₁) Z)
  varL₀ zero o = ⊥-elim (o refl)
  varL₀ (suc Z) o = inj₂ (suc (toRenameᵗ ηL Z) , δlw Z , λ ())

-- a store preimage, pointwise
preB-pw : ∀ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ : Δ′ ⇒ˢ storeR w} B
  → (∀ Y → ρ Y ≡ renameᵗ (toRenameᵗ (ιʷ w)) (σ Y)) → PreB w ρ σ B
pre≡ (preB-pw {w = w} {σ = σ} B h) =
  trans (substᵗ-cong B h) (sym (renameᵗ-subst (toRenameᵗ (ιʷ w)) σ B))

------------------------------------------------------------------------
-- The pair instance (`•⊑•`)
------------------------------------------------------------------------

-- the new pair of names for the type arguments: the right store binds
-- Tr, and the left name's entry is q's descriptor, sealed on both sides
module PairInst {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T T′} (q : Φ ⊢ T ⊑ T′)
    {w : World}
    {ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) {Δ₁}
    {p₁ : Prefix (suc (storeR w)) Δ₁} {ρ₁ : ΔR w ↪ᵗ Δ₁}
    (st : Step1 (pre w) (bind (renameᵗ (toRenameᵗ ηR) T′)) p₁ ρ₁) where

  open Env T f ρ₁ public

  Tr : Ty (storeR w)
  Tr = renameᵗ (toRenameᵗ ηR) T′

  ι₁ : suc (storeR w) ↪ᵗ Δ₁
  ι₁ = ιᴾ p₁

  c : Desc (suc (ΔL w)) Δ₁
  c = desc q env₁ envR₁

  E : Entry (suc (ΔL w)) Δ₁
  E = seals zero [] (rseal (toRenameᵗ ι₁ zero) ∷ []) c

  δrP : ∀ Y → δr δ₁ Y ≡ ＇ toRenameᵗ ι₁ (suc (toRenameᵗ ηR Y))
  δrP Y = trans (cong (renameᵗ (toRenameᵗ ρ₁)) (Sem.δr≡ f Y))
    (cong ＇_ (trans (coh-step st _)
      (cong (toRenameᵗ ι₁) (toRename-wk-eq _))))

  trRight : substᵗ (δr δ₁) T′ ≡ renameᵗ (toRenameᵗ ι₁) (⇑ᵗ Tr)
  trRight =
    trans (var-ty (λ Y → toRenameᵗ ι₁ (suc (toRenameᵗ ηR Y))) δrP T′)
      (sym (trans (cong (renameᵗ (toRenameᵗ ι₁))
                    (renameᵗ-comp (toRenameᵗ ηR) suc T′))
             (renameᵗ-comp (λ Y → suc (toRenameᵗ ηR Y)) (toRenameᵗ ι₁) T′)))

  rightc : rightTy c ≡ renameᵗ (toRenameᵗ ι₁) (⇑ᵗ Tr)
  rightc = trans (substᵗ-cong T′ (λ Y → sym (δr≡ hδ Y))) trRight

  np : NewPair w
  np = newPair Tr p₁ ρ₁ st E (pair-entry (wf₁ q) rightc)

  -- the world with the new pair, α tagged t (the clause's choice)
  w₁ : Tag (suc (ΔL w)) Δ₁ → World
  w₁ = pairW w np

  δs δt : Interp (suc Δ) (suc Δ′) (suc (ΔL w)) Δ₁
  δs = extPairI (＇ zero) (＇ toRenameᵗ ι₁ zero) E δ₁
  δt = extPairI (⇑ᵗ Tl) (renameᵗ (toRenameᵗ ι₁) (⇑ᵗ Tr)) E δ₁

  σs σt : suc Δ′ ⇒ˢ suc (storeR w)
  σs Y = ＇ toRenameᵗ (keepᵗ ηR) Y
  σt = ⇑ᵗ Tr •ˢ (λ Y → ＇ suc (toRenameᵗ ηR Y))

  -- the descriptor in a future world
  module _ {t} {w′ : World} (e : w′ ⊒ w₁ t) where

    hδe : envI (renameEntries (ρL e) (ρR e) env₁)
        (Vec.map (renameᵗ (toRenameᵗ (ρR e))) envR₁)
      ≈ᴵ δ₁ ↑ᴵ e
    hδe = envI-↑ e {env₁} {envR₁} hδ

    eqLe : leftTy (renameDesc (ρL e) (ρR e) c)
      ≡ renameᵗ (toRenameᵗ (ρL e)) (⇑ᵗ Tl)
    eqLe = trans (leftTy-rename (ρL e) (ρR e) c)
      (cong (renameᵗ (toRenameᵗ (ρL e))) (leftc q))

    eqRe : renameᵗ (toRenameᵗ (ιʷ w′)) (renameᵗ (toRenameᵗ (ρS e)) (⇑ᵗ Tr))
      ≡ rightTy (renameDesc (ρL e) (ρR e) c)
    eqRe = sym (trans (rightTy-rename (ρL e) (ρR e) c)
      (trans (cong (renameᵗ (toRenameᵗ (ρR e))) rightc) (coh-ty e (⇑ᵗ Tr))))

  -- the new left name's entry: both seals, then q one stage down
  revP : ∀ d {t w′} (e : w′ ⊒ w₁ t) {k} → 0 < k → ∀ {Vl Vr}
    → entry d k w′ (leaf (δs ↑ᴵ e) zero) Vl Vr
    → sealedL (toRenameᵗ (ρL e) zero) (δl (δt ↑ᴵ e) zero)
        (sealedR (toRenameᵗ (ρS e) zero) ((σt ↑ˢ e) zero)
          (𝒱 d (pred k) q w′ (δ₁ ↑ᴵ e))) Vl Vr
  revP ≺ e {suc k} (s≤s z≤n) r =
    entrySealL (λ x → IsSeal-≡ (eqLe e) (proj₁ x) ,
      peelSealR (sym (coh e zero)) (eqRe e)
        (λ v → 𝒱-resp ≺ k q _ (hδe e) v) (proj₂ x)) r
  revP ≻ e {suc k} (s≤s z≤n) r =
    entrySealL (λ x → IsSeal-≡ (eqLe e) (proj₁ x) ,
      peelSealR (sym (coh e zero)) (eqRe e)
        (λ v → 𝒱-resp ≻ k q _ (hδe e) v) (proj₂ x)) r

  conP : ∀ d {t w′} (e : w′ ⊒ w₁ t) {k} (s : Spot (toRenameᵗ (ρL e) zero))
      (s′ : Spot (toRenameᵗ (ρS e) zero)) {Wl Wr}
    → 𝒱 d k q w′ (δ₁ ↑ᴵ e) Wl Wr
    → entry d k w′ (leaf (δs ↑ᴵ e) zero)
        (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) zero) ⟩)
        (Wr ⟨ sealᶜ s′ ((σt ↑ˢ e) zero) ⟩)
  conP ≺ e {zero} s s′ v =
    (refl , sym (eqLe e)) , (sym (coh e zero) , eqRe e) , tt
  conP ≺ e {suc k} s s′ v =
    (refl , sym (eqLe e)) , (sym (coh e zero) , eqRe e) ,
    𝒱-resp ≺ k q _ (≈ᴵ-sym (hδe e)) (𝒱-down ≺ (n≤1+n k) q _ v)
  conP ≻ e {zero} s s′ v =
    (refl , sym (eqLe e)) , (sym (coh e zero) , eqRe e) , tt
  conP ≻ e {suc k} s s′ v =
    (refl , sym (eqLe e)) , (sym (coh e zero) , eqRe e) ,
    𝒱-resp ≻ k q _ (≈ᴵ-sym (hδe e)) (𝒱-down ≻ (n≤1+n k) q _ v)

  hP : ∀ d t
    → RevI (singleˢ q) d (w₁ t) (m-pair ↔-here zero) zero δs δt σs σt δ₁
  selfI (hP d t) = refl , refl
  tyL (hP d t) = tyL₀
  tyR (hP d t) zero = replaceTy-self zero (⇑ᵗ Tr)
  tyR (hP d t) (suc Y) = replaceTy-other {X = zero} (⇑ᵗ Tr) (λ ())
  rcΣ (hP d t) = Z∋ refl
  varL (hP d t) = varL₀
  varR (hP d t) ↔-here o = ⊥-elim (o refl)
  varR (hP d t) (↔-pair x) o = inj₂ (_ , refl , λ ())
  sl≡ (hP d t) zero = sym tlEq
  sl≡ (hP d t) (suc Z) = refl
  sr≡ (hP d t) zero = sym trRight
  sr≡ (hP d t) (suc Y) = refl
  oPair (hP d t) ↔-here o = ⊥-elim (o refl)
  oPair (hP d t) (↔-pair x) o e k = 𝒱-XY d k x _
  oOnly (hP d t) (only-pair x) o e k = 𝒱-X★ d k x _
  sealS (hP d t) = revP d , conP d

  pmP : ∀ t B → PreM (w₁ t) (just (zero , ⇑ᵗ Tr)) δs δt σs σt B
  pmP t B = PreM-just refl (preB-pw B pw ,ᵖ preB-pw B pw′)
    where
    pw : ∀ Y → δr δs Y ≡ renameᵗ (toRenameᵗ ι₁) (σs Y)
    pw zero = refl
    pw (suc Y) = δrP Y
    pw′ : ∀ Y → δr δt Y ≡ renameᵗ (toRenameᵗ ι₁) (σt Y)
    pw′ zero = refl
    pw′ (suc Y) = δrP Y

  -- the bodies, after both allocations: the reveal of the new names, in
  -- the world whose tag of α the clause chose
  bodyP : ∀ d m {A B} (p : pair Φ ⊢ A ⊑ B) (r : Φ ⊢ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ)
      (sL : Spot {suc (ΔL w)} zero) (sR : Spot {suc (storeR w)} zero)
      {Vl Vr}
    → allPair d (suc m) p w δ Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) Δ₁ ] ℰ d m r (w₁ t) δ₁
        ((Vl •) ⟨ rev sL (⇑ᵗ Tl) (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩)
        ((Vr •) ⟨ rev sR (⇑ᵗ Tr) (renameᵗ (toRenameᵗ (keepᵗ ηR)) B) ⟩)
  bodyP d m {A} {B} p r sL sR {Vl} {Vr} a =
    t ,
    ℰᵍ-bind₂ d m (w₁ t) r (just (cast (rev sL (⇑ᵗ Tl) Bl)))
      (just (cast (rev sR (⇑ᵗ Tr) Br)))
      (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (cong _• (renameᵗᵐ-id Vr))
        (proj₂ tr))
      (λ e {n′} le {Wl} {Wr} wl wr v →
        ℰ-≡ d n′ r _ (δ₁ ↑ᴵ e)
          (sym (⟨⟩-pk (trans (ren-rev (ρL e) sL (⇑ᵗ Tl) Bl)
             (rev-≡ (renₛ (ρL e) sL) refl
               (sym (var-ty∘ (ρL e) (keepᵗ ηL) lvar A))))))
          (sym (⟨⟩-pk (trans (ren-rev (ρS e) sR (⇑ᵗ Tr) Br)
             (rev-≡ (renₛ (ρS e) sR) refl
               (sym (var-ty∘ (ρS e) (keepᵗ ηR) (λ Y → refl) B))))))
          (ℰ-unique d n′ (substᵖ (singleˢ q) p) r _ refl refl
            (revS d (singleˢ q) p (RevI-↑ e (hP d t)) (renₛ (ρL e) sL)
              (renₛ (ρS e) sR) (PreM-↑ (pmP t B) e refl) wl wr
              (𝒱-resp d n′ p _ (↑ᴵ-resp hs e)
                (𝒱≤-cast d (≤′-trans le (≤′-step ≤′-refl)) ≤′-refl p _
                  v)))))
    where
    tr = a (⊒-refl w) (≤′-step ≤′-refl) np
    t = proj₁ tr
    Bl = renameᵗ (toRenameᵗ (keepᵗ ηL)) A
    Br = renameᵗ (toRenameᵗ (keepᵗ ηR)) B
    hs : extPairI (＇ zero) (＇ toRenameᵗ ι₁ zero) E ((δ ↑ᴵ ⊒-refl w) ↑ᴾ np)
      ≈ᴵ δs
    hs = extPairI-resp (↑ᴾ-resp (↑ᴵ-refl {w = w} δ) np)

------------------------------------------------------------------------
-- The left-only instance (`•⊑`)
------------------------------------------------------------------------

-- a new left name for the type argument; its entry is q's descriptor
module OnlyInst {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T} (q : Φ ⊢ T ⊑ ★)
    {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  open Env T f (id↪ᵗ {ΔR w}) public

  c : Desc (suc (ΔL w)) (ΔR w)
  c = desc q env₁ envR₁

  E : Entry (suc (ΔL w)) (ΔR w)
  E = seals zero [] [] c

  no : NewOnly w
  no = newOnly E (only-entry (wf₁ q) refl)

  -- the world with the new name, tagged t (the clause's choice)
  w₁ : Tag (suc (ΔL w)) (ΔR w) → World
  w₁ = onlyW w no

  δs δt : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δs = extOnlyI (＇ zero) E δ₁
  δt = extOnlyI (⇑ᵗ Tl) E δ₁

  σs : Δ′ ⇒ˢ storeR w
  σs Y = ＇ toRenameᵗ ηR Y

  hδe : ∀ {t w′} (e : w′ ⊒ w₁ t)
    → envI (renameEntries (ρL e) (ρR e) env₁)
        (Vec.map (renameᵗ (toRenameᵗ (ρR e))) envR₁)
      ≈ᴵ δ₁ ↑ᴵ e
  hδe e = envI-↑ e {env₁} {envR₁} hδ

  eqLe : ∀ {t w′} (e : w′ ⊒ w₁ t) → leftTy (renameDesc (ρL e) (ρR e) c)
    ≡ renameᵗ (toRenameᵗ (ρL e)) (⇑ᵗ Tl)
  eqLe e = trans (leftTy-rename (ρL e) (ρR e) c)
    (cong (renameᵗ (toRenameᵗ (ρL e))) (leftc q))

  -- the new left name's entry: its seal, then q, guarded in `≻`
  revO : ∀ d {t w′} (e : w′ ⊒ w₁ t) {k} → 0 < k → ∀ {Vl Vr}
    → entry d k w′ (leaf (δs ↑ᴵ e) zero) Vl Vr
    → sealedL (toRenameᵗ (ρL e) zero) (δl (δt ↑ᴵ e) zero)
        (𝒱 d (onlyStage d k) q w′ (δ₁ ↑ᴵ e)) Vl Vr
  revO ≺ e {suc k} (s≤s z≤n) r =
    entrySealL (λ x → IsSeal-≡ (eqLe e) (proj₁ x) ,
      𝒱-resp ≺ k q _ (hδe e) (proj₂ x)) r
  revO ≻ e {suc k} (s≤s z≤n) r =
    entrySealL (λ x → IsSeal-≡ (eqLe e) (proj₁ x) ,
      𝒱-resp ≻ (suc k) q _ (hδe e) (from (𝒱≻★-G k q _) (proj₂ x))) r

  conO : ∀ d {t w′} (e : w′ ⊒ w₁ t) {k} (s : Spot (toRenameᵗ (ρL e) zero))
      {Wl Vr}
    → 𝒱 d k q w′ (δ₁ ↑ᴵ e) Wl Vr
    → entry d k w′ (leaf (δs ↑ᴵ e) zero)
        (Wl ⟨ sealᶜ s (δl (δt ↑ᴵ e) zero) ⟩) Vr
  conO ≺ e {zero} s v = (refl , sym (eqLe e)) , tt
  conO ≺ e {suc k} s v =
    (refl , sym (eqLe e)) ,
    𝒱-resp ≺ k q _ (≈ᴵ-sym (hδe e)) (𝒱-down ≺ (n≤1+n k) q _ v)
  conO ≻ e {zero} s v = (refl , sym (eqLe e)) , tt
  conO ≻ e {suc k} s v =
    (refl , sym (eqLe e)) ,
    to (𝒱≻★-G k q _) (𝒱-resp ≻ (suc k) q _ (≈ᴵ-sym (hδe e)) v)

  hO : ∀ d t
    → RevI (singleOˢ q) {X = zero} d (w₁ t) m-left zero δs δt σs σs δ₁
  selfI (hO d t) = refl
  tyL (hO d t) = tyL₀
  tyR (hO d t) Y = refl
  rcΣ (hO d t) = tt
  varL (hO d t) = varL₀
  varR (hO d t) z o = tt
  sl≡ (hO d t) zero = sym tlEq
  sl≡ (hO d t) (suc Z) = refl
  sr≡ (hO d t) Y = refl
  oPair (hO d t) (↔-only x) o e k = 𝒱-XY d k x _
  oOnly (hO d t) only-here o = ⊥-elim (o refl)
  oOnly (hO d t) (only-only x) o e k = 𝒱-X★ d k x _
  sealS (hO d t) = (λ { only-here → revO d , conO d }) , (λ ())

  pmO : ∀ t B → PreM (w₁ t) nothing δs δt σs σs B
  pmO t B = PreM-nothing refl refl

  -- the body, after the left's allocation: the reveal of the new name
  bodyO : ∀ d {N n} (le : n ≤′ N) {A B} (p : only Φ ⊢ A ⊑ B)
      (r : Φ ⊢ A [ T ]ᵗ ⊑ B) (sL : Spot {suc (ΔL w)} zero) {Vl Vr}
    → allOnly d N p w δ Vl Vr
    → Σ[ t ∈ Tag (suc (ΔL w)) (ΔR w) ] ℰ d n r (w₁ t) δ₁
        ((Vl •) ⟨ rev sL (⇑ᵗ Tl) (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩) Vr
  bodyO d {n = n} le {A} {B} p r sL {Vl} {Vr} a =
    t ,
    ℰᵍ-bind₂ d n (w₁ t) r (just (cast (rev sL (⇑ᵗ Tl) Bl))) nothing
      (ℰᵍ-≡ (cong _• (renameᵗᵐ-id Vl)) (renameᵗᵐ-id Vr) (proj₂ tr))
      (λ e {n′} le′ {Wl} {Wr} wl wr v →
        ℰ-≡ d n′ r _ (δ₁ ↑ᴵ e)
          (sym (⟨⟩-pk (trans (ren-rev (ρL e) sL (⇑ᵗ Tl) Bl)
             (rev-≡ (renₛ (ρL e) sL) refl
               (sym (var-ty∘ (ρL e) (keepᵗ ηL) lvar A))))))
          refl
          (ℰ-unique d n′ (substᵖ (singleOˢ q) p) r _ refl (substᵗ-id B)
            (revS d (singleOˢ q) p (RevI-↑ e (hO d t)) (renₛ (ρL e) sL) tt
              (PreM-↑ (pmO t B) e refl) wl wr
              (𝒱-resp d n′ p _ (↑ᴵ-resp hs e)
                (𝒱≤-cast d (≤′-trans le′ le) ≤′-refl p _ v)))))
    where
    tr = a (⊒-refl w) le no
    t = proj₁ tr
    Bl = renameᵗ (toRenameᵗ (keepᵗ ηL)) A
    hs : extOnlyI (＇ zero) E ((δ ↑ᴵ ⊒-refl w) ↑ᴼ no) ≈ᴵ δs
    hs = extOnlyI-resp (↑ᴼ-resp (↑ᴵ-refl {w = w} δ) no)

------------------------------------------------------------------------
-- The type applications
------------------------------------------------------------------------

-- both sides instantiate: the allocations, then the reveal
tyAppPair : ∀ d n {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T T′ A B} (q : Φ ⊢ T ⊑ T′)
    (p : pair Φ ⊢ A ⊑ B) (r : Φ ⊢ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ) {w : World}
    {ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ)
    (sL : Spot {suc (ΔL w)} zero) (sR : Spot {suc (storeR w)} zero)
    {Vl Vr}
  → Value Vl → Value Vr → allPair d n p w δ Vl Vr
  → ℰ d n r w δ
      (ν:= renameᵗ (toRenameᵗ ηL) T ∙ Vl
        ⟨ rev sL (⇑ᵗ (renameᵗ (toRenameᵗ ηL) T))
            (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩)
      (ν:= renameᵗ (toRenameᵗ ηR) T′ ∙ Vr
        ⟨ rev sR (⇑ᵗ (renameᵗ (toRenameᵗ ηR) T′))
            (renameᵗ (toRenameᵗ (keepᵗ ηR)) B) ⟩)
tyAppPair d zero q p r {w} f sL sR vl vr a = ℰ-zero d r w
tyAppPair d (suc m) {T′ = T′} q p r {w} {ηR = ηR} f sL sR vl vr a =
  νPair d m r w (PairInst.np q f st) (proj₁ b) vl vr (proj₂ b)
  where
  st = proj₂ (proj₂ (proj₂
         (step1 (pre w) (bind (renameᵗ (toRenameᵗ ηR) T′)))))
  b = PairInst.bodyP q f st d m p r sL sR a

-- the left-only clause, its allocation counted in `≺`, not in `≻`
private
  module _ {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T A B} (q : Φ ⊢ T ⊑ ★)
      (p : only Φ ⊢ A ⊑ B)
      (r : Φ ⊢ A [ T ]ᵗ ⊑ B) {w : World} {ηL ηR}
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ)
      (sL : Spot {suc (ΔL w)} zero) {Vl Vr} (vl : Value Vl) where

    onlyL : ∀ m → allOnly ≺ (suc m) p w δ Vl Vr
      → ℰ ≺ (suc m) r w δ
          (ν:= renameᵗ (toRenameᵗ ηL) T ∙ Vl
            ⟨ rev sL (⇑ᵗ (renameᵗ (toRenameᵗ ηL) T))
                (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩) Vr
    onlyL m a = νOnly≺ m r w (OnlyInst.no q f) (proj₁ b) vl (proj₂ b)
      where b = OnlyInst.bodyO q f ≺ (≤′-step ≤′-refl) p r sL a

    onlyR : ∀ n → allOnly ≻ n p w δ Vl Vr
      → ℰ ≻ n r w δ
          (ν:= renameᵗ (toRenameᵗ ηL) T ∙ Vl
            ⟨ rev sL (⇑ᵗ (renameᵗ (toRenameᵗ ηL) T))
                (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩) Vr
    onlyR n a = νOnly≻ n r w (OnlyInst.no q f) (proj₁ b) vl (proj₂ b)
      where b = OnlyInst.bodyO q f ≻ ≤′-refl p r sL a

-- only the left instantiates; into `★` in `≻` the clause is the guarded
-- one, read through `allOnly` at positive stages
tyAppOnly : ∀ d n {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T A B} (q : Φ ⊢ T ⊑ ★)
    (a : NonVar A) (z : zero ∈ᵗ A) (p : only Φ ⊢ A ⊑ B)
    (r : Φ ⊢ A [ T ]ᵗ ⊑ B) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ)
    (sL : Spot {suc (ΔL w)} zero) {Vl Vr}
  → Value Vl → 𝒱 d n (∀⊑ a z p) w δ Vl Vr
  → ℰ d n r w δ
      (ν:= renameᵗ (toRenameᵗ ηL) T ∙ Vl
        ⟨ rev sL (⇑ᵗ (renameᵗ (toRenameᵗ ηL) T))
            (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩) Vr
tyAppOnly ≺ zero q a z p r {w} f sL vl v = ℰ-zero ≺ r w
tyAppOnly ≺ (suc m) {B = ★} q a z p r f sL vl (i , v) =
  onlyL q p r f sL vl m v
tyAppOnly ≺ (suc m) {B = ＇ Y} q a z p r f sL vl v = onlyL q p r f sL vl m v
tyAppOnly ≺ (suc m) {B = ‵ ι} q a z p r f sL vl v = onlyL q p r f sL vl m v
tyAppOnly ≺ (suc m) {B = B₁ ⇒ B₂} q a z p r f sL vl v =
  onlyL q p r f sL vl m v
tyAppOnly ≺ (suc m) {B = `∀ B₁} q a z p r f sL vl v =
  onlyL q p r f sL vl m v
tyAppOnly ≻ zero {B = ★} q a z p r {w} f sL vl v = ℰ-zero ≻ r w
tyAppOnly ≻ (suc k) {B = ★} q a z p r {w} f sL vl (i , g) =
  onlyR q p r f sL vl (suc k) (G→allOnly a z p k w g)
tyAppOnly ≻ n {B = ＇ Y} q a z p r f sL vl v = onlyR q p r f sL vl n v
tyAppOnly ≻ n {B = ‵ ι} q a z p r f sL vl v = onlyR q p r f sL vl n v
tyAppOnly ≻ n {B = B₁ ⇒ B₂} q a z p r f sL vl v = onlyR q p r f sL vl n v
tyAppOnly ≻ n {B = `∀ B₁} q a z p r f sL vl v = onlyR q p r f sL vl n v
