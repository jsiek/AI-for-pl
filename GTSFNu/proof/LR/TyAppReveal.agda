module proof.LR.TyAppReveal where

-- File Charter:
--   * The type application's reveal (notes/overview.md, "The type
--     application's reveal" and Finding F1): the instance of
--     `proof.LR.RevealSubst` at `singleˢ q` (`•⊑•`) and at `singleOˢ q`
--     (`•⊑`), under the type argument's new names.
--   * The new names: the right store binds the right type argument, and
--     the new left name's entry holds the closure of the premise q over
--     the fundamental lemma's interpretation, moved to the new world.
--   * The allocations: on both sides (`νPair`), or on the left only
--     (`νOnly≺`, `νOnly≻`), arriving at the world with the new names.
--   * `tyAppPair` and `tyAppOnly`: values related at `∀⊑∀ p` (at
--     `∀⊑ a z p`), instantiated at the premise's types, are related at
--     r.  The bodies' reveals are generated reveals at any spot, so the
--     compatibility lemmas only rename the programs' coercions
--     (`ν-ren`).

open import Data.Fin using (suc; zero)
open import Data.Nat using (_≤_; zero; suc)
open import Data.Product using (proj₂; proj₁; _,_; _×_; Σ-syntax)
import Data.Vec as Vec
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym;
  trans; subst; subst₂)
open import Data.Maybe using (just; nothing)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import TyStore using (Z∋)
open import CastTerms using (_《_》; seal; Inert; $; Term; Value; _·_; _•;
  _⊕[_]_; _⟨_⟩; `_; blame; ƛ_; Λ_; ν:=_∙_⟨_⟩)
open import Reduction using (bind; seal-unseal; ν-step; ↠-refl; ↠-step)
open import proof.TermRename using (renameᵗᵐ-id; _≈ᶜ_; νPacked)
open import proof.TypeInTermSubst using (toRename-wk-eq; toRename-id-eq)
open import Types
open import Consistency using (Env∼; _↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; _∘↪_;
  renameEnv∼-preserves) renaming (keep to keepᵗ)
open import proof.ImprecisionConsistency using (renameᵗ-injective;
  toRenameᵗ-injective)
open import Coercion
open import Data.Nat.Properties using (≤-refl; n≤1+n)
open import proof.LR.StoreSteps using (Prefix; Step1; ιᴾ; step1; coh-step;
  renameTy-id; done; more; ∘↪-idˡ; renameTy-∘)
open import proof.LR.Iff using (iff; to; from)
open import proof.LR.PrecisionSubst using (singleˢ; singleOˢ; substᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.ConvSyntax using (Spot; spot‼; rev; sealᶜ; rev-self;
  con-self; ⟨⟩-pk; replaceTy-self; replaceTy-other; renₛ; sealₛ)
open import proof.LR.ConvBase using (RConv; renRConv)
open import proof.LR.InterpProps using (sealedL-inv; value-sealed; 𝒱-XY; 𝒱-X★;
  mvXY; mvX★; ℰᵍ-≡; renI-≡; ℰ-resp; SealedBy; sealedR; sealedR-inv)
open import proof.LR.ConvLemma using (RId; coh-ty)
open import proof.LR.Clauses using (pair⇔; ℰ-zero; agrees)
open import proof.LR.CastLemma using (𝒱→only)
open import proof.LR.Semantic
open import proof.LR.Reveal
open import proof.LR.RevealSubst
open import proof.LR.Precision
open import proof.LR.Steps using (more; none)
open import proof.LR.Relation
open import proof.LR.Expression using (ℰ-anti-≺; ℰ-anti-≻)
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.CastSubst using (subst-varᵗ)

private
  variable
    Δ Δ′ Θ Θ′ : TyCtx

-- a type read at variables is the renamed type
var-ty : ∀ (ρ : Δ ⇒ʳ Δ′) {σ : Δ ⇒ˢ Δ′} → (∀ X → σ X ≡ ＇ ρ X)
  → (A : Ty Δ) → substᵗ σ A ≡ renameᵗ ρ A
var-ty ρ h A = trans (substᵗ-cong A h) (subst-varᵗ ρ A)

keep-shift : ∀ (π : Δ ↪ᵗ Θ) (T : Ty Δ)
  → renameᵗ (toRenameᵗ (keepᵗ π)) (⇑ᵗ T) ≡ ⇑ᵗ (renameᵗ (toRenameᵗ π) T)
keep-shift π T =
  trans (renameᵗ-comp suc (toRenameᵗ (keepᵗ π)) T)
    (sym (renameᵗ-comp (toRenameᵗ π) suc T))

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
  → ∀ X → newTags w ρ t (toRenameᵗ π X) ≡ renE π ρ (tag w X)
okNew w ρ t π refl X =
  cong (λ Y → renE wk↪ᵗ ρ (tag w Y)) (toRename-id-eq X)

-- both sides allocate the type argument; the right's step is the new
-- pair's
νPair : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (np : NewPair w)
    (t : Entry (suc (ΔL w)) (ΔRᴺ np)) {Tl Vl Vr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
    {μR : Env∼ (suc (storeR w))} {CR BR} {cR : μR ⊢ CR ⇝ BR}
  → Value Vl → Value Vr
  → ℰ d n p (pairW w np t) (δ ↑ᴾ np) ((Vl •) ⟨ cL ⟩) ((Vr •) ⟨ cR ⟩)
  → ℰ d (suc n) p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) (ν:= Ar np ∙ Vr ⟨ cR ⟩)
νPair ≺ n p w {δ} np t vl vr r =
  ℰ-anti-≺ p (more (ν-step vl) none) (↠-step (ν-step vr) ↠-refl)
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≺ n p (pairW w np t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)
νPair ≻ n p w {δ} np t vl vr r =
  ℰ-anti-≻ p (↠-step (ν-step vl) ↠-refl) (more (ν-step vr) none)
    (more (stepᴺ np) (done refl) (sym (∘↪-idˡ (ρᴺ np))))
    (newTags w (ρᴺ np) t) (okNew w (ρᴺ np) t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≻ n p (pairW w np t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)

-- only the left allocates: counted in `≺`, not in `≻`
νOnly≺ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≺ n p (leftW w t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≺ (suc n) p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≺ n p w {δ} no t vl r =
  ℰ-anti-≺ p (more (ν-step vl) none) ↠-refl (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≺ n p (leftW w t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)

νOnly≻ : ∀ n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (no : NewOnly w)
    (t : Entry (suc (ΔL w)) (ΔR w)) {Tl Vl Mr}
    {μL : Env∼ (suc (ΔL w))} {CL BL} {cL : μL ⊢ CL ⇝ BL}
  → Value Vl
  → ℰ ≻ n p (leftW w t) (δ ↑ᴼ no) ((Vl •) ⟨ cL ⟩) Mr
  → ℰ ≻ n p w δ (ν:= Tl ∙ Vl ⟨ cL ⟩) Mr
νOnly≻ n p w {δ} no t vl r =
  ℰ-anti-≻ p (↠-step (ν-step vl) ↠-refl) none (done refl)
    (newTags w id↪ᵗ t) (okNew w id↪ᵗ t (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ))
    (ℰ-resp ≻ n p (leftW w t) (renI-≡ (sym (∘↪-idˡ wk↪ᵗ)) refl δ) r)

------------------------------------------------------------------------
-- Reading a new name's entry
------------------------------------------------------------------------

-- the right value under a right seal is sealed at the store variable
sealSealR : ∀ {d n} {w : World} {D β B α B₀ Vl Vr}
  → toRenameᵗ (ιʷ w) α ≡ β → renameᵗ (toRenameᵗ (ιʷ w)) B₀ ≡ B
  → 𝒱ᴿ d n w (sealᴿ D β B) Vl Vr → sealedR α B₀ (𝒱ᴿ d n w D) Vl Vr
sealSealR {w = w} {Vr = W ⟨ _♯_ Y′ R′ ⟩} eα eR ((eY , eR′) , r) =
  (toRenameᵗ-injective (ιʷ w) (trans eY (sym eα)) ,
   renameᵗ-injective (toRenameᵗ-injective (ιʷ w)) (trans eR′ (sym eR))) , r
sealSealR {Vr = W ⟨ id a₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ c₀ ↦ d₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ∀ᶜ c₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ c₀ ! ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ？ c₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ ν̅ᶜ_ c₀ h₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ νᶜ_ c₀ h₀ ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ bot-elim ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ bot-intro ⟩} eα eR (() , r)
sealSealR {Vr = W ⟨ _♭_ X₀ R₀ ⟩} eα eR (() , r)
sealSealR {Vr = ` x} eα eR ()
sealSealR {Vr = ƛ M} eα eR ()
sealSealR {Vr = L · M} eα eR ()
sealSealR {Vr = Λ M} eα eR ()
sealSealR {Vr = ν:= T ∙ L ⟨ c ⟩} eα eR ()
sealSealR {Vr = V •} eα eR ()
sealSealR {Vr = $ κ} eα eR ()
sealSealR {Vr = L ⊕[ op ] M} eα eR ()
sealSealR {Vr = blame} eα eR ()

-- the right value of a right seal, unsealed
sealᴿ-inv : ∀ d n (w : World) {D β B α B₀ Vl Vr}
  → toRenameᵗ (ιʷ w) α ≡ β → renameᵗ (toRenameᵗ (ιʷ w)) B₀ ≡ B
  → Value Vr → 𝒱ᴿ d n w (sealᴿ D β B) Vl Vr
  → Σ[ W ∈ Term (storeR w) ] (SealedBy α B₀ Vr W × 𝒱ᴿ d n w D Vl W)
sealᴿ-inv d n w {D} {α = α} {B₀} {Vl} {Vr} eα eR vr r =
  sealedR-inv {α = α} {B₀} {𝒱ᴿ d n w D} {Vl} {Vr}
    (sealSealR {d} {n} {w} {D} {α = α} {B₀} {Vl} {Vr} eα eR r)

------------------------------------------------------------------------
-- The new names, for the fundamental lemma's interpretations
------------------------------------------------------------------------

-- derivations between equal types relate the same expressions
ℰ-at : ∀ d n {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (r : Φ ⊢ B ⊑ B′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → A ≡ B → A′ ≡ B′ → ℰ d n p w δ Ml Mr → ℰ d n r w δ Ml Mr
ℰ-at d n p r w {δ} {Ml} {Mr} refl refl =
  subst (λ q → ℰ d n q w δ Ml Mr) (⊑-unique p r)

-- the left side, with the right scope embedded along ρ₁
module Left {Φ : Corr Δ Δ′} (T : Ty Δ) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ)
    {Δ₁} (ρ₁ : ΔR w ↪ᵗ Δ₁) where

  Tl : Ty (ΔL w)
  Tl = renameᵗ (toRenameᵗ ηL) T

  -- the left's conversion
  lc : RConv (suc (ΔL w))
  lc = just (zero , ⇑ᵗ Tl)

  δ₁ : Interp Δ Δ′ (suc (ΔL w)) Δ₁
  δ₁ = renI wk↪ᵗ ρ₁ δ

  δl₁ : ∀ X → δl δ₁ X ≡ ＇ suc (toRenameᵗ ηL X)
  δl₁ X = trans (δl-ren wk↪ᵗ ρ₁ δ X)
    (trans (cong (renameᵗ (toRenameᵗ wk↪ᵗ)) (δl≡ f X))
      (cong ＇_ (toRename-wk-eq _)))

  tlEq : substᵗ (δl δ₁) T ≡ ⇑ᵗ Tl
  tlEq = trans (var-ty (λ X → suc (toRenameᵗ ηL X)) δl₁ T)
    (sym (renameᵗ-comp (toRenameᵗ ηL) suc T))

  -- the other variables are not the converted one
  other : ∀ X → RId lc (δl δ₁ X)
  other X = inj₂ (suc (toRenameᵗ ηL X) , δl₁ X , λ ())

-- the reveal of a sealed value: one step to the seal's contents
unseal⤳ : ∀ {α : TyVar Θ} {R V W} (s : Spot α) → Value V → SealedBy α R V W
  → (cvM rv (just (α , R)) s (＇ α) V ⤳ W) × Value W
unseal⤳ {R = R} {W = W} s v (μ , m , refl) =
  subst (_⤳ W) (sym (⟨⟩-pk (rev-self s R refl)))
    (pure (seal-unseal ⦃ m ⦄ ⦃ spot‼ s ⦄ (value-sealed v))) ,
  value-sealed v

-- the conceal is the seal
sealed : ∀ {α : TyVar Θ} {R} (s : Spot α) → Inert (sealᶜ s R)
sealed s = seal ⦃ spot‼ s ⦄

seal⤳ : ∀ {α : TyVar Θ} {R V} (s : Spot α)
  → cvM cv (just (α , R)) s (＇ α) V ⤳ V ⟨ sealᶜ s R ⟩
seal⤳ {R = R} {V} s =
  subst (_⤳ V ⟨ sealᶜ s R ⟩) (sym (⟨⟩-pk (con-self s R refl))) none

------------------------------------------------------------------------
-- The pair instance (`•⊑•`)
------------------------------------------------------------------------

-- the new pair of names for the type arguments: the right store binds
-- Tr, and the left name's entry holds q, sealed on both sides
module PairInst {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T T′} (q : Φ ⊢ T ⊑ T′)
    {w : World} {ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (f : FundI Φ w ηL ηR δ) {Δ₁} {p₁ : Prefix (suc (storeR w)) Δ₁}
    {ρ₁ : ΔR w ↪ᵗ Δ₁}
    (st : Step1 (pre w) (bind (renameᵗ (toRenameᵗ ηR) T′)) p₁ ρ₁) where

  open Left T f ρ₁ public

  Tr : Ty (storeR w)
  Tr = renameᵗ (toRenameᵗ ηR) T′

  rc : RConv (suc (storeR w))
  rc = just (zero , ⇑ᵗ Tr)

  ι₁ : suc (storeR w) ↪ᵗ Δ₁
  ι₁ = ιᴾ p₁

  δr₁ : ∀ Y → δr δ₁ Y ≡ ＇ toRenameᵗ ι₁ (suc (toRenameᵗ ηR Y))
  δr₁ Y = trans (δr-ren wk↪ᵗ ρ₁ δ Y)
    (trans (cong (renameᵗ (toRenameᵗ ρ₁)) (δr≡ f Y))
      (cong ＇_ (trans (coh-step st _)
        (cong (toRenameᵗ ι₁) (toRename-wk-eq _)))))

  trEq : substᵗ (δr δ₁) T′ ≡ renameᵗ (toRenameᵗ ι₁) (⇑ᵗ Tr)
  trEq =
    trans (var-ty (λ Y → toRenameᵗ ι₁ (suc (toRenameᵗ ηR Y))) δr₁ T′)
      (sym (trans (cong (renameᵗ (toRenameᵗ ι₁))
                    (renameᵗ-comp (toRenameᵗ ηR) suc T′))
             (renameᵗ-comp (λ Y → suc (toRenameᵗ ηR Y)) (toRenameᵗ ι₁) T′)))

  np : NewPair w
  np = newPair Tr p₁ ρ₁ st (⇑ᵗ Tl) (clo q δ₁)
    (subst₂ (clo q δ₁ ⦂_⊑ᴿ_) tlEq trEq (⊢clo (⊨-ren wk↪ᵗ ρ₁ (ok f))))

  -- the bound variables read as the new names
  δs : Interp (suc Δ) (suc Δ′) (suc (ΔL w)) Δ₁
  δs = extPairI (entryᴺ np) (＇ βᴺ np) δ₁

  σs : suc Δ′ ⇒ˢ suc (storeR w)
  σs Y = ＇ toRenameᵗ (keepᵗ ηR) Y

  -- at the new names: the contents of the seals are related at q
  new : ∀ d t → Both d (pairW w np t) lc rc (＇ zero) (＇ zero)
    (X⊑Y {Φ = pair Φ} ↔-here) δs q δ₁
  reveal (new d t) = goes go′
    where
    go′ : ∀ {w′} (e : w′ ⊒ pairW w np t)
      → Goes rv d w′ (renRConv (ρL e) lc) (renRConv (ρS e) rc) _ _
          (X⊑Y {Φ = pair Φ} ↔-here) (δs ↑ᴵ e) q (δ₁ ↑ᴵ e)
    go′ {w′} e k sl sr {Vl} {Vr} vl vr a
        with sealedL-inv
               (from (𝒱-XY d k {Ψ = pair Φ} ↔-here w′ {δs ↑ᴵ e} {Vl} {Vr}) a)
    go′ {w′} e k sl sr vl vr a | W , sbl , b
        with sealᴿ-inv d k w′ {D = renR (ρL e) (ρR e) (clo q δ₁)}
               (sym (coh e zero)) (sym (coh-ty e (⇑ᵗ Tr))) vr b
    go′ {w′} e k sl sr vl vr a | W , sbl , b | W′ , sbr , c =
      lands (proj₁ (unseal⤳ sl vl sbl)) (proj₁ (unseal⤳ sr vr sbr))
        (proj₂ (unseal⤳ sl vl sbl)) (proj₂ (unseal⤳ sr vr sbr)) c
  conceal (new d t) = goes λ {w′} e k sl sr {Vl} {Vr} vl vr a →
    lands (seal⤳ sl) (seal⤳ sr) (vl 《 sealed sl 》) (vr 《 sealed sr 》)
      ((refl , refl) , (sym (coh e zero) , sym (coh-ty e (⇑ᵗ Tr))) , a)

  good : ∀ d t → Good (singleˢ q) d (pairW w np t) lc rc δs δ₁ σs
  onlyV (leftO (good d t)) (only-pair {X = X} o) =
    bothId (idleVar lc (other X)) (idle★ nothing) (agrees λ m e {V} {V′} →
      iff (mvX★ d m _ (only-pair o) o _ _ V V′ refl)
          (mvX★ d m _ o (only-pair o) _ _ V V′ refl))
  pairV (good d t) ↔-here = new d t
  pairV (good d t) (↔-pair {X = X} {Y} x) =
    bothId (idleVar lc (other X))
      (idleVar rc (inj₂ (suc (toRenameᵗ ηR Y) , refl , λ ())))
      (agrees λ m e {V} {V′} →
        iff (mvXY d m _ (↔-pair x) x _ _ V V′ refl)
            (mvXY d m _ x (↔-pair x) _ _ V V′ refl))
  srcR (good d t) zero = refl
  srcR (good d t) (suc Y) = δr₁ Y
  tgtR (good d t) zero =
    trans trEq (cong (renameᵗ (toRenameᵗ ι₁))
      (sym (replaceTy-self zero (⇑ᵗ Tr))))
  tgtR (good d t) (suc Y) =
    trans (δr₁ Y) (cong (renameᵗ (toRenameᵗ ι₁))
      (sym (replaceTy-other {X = zero} (⇑ᵗ Tr) (λ ()))))
  rcΣ (good d t) = Z∋ refl

------------------------------------------------------------------------
-- The left-only instance (`•⊑`)
------------------------------------------------------------------------

-- a new left name for the type argument; its entry holds q
module OnlyInst {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {T} (q : Φ ⊢ T ⊑ ★)
    {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  open Left T f (id↪ᵗ {ΔR w}) public

  no : NewOnly w
  no = newOnly (⇑ᵗ Tl) (clo q δ₁)
    (subst (clo q δ₁ ⦂_⊑ᴿ ★) tlEq (⊢clo (⊨-ren wk↪ᵗ id↪ᵗ (ok f))))

  δs : Interp (suc Δ) Δ′ (suc (ΔL w)) (ΔR w)
  δs = extOnlyI (entryᴼ no) δ₁

  σs : Δ′ ⇒ˢ storeR w
  σs Y = ＇ toRenameᵗ ηR Y

  δr₁ : ∀ Y → δr δ₁ Y ≡ ＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)
  δr₁ Y = trans (δr-ren wk↪ᵗ id↪ᵗ δ Y) (trans (renameTy-id _) (δr≡ f Y))

  new : ∀ d t → Both d (leftW w t) lc nothing (＇ zero) ★
    (X⊑★ {Φ = only Φ} only-here) δs q δ₁
  reveal (new d t) = goes go′
    where
    go′ : ∀ {w′} (e : w′ ⊒ leftW w t)
      → Goes rv d w′ (renRConv (ρL e) lc) nothing _ ★
          (X⊑★ {Φ = only Φ} only-here) (δs ↑ᴵ e) q (δ₁ ↑ᴵ e)
    go′ {w′} e k sl sr {Vl} {Vr} vl vr a
        with sealedL-inv (from
               (𝒱-X★ d k {Ψ = only Φ} only-here w′ {δs ↑ᴵ e} {Vl} {Vr}) a)
    go′ {w′} e k sl sr vl vr a | W , sbl , b =
      lands (proj₁ (unseal⤳ sl vl sbl)) none (proj₂ (unseal⤳ sl vl sbl)) vr b
  conceal (new d t) = goes λ {w′} e k sl sr vl vr a →
    lands (seal⤳ sl) none (vl 《 sealed sl 》) vr ((refl , refl) , a)

  good : ∀ d t → Good (singleOˢ q) d (leftW w t) lc nothing δs δ₁ σs
  onlyV (leftO (good d t)) only-here = new d t
  onlyV (leftO (good d t)) (only-only {X = X} o) =
    bothId (idleVar lc (other X)) (idle★ nothing) (agrees λ m e {V} {V′} →
      iff (mvX★ d m _ (only-only o) o _ _ V V′ refl)
          (mvX★ d m _ o (only-only o) _ _ V V′ refl))
  pairV (good d t) (↔-only {X = X} x) =
    bothId (idleVar lc (other X)) (idleVar nothing tt)
      (agrees λ m e {V} {V′} →
        iff (mvXY d m _ (↔-only x) x _ _ V V′ refl)
            (mvXY d m _ x (↔-only x) _ _ V V′ refl))
  srcR (good d t) = δr₁
  tgtR (good d t) = δr₁
  rcΣ (good d t) = tt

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
tyAppPair d (suc m) {T′ = T′} {A} {B} q p r {w} {ηL} {ηR} {δ} f sL sR
    {Vl} {Vr} vl vr a =
  νPair d m r w P.np (proj₁ tr) vl vr
    (ℰ-at d m (substᵖ (singleˢ q) p) r w₁ refl refl
      (ℰᵍ-≡
        (trans (cong (λ C → cvM rv P.lc sL C _) tyL)
          (cong (λ V → cvM rv P.lc sL _ (V •)) (renameᵗᵐ-id Vl)))
        (trans (cong (λ C → cvM rv P.rc sR C _) tyR)
          (cong (λ V → cvM rv P.rc sR _ (V •)) (renameᵗᵐ-id Vr)))
        (ℰ-conv rv m p (substᵖ (singleˢ q) p) sL sR
          (reveal (revS d (singleˢ q) p (P.good d (proj₁ tr))))
          (ℰ-resp d m p w₁
            (cong (λ δ₀ → extPairI (entryᴺ P.np) (＇ βᴺ P.np) (δ₀ ↑ᴾ P.np))
              (↑ᴵ-refl {w = w} δ))
            (proj₂ tr)))))
  where
  st = proj₂ (proj₂ (proj₂
         (step1 (pre w) (bind (renameᵗ (toRenameᵗ ηR) T′)))))
  module P = PairInst q f st
  tr = to (pair⇔ d (suc m) p w) a (⊒-refl w) (n≤1+n m) P.np
  w₁ = pairW w P.np (proj₁ tr)
  tyL : substᵗ (δl P.δs) A ≡ renameᵗ (toRenameᵗ (keepᵗ ηL)) A
  tyL = var-ty _ (λ { zero → refl ; (suc X) → P.δl₁ X }) A
  tyR : substᵗ P.σs B ≡ renameᵗ (toRenameᵗ (keepᵗ ηR)) B
  tyR = var-ty _ (λ Y → refl) B

-- only the left instantiates: its allocation is counted in `≺`, not in
-- `≻`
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
tyAppOnly d n {A = A} {B} q a z p r {w} {ηL} {ηR} {δ} f sL {Vl} {Vr} vl v =
  alloc d n v
  where
  module O = OnlyInst q f
  tyL : substᵗ (δl O.δs) A ≡ renameᵗ (toRenameᵗ (keepᵗ ηL)) A
  tyL = var-ty _ (λ { zero → refl ; (suc X) → O.δl₁ X }) A

  -- the body at stage m, after the allocation
  body : ∀ d {m n} → m ≤ n → 𝒱 d n (∀⊑ a z p) w δ Vl Vr
    → Σ[ t ∈ Entry (suc (ΔL w)) (ΔR w) ] ℰ d m r (leftW w t) O.δ₁
        ((Vl •) ⟨ rev sL (⇑ᵗ O.Tl) (renameᵗ (toRenameᵗ (keepᵗ ηL)) A) ⟩) Vr
  body d {m} {n} le v with 𝒱→only d n a z p w v (⊒-refl w) le O.no
  body d {m} {n} le v | t , b = t ,
    ℰ-at d m (substᵖ (singleOˢ q) p) r (leftW w t) refl (substᵗ-id B)
      (ℰᵍ-≡
        (trans (cong (λ C → cvM rv O.lc sL C _) tyL)
          (cong (λ V → cvM rv O.lc sL _ (V •)) (renameᵗᵐ-id Vl)))
        (renameᵗᵐ-id Vr)
        (ℰ-conv rv m p (substᵖ (singleOˢ q) p) sL tt
          (reveal (revS d (singleOˢ q) p (O.good d t)))
          (ℰ-resp d m p (leftW w t)
            (cong (λ δ₀ → extOnlyI (entryᴼ O.no) (δ₀ ↑ᴼ O.no))
              (↑ᴵ-refl {w = w} δ))
            b)))

  alloc : ∀ d n → 𝒱 d n (∀⊑ a z p) w δ Vl Vr → ℰ d n r w δ _ Vr
  alloc ≺ zero v = ℰ-zero ≺ r w
  alloc ≺ (suc m) v = νOnly≺ m r w O.no (proj₁ b) vl (proj₂ b)
    where b = body ≺ (n≤1+n m) v
  alloc ≻ n v = νOnly≻ n r w O.no (proj₁ b) vl (proj₂ b)
    where b = body ≻ ≤-refl v
