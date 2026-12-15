module proof.LR.ConvBase where

-- File Charter:
--   * Machinery for the conversion lemma (notes/logrel-dgg.md,
--     Section 6.9, item 5) that does not depend on its hypotheses:
--       - kinds of variables (dead ones, and disjointness);
--       - the right side's conversion, if any, as an optional frame;
--       - sealed values;
--       - at most one pure step on each side, and the stages of an
--         application's step;
--       - renaming the generated conversions inside terms and frames;
--       - the application of a converted function as two binds;
--       - relations that do not read the interpretation.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; s≤s; z≤n;
  _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n; ≤-refl; ≤⇒≤′; ≤′⇒≤; ≤-trans;
  ≤-<-trans; <⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (Env∼; _‼_; X♯; _↪ᵗ_; toRenameᵗ; id↪ᵗ;
  toRenameᵗ-∘; renameEnv∼-preserves)
open import proof.TypeInTermSubst using (toRename-id-eq;
  renameᵗᵐ-preserves-Value)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import Coercion
open import CastTerms using (Term; `_; ƛ_; _·_; Λ_; _⦂∀_[_]; $; _⊕[_]_;
  _⟨_⟩; blame; Value; renameᵗᵐ)
import CastTerms as CT
open import Reduction using (_—→_; β-⇒)
open import proof.LR.Frame using (Frame; cast; app₂; plug; renameFrame)
open import proof.TermRename using (⟪_⟫; _≈ᶜ_)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (ℰᵍ-zero; _⇔_; to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.ConvSyntax

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Dead variables, and how variables of different kinds differ
------------------------------------------------------------------------

infix 4 _∋_dead

data _∋_dead : ∀ {Δ Δ′} → Corr Δ Δ′ → TyVar Δ → Set where
  dead-here : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → dead Φ ∋ zero dead
  dead-pair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X dead → pair Φ ∋ suc X dead
  dead-only : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X dead → only Φ ∋ suc X dead
  dead-dead : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X dead → dead Φ ∋ suc X dead
  dead-gonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {X}
    → Φ ∋ X dead → gonly Φ ∋ suc X dead

↔-functional : ∀ {Φ : Corr Δ Δ′} {X Y Y′}
  → Φ ∋ X ↔ Y → Φ ∋ X ↔ Y′ → Y ≡ Y′
↔-functional ↔-here ↔-here = refl
↔-functional (↔-pair x) (↔-pair y) = cong suc (↔-functional x y)
↔-functional (↔-only x) (↔-only y) = ↔-functional x y
↔-functional (↔-dead x) (↔-dead y) = ↔-functional x y
↔-functional (↔-gonly x) (↔-gonly y) = cong suc (↔-functional x y)

↔-injective : ∀ {Φ : Corr Δ Δ′} {X X′ Y}
  → Φ ∋ X ↔ Y → Φ ∋ X′ ↔ Y → X ≡ X′
↔-injective ↔-here ↔-here = refl
↔-injective (↔-pair x) (↔-pair y) = cong suc (↔-injective x y)
↔-injective (↔-only x) (↔-only y) = cong suc (↔-injective x y)
↔-injective (↔-dead x) (↔-dead y) = cong suc (↔-injective x y)
↔-injective (↔-gonly x) (↔-gonly y) = cong suc (↔-injective x y)

↔-only-⊥ : ∀ {Φ : Corr Δ Δ′} {X Y} → Φ ∋ X ↔ Y → Φ ∋ X only → ⊥
↔-only-⊥ ↔-here ()
↔-only-⊥ (↔-pair x) (only-pair y) = ↔-only-⊥ x y
↔-only-⊥ (↔-only x) (only-only y) = ↔-only-⊥ x y
↔-only-⊥ (↔-dead x) (only-dead y) = ↔-only-⊥ x y
↔-only-⊥ (↔-gonly x) (only-gonly y) = ↔-only-⊥ x y

↔-dead-⊥ : ∀ {Φ : Corr Δ Δ′} {X Y} → Φ ∋ X ↔ Y → Φ ∋ X dead → ⊥
↔-dead-⊥ ↔-here ()
↔-dead-⊥ (↔-pair x) (dead-pair y) = ↔-dead-⊥ x y
↔-dead-⊥ (↔-only x) (dead-only y) = ↔-dead-⊥ x y
↔-dead-⊥ (↔-dead x) (dead-dead y) = ↔-dead-⊥ x y
↔-dead-⊥ (↔-gonly x) (dead-gonly y) = ↔-dead-⊥ x y

only-dead-⊥ : ∀ {Φ : Corr Δ Δ′} {X} → Φ ∋ X only → Φ ∋ X dead → ⊥
only-dead-⊥ only-here ()
only-dead-⊥ (only-pair x) (dead-pair y) = only-dead-⊥ x y
only-dead-⊥ (only-only x) (dead-only y) = only-dead-⊥ x y
only-dead-⊥ (only-dead x) (dead-dead y) = only-dead-⊥ x y
only-dead-⊥ (only-gonly x) (dead-gonly y) = only-dead-⊥ x y

------------------------------------------------------------------------
-- The right side's conversion
------------------------------------------------------------------------

-- the right side's conversion, if any: its store variable and
-- representation
RConv : TyCtx → Set
RConv Θ = Maybe (TyVar Θ × Ty Θ)

renRConv : ∀ {Θ Θ′} → Θ ↪ᵗ Θ′ → RConv Θ → RConv Θ′
renRConv ρ nothing = nothing
renRConv ρ (just (α′ , R)) =
  just (toRenameᵗ ρ α′ , renameᵗ (toRenameᵗ ρ) R)

-- the mode of the right side's conversion
RSpot : ∀ {Θ} → RConv Θ → Set
RSpot nothing = ⊤
RSpot (just (α′ , R)) = Spot α′

renRS : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) → RSpot rc
  → RSpot (renRConv ρ rc)
renRS ρ nothing tt = tt
renRS ρ (just (α′ , R)) s′ = renₛ ρ s′

flipRS : ∀ {Θ} (rc : RConv Θ) → RSpot rc → RSpot rc
flipRS nothing tt = tt
flipRS (just (α′ , R)) s′ = flipₛ s′

-- the frames of the right side's reveal and conceal at the type B
revFrame : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → MFrame Θ
revFrame nothing tt B = nothing
revFrame (just (α′ , R)) s′ B = just (cast (rev s′ R B))

conFrame : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → MFrame Θ
conFrame nothing tt B = nothing
conFrame (just (α′ , R)) s′ B = just (cast (con s′ R B))

revM : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → Term Θ → Term Θ
revM rc s′ B V = mplug (revFrame rc s′ B) V

conM : ∀ {Θ} (rc : RConv Θ) → RSpot rc → Ty Θ → Term Θ → Term Θ
conM rc s′ B V = mplug (conFrame rc s′ B) V

-- the stages at which a conceal is needed: below N when the counted
-- side converts, up to N otherwise (`≻`, the right not converting)
ConB : ∀ {Θ} → Dir → RConv Θ → ℕ → ℕ → Set
ConB ≺ rc k N = k < N
ConB ≻ nothing k N = k ≤ N
ConB ≻ (just c) k N = k < N

------------------------------------------------------------------------
-- Sealed values
------------------------------------------------------------------------

sealedL : TyVar ΘL → Ty ΘL → (Term ΘL → Term ΘR → Set)
  → Term ΘL → Term ΘR → Set
sealedL α R P (W ⟨ s ⟩) Vr = IsSeal α R s × P W Vr
sealedL α R P Vl Vr = ⊥

sealedR : TyVar ΘR → Ty ΘR → (Term ΘL → Term ΘR → Set)
  → Term ΘL → Term ΘR → Set
sealedR α R P Vl (W ⟨ s ⟩) = IsSeal α R s × P Vl W
sealedR α R P Vl Vr = ⊥

-- V is W sealed with α at R, at some mode
SealedBy : ∀ {Θ} → TyVar Θ → Ty Θ → Term Θ → Term Θ → Set
SealedBy {Θ} α R V W =
  Σ[ μ ∈ Env∼ Θ ] Σ[ m ∈ μ ‼ α ≡ X♯ ] (V ≡ W ⟨ _♯_ {μ = μ} α R ⦃ m ⦄ ⟩)

sealedL-inv : ∀ {α : TyVar ΘL} {R} {P : Term ΘL → Term ΘR → Set} {Vl Vr}
  → sealedL α R P Vl Vr → Σ[ W ∈ Term ΘL ] (SealedBy α R Vl W × P W Vr)
sealedL-inv {Vl = _⟨_⟩ W {μ} (_♯_ X R′ ⦃ m ⦄)} ((refl , refl) , r) =
  W , (μ , m , refl) , r
sealedL-inv {Vl = W ⟨ id a₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ c₀ ↦ d₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ∀ᶜ c₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ c₀ ! ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ？ c₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ inst_ c₀ h₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ gen_ c₀ h₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ bot-elim ⟩} (() , r)
sealedL-inv {Vl = W ⟨ bot-intro ⟩} (() , r)
sealedL-inv {Vl = W ⟨ _♭_ X₀ R₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ∀♯ c₀ ⟩} (() , r)
sealedL-inv {Vl = ` x} ()
sealedL-inv {Vl = ƛ M} ()
sealedL-inv {Vl = L · M} ()
sealedL-inv {Vl = Λ M} ()
sealedL-inv {Vl = L ⦂∀ C [ T ]} ()
sealedL-inv {Vl = $ κ} ()
sealedL-inv {Vl = L ⊕[ op ] M} ()
sealedL-inv {Vl = blame} ()

sealedR-inv : ∀ {α : TyVar ΘR} {R} {P : Term ΘL → Term ΘR → Set} {Vl Vr}
  → sealedR α R P Vl Vr → Σ[ W ∈ Term ΘR ] (SealedBy α R Vr W × P Vl W)
sealedR-inv {Vr = _⟨_⟩ W {μ} (_♯_ X R′ ⦃ m ⦄)} ((refl , refl) , r) =
  W , (μ , m , refl) , r
sealedR-inv {Vr = W ⟨ id a₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ c₀ ↦ d₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ∀ᶜ c₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ c₀ ! ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ？ c₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ inst_ c₀ h₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ gen_ c₀ h₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ bot-elim ⟩} (() , r)
sealedR-inv {Vr = W ⟨ bot-intro ⟩} (() , r)
sealedR-inv {Vr = W ⟨ _♭_ X₀ R₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ∀♯ c₀ ⟩} (() , r)
sealedR-inv {Vr = ` x} ()
sealedR-inv {Vr = ƛ M} ()
sealedR-inv {Vr = L · M} ()
sealedR-inv {Vr = Λ M} ()
sealedR-inv {Vr = L ⦂∀ C [ T ]} ()
sealedR-inv {Vr = $ κ} ()
sealedR-inv {Vr = L ⊕[ op ] M} ()
sealedR-inv {Vr = blame} ()

value-sealed : ∀ {W : Term Δ} {μ : Env∼ Δ} {A B} {s : μ ⊢ A ⇝ B}
  → Value (W ⟨ s ⟩) → Value W
value-sealed (v CT.《 i 》) = v

-- the stage of a left-only leaf's contents: one down in `≺`, the same
-- in `≻`
onlyStage : Dir → ℕ → ℕ
onlyStage ≺ k = pred k
onlyStage ≻ k = k

-- the strict bound for sealing, inclusive for a left-only `≻` leaf
onlyBelow : Dir → ℕ → ℕ → Set
onlyBelow ≺ k N = k < N
onlyBelow ≻ k N = k ≤ N

------------------------------------------------------------------------
-- Sealed values under equal names, representations and relations
------------------------------------------------------------------------

sealedL-map : ∀ {α α′ : TyVar ΘL} {R R′}
    {P P′ : Term ΘL → Term ΘR → Set} {Vl Vr}
  → α ≡ α′ → R ≡ R′ → (∀ {W V} → P W V → P′ W V)
  → sealedL α R P Vl Vr → sealedL α′ R′ P′ Vl Vr
sealedL-map refl refl f s with sealedL-inv s
sealedL-map {P′ = P′} {Vr = Vr} refl refl f s | W , (μ , m , eq) , r =
  subst (λ V → sealedL _ _ P′ V Vr) (sym eq) ((refl , refl) , f r)

sealedR-map : ∀ {α α′ : TyVar ΘR} {R R′}
    {P P′ : Term ΘL → Term ΘR → Set} {Vl Vr}
  → α ≡ α′ → R ≡ R′ → (∀ {W V} → P W V → P′ W V)
  → sealedR α R P Vl Vr → sealedR α′ R′ P′ Vl Vr
sealedR-map refl refl f s with sealedR-inv s
sealedR-map {P′ = P′} {Vl = Vl} refl refl f s | W , (μ , m , eq) , r =
  subst (λ V → sealedR _ _ P′ Vl V) (sym eq) ((refl , refl) , f r)

------------------------------------------------------------------------
-- At most one pure step on each side
------------------------------------------------------------------------

ℰ-≡ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) {Ml Ml′ Mr Mr′}
  → Ml ≡ Ml′ → Mr ≡ Mr′ → ℰ d n p w δ Ml Mr → ℰ d n p w δ Ml′ Mr′
ℰ-≡ d n p w δ refl refl r = r

-- the expression relation at stage zero
ℰ-zero : ∀ d {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr} → ℰ d zero p w δ Ml Mr
ℰ-zero d p w {δ} = ℰᵍ-zero d w {VR = λ le w′ e → 𝒱≤ d le p w′ (δ ↑ᴵ e)}

infix 2 _—→?_

data _—→?_ {Δ} : Term Δ → Term Δ → Set where
  stay : ∀ {M} → M —→? M
  step : ∀ {M N} → M —→ N → M —→? N

-- the left is already a value
ℰ-stepR? : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} → GoodI δ
  → ∀ {Vl Mr Vr} → Mr —→? Vr → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → ℰ d n p w δ Vl Mr
ℰ-stepR? d n p w g stay vl vr r = ℰ-value d n p w vl vr r
ℰ-stepR? ≺ n p w g (step s) vl vr r =
  ℰ-stepR ≺ n p w s (ℰ-value ≺ n p w vl vr r)
ℰ-stepR? ≻ zero p w g (step s) vl vr r = ℰ-zero ≻ p w
ℰ-stepR? ≻ (suc k) p w g (step s) vl vr r =
  ℰ-stepR ≻ k p w s (ℰ-value ≻ k p w vl vr (𝒱-down ≻ (n≤1+n k) p w g r))

ℰ-steps? : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} → GoodI δ
  → ∀ {Ml Mr Vl Vr} → Ml —→? Vl → Mr —→? Vr → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → ℰ d n p w δ Ml Mr
ℰ-steps? d n p w g stay sr vl vr r = ℰ-stepR? d n p w g sr vl vr r
ℰ-steps? ≺ zero p w g (step s) sr vl vr r = ℰ-zero ≺ p w
ℰ-steps? ≺ (suc k) p w g (step s) sr vl vr r =
  ℰ-stepL ≺ k p w s
    (ℰ-stepR? ≺ k p w g sr vl vr (𝒱-down ≺ (n≤1+n k) p w g r))
ℰ-steps? ≻ n p w g (step s) sr vl vr r =
  ℰ-stepL ≻ n p w s (ℰ-stepR? ≻ n p w g sr vl vr r)

------------------------------------------------------------------------
-- Renaming the coercions of a reveal and of a conceal
------------------------------------------------------------------------

module _ {Θ Θ′ : TyCtx} (ρ : Θ ↪ᵗ Θ′) where

  private
    ρv = toRenameᵗ ρ
    inj = toRenameᵗ-injective ρ

  rev-ren : ∀ {α : TyVar Θ} (s : Spot α) R (σ : Δ ⇒ˢ Θ) A
    → renameᵐ⇝ ρ (rev s R (substᵗ σ A))
      ≈ᶜ rev (renₛ ρ s) (renameᵗ ρv R) (substᵗ (λ Z → renameᵗ ρv (σ Z)) A)
  rev-ren {α = α} s R σ A =
    trans (〖〗-rename ρv inj (renameEnv∼-preserves ρ (spotᵐ s)) α R
            (substᵗ σ A) (spot‼ s))
      (cong (λ B → ⟪ rev (renₛ ρ s) (renameᵗ ρv R) B ⟫)
        (renameᵗ-subst ρv σ A))

  con-ren : ∀ {α : TyVar Θ} (s : Spot α) R (σ : Δ ⇒ˢ Θ) A
    → renameᵐ⇝ ρ (con s R (substᵗ σ A))
      ≈ᶜ con (renₛ ρ s) (renameᵗ ρv R) (substᵗ (λ Z → renameᵗ ρv (σ Z)) A)
  con-ren {α = α} s R σ A =
    trans (makeConceal-rename ρv inj (renameEnv∼-preserves ρ (spotᵐ s)) α R
            (substᵗ σ A) (spot‼ s))
      (cong (λ B → ⟪ con (renₛ ρ s) (renameᵗ ρv R) B ⟫)
        (renameᵗ-subst ρv σ A))

  revM-ren : ∀ (rc : RConv Θ) s′ (σ : Δ ⇒ˢ Θ) A (V : Term Θ)
    → renameᵗᵐ ρ (revM rc s′ (substᵗ σ A) V)
      ≡ revM (renRConv ρ rc) (renRS ρ rc s′)
          (substᵗ (λ Z → renameᵗ ρv (σ Z)) A) (renameᵗᵐ ρ V)
  revM-ren nothing tt σ A V = refl
  revM-ren (just (α′ , R)) s′ σ A V = ⟨⟩-pk (rev-ren s′ R σ A)

  conM-ren : ∀ (rc : RConv Θ) s′ (σ : Δ ⇒ˢ Θ) A (V : Term Θ)
    → renameᵗᵐ ρ (conM rc s′ (substᵗ σ A) V)
      ≡ conM (renRConv ρ rc) (renRS ρ rc s′)
          (substᵗ (λ Z → renameᵗ ρv (σ Z)) A) (renameᵗᵐ ρ V)
  conM-ren nothing tt σ A V = refl
  conM-ren (just (α′ , R)) s′ σ A V = ⟨⟩-pk (con-ren s′ R σ A)

  revFrame-ren : ∀ (rc : RConv Θ) s′ (σ : Δ ⇒ˢ Θ) A (V : Term Θ′)
    → mplug (renameMFrame ρ (revFrame rc s′ (substᵗ σ A))) V
      ≡ revM (renRConv ρ rc) (renRS ρ rc s′)
          (substᵗ (λ Z → renameᵗ ρv (σ Z)) A) V
  revFrame-ren nothing tt σ A V = refl
  revFrame-ren (just (α′ , R)) s′ σ A V = ⟨⟩-pk (rev-ren s′ R σ A)

  conFrame-ren : ∀ (rc : RConv Θ) s′ (σ : Δ ⇒ˢ Θ) A (V : Term Θ′)
    → mplug (renameMFrame ρ (conFrame rc s′ (substᵗ σ A))) V
      ≡ conM (renRConv ρ rc) (renRS ρ rc s′)
          (substᵗ (λ Z → renameᵗ ρv (σ Z)) A) V
  conFrame-ren nothing tt σ A V = refl
  conFrame-ren (just (α′ , R)) s′ σ A V = ⟨⟩-pk (con-ren s′ R σ A)

------------------------------------------------------------------------
-- Applications of converted functions
------------------------------------------------------------------------

-- the argument, the application, and the conversion of the result
app-core : ∀ d s {Φ : Corr Δ Δ′} {A A′ B B′} (p : Φ ⊢ A ⊑ A′)
    (q : Φ ⊢ B ⊑ B′) w {δ₁ δ₂ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {Vl Vr Ul Ur} (vl : Value Vl) (vr : Value Vr)
    (FL : MFrame (ΔL w)) (FR : MFrame (storeR w))
  → Typedᴿ w (substᵗ (δr δ₁) A′) Ur
  → ℰ d s p w δ₁ Ul Ur
  → funRel d s p q w δ₁ Vl Vr
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ₁ ↑ᴵ e) Ql Qr
       → ℰ d k q w′ (δ₂ ↑ᴵ e) (mplug (renameMFrame (ρL e) FL) Ql)
           (mplug (renameMFrame (ρS e) FR) Qr))
  → ℰ d s q w δ₂ (mplug FL (Vl · Ul)) (mplug FR (Vr · Ur))
app-core d s {A′ = A′} p q w {δ₁} {δ₂} vl vr FL FR tU inner f K =
  ℰ-bind₂ d s q q w {δ₁ = δ₁} {δ₂ = δ₂} FL FR
    (ℰ-bind₂ᵀ d s p q w {δ₁ = δ₁} {δ₂ = δ₁}
      (just (app₂ _ vl)) (just (app₂ _ vr)) tU inner K₁)
    K
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Pl Pr} → Value Pl → Value Pr
    → 𝒱 d k p w′ (δ₁ ↑ᴵ e) Pl Pr
    → Typedᴿ w′ (substᵗ (δr (δ₁ ↑ᴵ e)) A′) Pr → _
  K₁ e {k} k≤s {Pl} {Pr} pl pr r tP =
    ℰᵍ-map d k _
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d (≤′-trans le′ (≤⇒≤′ k≤s)) le′ q w″)
      (f e (≤⇒≤′ k≤s) Pl Pr pl pr (𝒱≤-cast d ≤′-refl (≤⇒≤′ k≤s) p _ r)
        tP)

-- a right step exactly when the right converts
RStep : ∀ {Θ} → RConv Θ → Term Θ → Term Θ → Set
RStep nothing M M′ = M ≡ M′
RStep (just c) M M′ = M —→ M′

-- the stages of an application's step: the counted side steps, unless
-- in `≻` the right does not convert
ℰ-app-steps : ∀ d {n N} {Φ : Corr Δ Δ′} {B B′} (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (rc : RConv (storeR w))
    {Ml Ml′ Mr Mr′}
  → n ≤ N → Ml —→ Ml′ → RStep rc Mr Mr′
  → (∀ {s} → s ≤ n → ConB d rc s N → ℰ d s q w δ Ml′ Mr′)
  → ℰ d n q w δ Ml Mr
ℰ-app-steps ≺ {zero} q w rc le sl sr k = ℰ-zero ≺ q w
ℰ-app-steps ≺ {suc n} q w nothing le sl refl k =
  ℰ-stepL ≺ n q w sl (k (n≤1+n n) le)
ℰ-app-steps ≺ {suc n} q w (just c) le sl sr k =
  ℰ-stepL ≺ n q w sl (ℰ-stepR ≺ n q w sr (k (n≤1+n n) le))
ℰ-app-steps ≻ {n} q w nothing le sl refl k =
  ℰ-stepL ≻ n q w sl (k ≤-refl le)
ℰ-app-steps ≻ {zero} q w (just c) le sl sr k = ℰ-zero ≻ q w
ℰ-app-steps ≻ {suc n} q w (just c) le sl sr k =
  ℰ-stepL ≻ (suc n) q w sl (ℰ-stepR ≻ n q w sr (k (n≤1+n n) le))

-- the right's application of a converted function, when it converts
rightApp : ∀ {Θ} (rc : RConv Θ) s′ {A B} {Vr Ur : Term Θ}
  → Value Vr → Value Ur
  → RStep rc (revM rc s′ (A ⇒ B) Vr · Ur)
      (mplug (revFrame rc s′ B) (Vr · conM rc (flipRS rc s′) A Ur))
rightApp nothing tt vr ur = refl
rightApp (just (α′ , R)) s′ vr ur = β-⇒ vr ur

rightAppC : ∀ {Θ} (rc : RConv Θ) s′ {A B} {Vr Ur : Term Θ}
  → Value Vr → Value Ur
  → RStep rc (conM rc s′ (A ⇒ B) Vr · Ur)
      (mplug (conFrame rc s′ B) (Vr · revM rc (flipRS rc s′) A Ur))
rightAppC nothing tt vr ur = refl
rightAppC (just (α′ , R)) s′ vr ur = β-⇒ vr ur

ConB-ren : ∀ {Θ Θ′} d (ρ : Θ ↪ᵗ Θ′) (rc : RConv Θ) {k N}
  → ConB d rc k N → ConB d (renRConv ρ rc) k N
ConB-ren ≺ ρ rc cb = cb
ConB-ren ≻ ρ nothing cb = cb
ConB-ren ≻ ρ (just c) cb = cb

ConB-down : ∀ {Θ} d (rc : RConv Θ) {k n N} → k ≤ n
  → ConB d rc n N → ConB d rc k N
ConB-down ≺ rc le cb = ≤-<-trans le cb
ConB-down ≻ nothing le cb = ≤-trans le cb
ConB-down ≻ (just c) le cb = ≤-<-trans le cb

ConB-≤ : ∀ {Θ} d (rc : RConv Θ) {k N} → ConB d rc k N → k ≤ N
ConB-≤ ≺ rc cb = <⇒≤ cb
ConB-≤ ≻ nothing cb = cb
ConB-≤ ≻ (just c) cb = <⇒≤ cb

------------------------------------------------------------------------
-- Relations that do not read the interpretation
------------------------------------------------------------------------

module _ {Φ : Corr Δ Δ′} {w : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {Vl Vr} where

  ★★-δ : ∀ d n → 𝒱 d n (★⊑★ {Φ = Φ}) w δ Vl Vr
    → 𝒱 d n (★⊑★ {Φ = Φ}) w δ′ Vl Vr
  ★★-δ ≺ n r = r
  ★★-δ ≻ zero r = r
  ★★-δ ≻ (suc k) r = r

  ι★-δ : ∀ d n {ι} → 𝒱 d n (ι⊑★ {Φ = Φ} {ι = ι}) w δ Vl Vr
    → 𝒱 d n (ι⊑★ {Φ = Φ} {ι = ι}) w δ′ Vl Vr
  ι★-δ ≺ n r = r
  ι★-δ ≻ zero r = r
  ι★-δ ≻ (suc k) r = r

  ιι-δ : ∀ d n {ι} → 𝒱 d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ Vl Vr
    → 𝒱 d n (ι⊑ι {Φ = Φ} {ι = ι}) w δ′ Vl Vr
  ιι-δ ≺ n r = r
  ιι-δ ≻ n r = r

-- the right side of `⇒⊑★`: a function injected into `★`
funStar-map : ∀ {d n} {Φ : Corr Δ Δ′} {A B} {p : Φ ⊢ A ⊑ ★} {q : Φ ⊢ B ⊑ ★}
    {w} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vl′ Vr}
  → (∀ {Wr} → Value Wr → funRel d n p q w δ Vl Wr
       → funRel d n p q w δ′ Vl′ Wr)
  → Value Vr → funStar d n p q w δ Vl Vr → funStar d n p q w δ′ Vl′ Vr
funStar-map f (v CT.《 i 》) (inj , r) = inj , f v r
funStar-map f (CT.ƛ N) ()
funStar-map f (CT.Λ v) ()
funStar-map f (CT.$ k) ()

