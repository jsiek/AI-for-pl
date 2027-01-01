module proof.LR.InterpProps where

-- File Charter:
--   * The relations respect equal interpretations by `refl`.
--   * The expression closure is monotone in its value relation
--     (`ℰᵍ-map`).
--   * Sealed values: a value sealed at α on the left or on the right
--     (`sealedL`, `sealedR`) is a seal around related contents.
--   * The value relation at a variable is its entry's (`𝒱-XY`, `𝒱-X★`).

open import Data.Nat using (ℕ; suc; _≤′_; zero; _≤_)
open import Data.Product using (_,_; Σ-syntax; _×_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong)
open import Types
open import Consistency using (_↪ᵗ_; Env∼; _‼_; X♯)
open import CastTerms using (`_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•; $; _⊕[_]_; _⟨_⟩;
  blame; Term; Value)
open import Reduction using (StoreChanges)
open import Data.Fin using (zero; suc)
open import Coercion
import CastTerms as CT
open import proof.LR.Precision
open import proof.LR.Iff using (from; to; _⇔_; ⇔-id)
open import proof.LR.Relation
open import proof.LR.RuntimeImprecision
open import proof.LR.World
open import proof.LR.ConvSyntax

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Sealed values
------------------------------------------------------------------------

sealedL : TyVar ΘL → Ty ΘL → (Term ΘL → Term ΘR → Set₁)
  → Term ΘL → Term ΘR → Set₁
sealedL α R P (W ⟨ s ⟩) Vr = IsSeal α R s × P W Vr
sealedL α R P Vl Vr = ⊥₁

sealedR : TyVar ΘR → Ty ΘR → (Term ΘL → Term ΘR → Set₁)
  → Term ΘL → Term ΘR → Set₁
sealedR α R P Vl (W ⟨ s ⟩) = IsSeal α R s × P Vl W
sealedR α R P Vl Vr = ⊥₁

-- V is W sealed with α at R, at some mode
SealedBy : ∀ {Θ} → TyVar Θ → Ty Θ → Term Θ → Term Θ → Set
SealedBy {Θ} α R V W =
  Σ[ μ ∈ Env∼ Θ ] Σ[ m ∈ μ ‼ α ≡ X♯ ] (V ≡ W ⟨ _♯_ {μ = μ} α R ⦃ m ⦄ ⟩)

sealedL-inv : ∀ {α : TyVar ΘL} {R} {P : Term ΘL → Term ΘR → Set₁} {Vl Vr}
  → sealedL α R P Vl Vr → Σ[ W ∈ Term ΘL ] (SealedBy α R Vl W × P W Vr)
sealedL-inv {Vl = _⟨_⟩ W {μ} (_♯_ X R′ ⦃ m ⦄)} ((refl , refl) , r) =
  W , (μ , m , refl) , r
sealedL-inv {Vl = W ⟨ id a₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ c₀ ↦ d₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ∀ᶜ c₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ c₀ ! ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ？ c₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ ν̅ᶜ_ c₀ h₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ νᶜ_ c₀ h₀ ⟩} (() , r)
sealedL-inv {Vl = W ⟨ bot-elim ⟩} (() , r)
sealedL-inv {Vl = W ⟨ bot-intro ⟩} (() , r)
sealedL-inv {Vl = W ⟨ _♭_ X₀ R₀ ⟩} (() , r)
sealedL-inv {Vl = ` x} ()
sealedL-inv {Vl = ƛ M} ()
sealedL-inv {Vl = L · M} ()
sealedL-inv {Vl = Λ M} ()
sealedL-inv {Vl = ν:= T ∙ L ⟨ c ⟩} ()
sealedL-inv {Vl = V •} ()
sealedL-inv {Vl = $ κ} ()
sealedL-inv {Vl = L ⊕[ op ] M} ()
sealedL-inv {Vl = blame} ()

sealedR-inv : ∀ {α : TyVar ΘR} {R} {P : Term ΘL → Term ΘR → Set₁} {Vl Vr}
  → sealedR α R P Vl Vr → Σ[ W ∈ Term ΘR ] (SealedBy α R Vr W × P Vl W)
sealedR-inv {Vr = _⟨_⟩ W {μ} (_♯_ X R′ ⦃ m ⦄)} ((refl , refl) , r) =
  W , (μ , m , refl) , r
sealedR-inv {Vr = W ⟨ id a₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ c₀ ↦ d₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ∀ᶜ c₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ c₀ ! ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ？ c₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ ν̅ᶜ_ c₀ h₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ νᶜ_ c₀ h₀ ⟩} (() , r)
sealedR-inv {Vr = W ⟨ bot-elim ⟩} (() , r)
sealedR-inv {Vr = W ⟨ bot-intro ⟩} (() , r)
sealedR-inv {Vr = W ⟨ _♭_ X₀ R₀ ⟩} (() , r)
sealedR-inv {Vr = ` x} ()
sealedR-inv {Vr = ƛ M} ()
sealedR-inv {Vr = L · M} ()
sealedR-inv {Vr = Λ M} ()
sealedR-inv {Vr = ν:= T ∙ L ⟨ c ⟩} ()
sealedR-inv {Vr = V •} ()
sealedR-inv {Vr = $ κ} ()
sealedR-inv {Vr = L ⊕[ op ] M} ()
sealedR-inv {Vr = blame} ()

value-sealed : ∀ {W : Term Δ} {μ : Env∼ Δ} {A B} {s : μ ⊢ A ⇝ B}
  → Value (W ⟨ s ⟩) → Value W
value-sealed (v CT.《 i 》) = v

------------------------------------------------------------------------
-- Interpretations that agree
------------------------------------------------------------------------

-- equal interpretations agree
-- equal entries stay equal along a renaming of the two scopes
leaf-ren≡ : ∀ {Δ₁ Δ₁′ Δ₂ Δ₂′ ΘL ΘR ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′)
    (σR : ΘR ↪ᵗ ΘR′) (δ₁ : Interp Δ₁ Δ₁′ ΘL ΘR) (δ₂ : Interp Δ₂ Δ₂′ ΘL ΘR)
    {X₁ X₂} → leaf δ₁ X₁ ≡ leaf δ₂ X₂
  → leaf (renI σL σR δ₁) X₁ ≡ leaf (renI σL σR δ₂) X₂
leaf-ren≡ σL σR δ₁ δ₂ eq = trans (leaf-ren σL σR δ₁ _)
  (trans (cong (renE σL σR) eq) (sym (leaf-ren σL σR δ₂ _)))

leaf≡ : {δ δ′ : Interp Δ Δ′ ΘL ΘR} → δ ≡ δ′ → ∀ X → leaf δ X ≡ leaf δ′ X
leaf≡ refl X = refl

δr≡ : {δ δ′ : Interp Δ Δ′ ΘL ΘR} → δ ≡ δ′ → ∀ Y → δr δ Y ≡ δr δ′ Y
δr≡ refl Y = refl

δl≡ : {δ δ′ : Interp Δ Δ′ ΘL ΘR} → δ ≡ δ′ → ∀ X → δl δ X ≡ δl δ′ X
δl≡ refl X = refl

renI-≡ : ∀ {ΘL′ ΘR′} {σL σL′ : ΘL ↪ᵗ ΘL′} {σR σR′ : ΘR ↪ᵗ ΘR′}
  → σL ≡ σL′ → σR ≡ σR′ → (δ : Interp Δ Δ′ ΘL ΘR)
  → renI σL σR δ ≡ renI σL′ σR′ δ
renI-≡ refl refl δ = refl

------------------------------------------------------------------------
-- The variable clauses, as one predicate
------------------------------------------------------------------------

-- the left value is sealed at e's name, and the contents are related.
-- The clauses of `𝒱` and `star` at a variable say this; they match
-- on the left term, so each lemma goes by its shape.
SealedAt : Dir → ℕ → (w : World) → Entry (ΔL w) (ΔR w) → Rel w
SealedAt d n w e = sealedL (name e) (conTy e) (𝒱ᴿ d n w (content e))

-- a paired variable
𝒱-XY : ∀ d n {Ψ : Corr Δ Δ′} {X Y} (x : Ψ ∋ X ↔ Y) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → SealedAt d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑Y x) w δ V V′
𝒱-XY d n x w {V = V ⟨ s ⟩} = ⇔-id
𝒱-XY d n x w {V = ` z} = ⇔-id
𝒱-XY d n x w {V = ƛ M} = ⇔-id
𝒱-XY d n x w {V = L · M} = ⇔-id
𝒱-XY d n x w {V = Λ M} = ⇔-id
𝒱-XY d n x w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-XY d n x w {V = V •} = ⇔-id
𝒱-XY d n x w {V = $ κ} = ⇔-id
𝒱-XY d n x w {V = L ⊕[ op ] M} = ⇔-id
𝒱-XY d n x w {V = blame} = ⇔-id

-- a left-only variable
𝒱-X★ : ∀ d n {Ψ : Corr Δ Δ′} {X} (o : Ψ ∋ X only) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → SealedAt d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑★ o) w δ V V′
𝒱-X★ d n o w {V = V ⟨ s ⟩} = ⇔-id
𝒱-X★ d n o w {V = ` z} = ⇔-id
𝒱-X★ d n o w {V = ƛ M} = ⇔-id
𝒱-X★ d n o w {V = L · M} = ⇔-id
𝒱-X★ d n o w {V = Λ M} = ⇔-id
𝒱-X★ d n o w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-X★ d n o w {V = V •} = ⇔-id
𝒱-X★ d n o w {V = $ κ} = ⇔-id
𝒱-X★ d n o w {V = L ⊕[ op ] M} = ⇔-id
𝒱-X★ d n o w {V = blame} = ⇔-id

-- a value tagged at the left name X
star-X : ∀ d n w X {V V′}
  → SealedAt d n w (tag w X) V V′ ⇔ starGround d n w (＇ X) V V′
star-X d n w X {V = V ⟨ s ⟩} = ⇔-id
star-X d n w X {V = ` z} = ⇔-id
star-X d n w X {V = ƛ M} = ⇔-id
star-X d n w X {V = L · M} = ⇔-id
star-X d n w X {V = Λ M} = ⇔-id
star-X d n w X {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
star-X d n w X {V = V •} = ⇔-id
star-X d n w X {V = $ κ} = ⇔-id
star-X d n w X {V = L ⊕[ op ] M} = ⇔-id
star-X d n w X {V = blame} = ⇔-id

------------------------------------------------------------------------
-- The relations at equal interpretations, entries, types and terms
------------------------------------------------------------------------

𝒱-resp : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → δ ≡ δ′ → 𝒱 d n p w δ Vl Vr → 𝒱 d n p w δ′ Vl Vr
𝒱-resp d n p w refl r = r

ℰ-resp : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → δ ≡ δ′ → ℰ d n p w δ Ml Mr → ℰ d n p w δ′ Ml Mr
ℰ-resp d n p w refl r = r

entry-≡ : ∀ d n w {l l′ : Entry (ΔL w) (ΔR w)} {Vl Vr}
  → l ≡ l′ → SealedAt d n w l Vl Vr → SealedAt d n w l′ Vl Vr
entry-≡ d n w refl r = r

-- variables whose leaves are equal relate the same values
mvXY : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} w
    {Z₁ Y₁ Z₂ Y₂} (x₁ : Φ₁ ∋ Z₁ ↔ Y₁) (x₂ : Φ₂ ∋ Z₂ ↔ Y₂)
    (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    V V′
  → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
  → 𝒱 d m (X⊑Y x₁) w δ₁ V V′ → 𝒱 d m (X⊑Y x₂) w δ₂ V V′
mvXY d m w x₁ x₂ δ₁ δ₂ V V′ eq a =
  to (𝒱-XY d m x₂ w {δ₂} {V} {V′})
    (entry-≡ d m w {Vl = V} {V′} eq (from (𝒱-XY d m x₁ w {δ₁} {V} {V′}) a))

mvX★ : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′} w
    {Z₁ Z₂} (o₁ : Φ₁ ∋ Z₁ only) (o₂ : Φ₂ ∋ Z₂ only)
    (δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)) (δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w))
    V V′
  → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
  → 𝒱 d m (X⊑★ o₁) w δ₁ V V′ → 𝒱 d m (X⊑★ o₂) w δ₂ V V′
mvX★ d m w o₁ o₂ δ₁ δ₂ V V′ eq a =
  to (𝒱-X★ d m o₂ w {δ₂} {V} {V′})
    (entry-≡ d m w {Vl = V} {V′} eq (from (𝒱-X★ d m o₁ w {δ₁} {V} {V′}) a))

Typedᴿ-≡ : ∀ {w : World} {T T′ : Ty (ΔR w)} {V}
  → T ≡ T′ → Typedᴿ w T V → Typedᴿ w T′ V
Typedᴿ-≡ refl t = t

Typedᴿ-resp : ∀ {w : World} {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (A′ : Ty Δ′) {V} → δ ≡ δ′
  → Typedᴿ w (substᵗ (δr δ) A′) V → Typedᴿ w (substᵗ (δr δ′) A′) V
Typedᴿ-resp A′ refl t = t

------------------------------------------------------------------------
-- The expression closure is monotone in its value relation
------------------------------------------------------------------------

Arrive-map : ∀ {ΔL′ ΔR′} {n n′ : ℕ} {w : World}
    {χsL : StoreChanges (ΔL w) ΔL′} {χsR : StoreChanges (storeR w) ΔR′}
    {VR VR′ : VRel n w} {le : n′ ≤′ n} {Vl Vr}
  → (∀ {n″} (le′ : n″ ≤′ n) w′ (e : w′ ⊒ w) V V′
       → VR le′ w′ e V V′ → VR′ le′ w′ e V V′)
  → Arrive n n′ w χsL χsR VR le Vl Vr
  → Arrive n n′ w χsL χsR VR′ le Vl Vr
Arrive-map f (Δ′ , p′ , ρ , st , tags , ok , v) =
  Δ′ , p′ , ρ , st , tags , ok , f _ _ _ _ _ v

ℰᵍ-map : ∀ d n w {VR VR′ : VRel n w}
  → (∀ {n′} (le : n′ ≤′ n) w′ (e : w′ ⊒ w) V V′
       → VR le w′ e V V′ → VR′ le w′ e V V′)
  → ∀ {Ml Mr} → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR′ Ml Mr
ℰᵍ-map ≺ n w f (inj₁ r) = inj₁ r
ℰᵍ-map ≺ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≺ n w f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , a))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Arrive-map {χsL = χsL} {χsR = χsR} f a))
ℰᵍ-map ≻ n w f (inj₁ r) = inj₁ r
ℰᵍ-map ≻ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map ≻ n w f (inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , a))) =
  inj₂ (inj₂ (k , n′ , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    eq , sl , sr , vl , vr , Arrive-map {χsL = χsL} {χsR = χsR} f a))

ℰᵍ-≡ : ∀ {d n w} {VR : VRel n w} {Ml Ml′ Mr Mr′}
  → Ml ≡ Ml′ → Mr ≡ Mr′ → ℰᵍ d n w VR Ml Mr → ℰᵍ d n w VR Ml′ Mr′
ℰᵍ-≡ refl refl r = r
