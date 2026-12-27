module experimental.RuntimeImprecision.Extrinsic.InterpProps where

-- File Charter:
--   * Interpretations are data, so two that agree at every variable are
--     equal (`interp-≡`), and the relations respect equal ones by `refl`.
--     In `proof.LR.InterpProps` this takes an equivalence `_≈ᴵ_` and an
--     induction on the relation.
--   * The expression closure is monotone in its value relation
--     (`ℰᵍ-map`).

open import Data.Fin as Fin using (zero)
open import Data.Nat using (ℕ; suc; _≤′_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans;
  cong; cong₂)

open import Types
open import Consistency using (_↪ᵗ_)
open import CastTerms using (`_; ƛ_; _·_; Λ_; ν:=_∙_⟨_⟩; _•; $; _⊕[_]_; _⟨_⟩;
  blame)
open import Reduction using (StoreChanges)
open import proof.LR.ConvBase using (sealedL)
open import proof.LR.Precision
open import proof.LR.SubstLemma using (_⇔_; ⇔-id)
open import proof.LR.Relation using (Dir; ≺; ≻)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Interpretations that agree
------------------------------------------------------------------------

lookup-≡ : ∀ {a} {A : Set a} {n} {xs ys : Vec A n}
  → (∀ i → lookup xs i ≡ lookup ys i) → xs ≡ ys
lookup-≡ {xs = []} {[]} h = refl
lookup-≡ {xs = x ∷ xs} {y ∷ ys} h =
  cong₂ _∷_ (h zero) (lookup-≡ (λ i → h (Fin.suc i)))

interp-≡ : {δ δ′ : Interp Δ Δ′ ΘL ΘR}
  → (∀ X → leaf δ X ≡ leaf δ′ X) → (∀ Y → δr δ Y ≡ δr δ′ Y) → δ ≡ δ′
interp-≡ hl hr = cong₂ interp (lookup-≡ hl) (lookup-≡ hr)

-- and equal ones agree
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
-- The clauses of `𝒱`, `G` and `star` at a variable say this; they match
-- on the left term, so each lemma goes by its shape.
SealedAt : Dir → ℕ → (w : World) → Entry (ΔL w) (ΔR w) → Rel w
SealedAt d n w e = sealedL (name e) (conTy e) (𝒱ᴿ d n w (content e))

-- a paired variable
𝒱-XY : ∀ d n {Ψ : Corr Δ Δ′} {X Y} (x : Ψ ∋ X ↔ Y) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → SealedAt d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑Y x) w δ V V′
𝒱-XY ≺ n x w {V = V ⟨ s ⟩} = ⇔-id
𝒱-XY ≺ n x w {V = ` z} = ⇔-id
𝒱-XY ≺ n x w {V = ƛ M} = ⇔-id
𝒱-XY ≺ n x w {V = L · M} = ⇔-id
𝒱-XY ≺ n x w {V = Λ M} = ⇔-id
𝒱-XY ≺ n x w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-XY ≺ n x w {V = V •} = ⇔-id
𝒱-XY ≺ n x w {V = $ κ} = ⇔-id
𝒱-XY ≺ n x w {V = L ⊕[ op ] M} = ⇔-id
𝒱-XY ≺ n x w {V = blame} = ⇔-id
𝒱-XY ≻ n x w {V = V ⟨ s ⟩} = ⇔-id
𝒱-XY ≻ n x w {V = ` z} = ⇔-id
𝒱-XY ≻ n x w {V = ƛ M} = ⇔-id
𝒱-XY ≻ n x w {V = L · M} = ⇔-id
𝒱-XY ≻ n x w {V = Λ M} = ⇔-id
𝒱-XY ≻ n x w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-XY ≻ n x w {V = V •} = ⇔-id
𝒱-XY ≻ n x w {V = $ κ} = ⇔-id
𝒱-XY ≻ n x w {V = L ⊕[ op ] M} = ⇔-id
𝒱-XY ≻ n x w {V = blame} = ⇔-id

-- a left-only variable
𝒱-X★ : ∀ d n {Ψ : Corr Δ Δ′} {X} (o : Ψ ∋ X only) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → SealedAt d n w (leaf δ X) V V′ ⇔ 𝒱 d n (X⊑★ o) w δ V V′
𝒱-X★ ≺ n o w {V = V ⟨ s ⟩} = ⇔-id
𝒱-X★ ≺ n o w {V = ` z} = ⇔-id
𝒱-X★ ≺ n o w {V = ƛ M} = ⇔-id
𝒱-X★ ≺ n o w {V = L · M} = ⇔-id
𝒱-X★ ≺ n o w {V = Λ M} = ⇔-id
𝒱-X★ ≺ n o w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-X★ ≺ n o w {V = V •} = ⇔-id
𝒱-X★ ≺ n o w {V = $ κ} = ⇔-id
𝒱-X★ ≺ n o w {V = L ⊕[ op ] M} = ⇔-id
𝒱-X★ ≺ n o w {V = blame} = ⇔-id
𝒱-X★ ≻ n o w {V = V ⟨ s ⟩} = ⇔-id
𝒱-X★ ≻ n o w {V = ` z} = ⇔-id
𝒱-X★ ≻ n o w {V = ƛ M} = ⇔-id
𝒱-X★ ≻ n o w {V = L · M} = ⇔-id
𝒱-X★ ≻ n o w {V = Λ M} = ⇔-id
𝒱-X★ ≻ n o w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
𝒱-X★ ≻ n o w {V = V •} = ⇔-id
𝒱-X★ ≻ n o w {V = $ κ} = ⇔-id
𝒱-X★ ≻ n o w {V = L ⊕[ op ] M} = ⇔-id
𝒱-X★ ≻ n o w {V = blame} = ⇔-id

G-X★ : ∀ k {Ψ : Corr Δ Δ′} {X} (o : Ψ ∋ X only) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → SealedAt ≻ (suc k) w (leaf δ X) V V′ ⇔ G (suc k) (X⊑★ o) w δ V V′
G-X★ k o w {V = V ⟨ s ⟩} = ⇔-id
G-X★ k o w {V = ` z} = ⇔-id
G-X★ k o w {V = ƛ M} = ⇔-id
G-X★ k o w {V = L · M} = ⇔-id
G-X★ k o w {V = Λ M} = ⇔-id
G-X★ k o w {V = ν:= T ∙ L ⟨ c ⟩} = ⇔-id
G-X★ k o w {V = V •} = ⇔-id
G-X★ k o w {V = $ κ} = ⇔-id
G-X★ k o w {V = L ⊕[ op ] M} = ⇔-id
G-X★ k o w {V = blame} = ⇔-id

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

𝒱≤-resp : ∀ d {m n} (le : m ≤′ n) {Φ : Corr Δ Δ′} {A A′}
    (p : Φ ⊢ A ⊑ A′) w {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → δ ≡ δ′ → 𝒱≤ d le p w δ V V′ → 𝒱≤ d le p w δ′ V V′
𝒱≤-resp d le p w refl r = r

ℰ-resp : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr}
  → δ ≡ δ′ → ℰ d n p w δ Ml Mr → ℰ d n p w δ′ Ml Mr
ℰ-resp d n p w refl r = r

entry-≡ : ∀ d n w {l l′ : Entry (ΔL w) (ΔR w)} {Vl Vr}
  → l ≡ l′ → SealedAt d n w l Vl Vr → SealedAt d n w l′ Vl Vr
entry-≡ d n w refl r = r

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
