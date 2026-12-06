{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.Diag (res : Resizing) where

-- File Charter:
--   * Discharging the parametricity side of the open composite
--     (`proof.Compose.Open`; notes/merged-relation.md, Section 9).
--   * `Paired` can always be met: the diagonal world `diagW r Θ` pairs
--     every name of a store Θ with itself, name ℓ with the relation r ℓ
--     (any relations, chosen per name and per stage).  Every embedding η
--     of the term's type variables is then paired with itself
--     (`diag-paired`).
--   * With no term variables (γ = []) both `𝒢`s are vacuous, so every
--     graduality instance composes with the diagonal parametricity
--     instance, at any relations (`forward₀`, `backward₀`).  Term
--     variables are what remains: their values must be related by the
--     parametricity relation, which is the parametricity theorem's own
--     premise (Section 9 of the note).

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; <-irrefl;
  _≟_; ≤∧≢⇒<)
open import Relation.Nullary using (yes; no)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ)
open import CastTerms using (Term; Subst; Value; blame; ƛ_; Λ_; $; `_;
  ⟨_,_,_⟩; _⊢_⦂_; ⊢ƛ; ⊢Λ; ⊢$)
open import TermCtx using (TermCtx; _∋_⦂_)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.LR.Precision using (Corr; _⊢_⊑_)
open import proof.LR.CastPrecision using (PrecCtx; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR)
open import proof.LR.Relation using (≺; ≻; Interp)
open import proof.LR.Semantic using (FundI; close; liftsᵗ; rightCtx)
import proof.LR.Semantic as LS
open import Resizing hiding (Resizing)
open import ParamWorld using (Pair; ⟪_,_,_⟫; Fresh; fresh-[]; fresh-∷;
  WFPairs; wf-[]; wf-∷; Bounded; bnd-[]; bnd-∷; world; Rel; lvl; lvl<;
  _∈ₚ_; here; there)
import ParamWorld as PW
open import proof.Param.Compat res using (Paired; paired; ρᴺ; 𝒱-ƛ;
  𝒱-const)
import proof.Param.Compat res as PC
open import proof.Param.CompatTyAbs res using (𝒱-Λ)
import proof.Param.Fundamental res as PF
import ParamRelation res as PR
open import proof.Param.Mono res using (substₚ)
open import proof.Compose.Adequacy res using (ArrivesG)
open import proof.Compose.Open res using (open-forward; open-backward)

------------------------------------------------------------------------
-- The diagonal world
------------------------------------------------------------------------

diagPairs : ∀ {E : Set₁} → (ℕ → E) → ℕ → List (Pair E)
diagPairs r zero = []
diagPairs r (suc Θ) = ⟪ Θ , Θ , r Θ ⟫ ∷ diagPairs r Θ

diag-fresh : ∀ {E : Set₁} (r : ℕ → E) Θ {ℓ} → Θ ≤ ℓ
  → Fresh ℓ ℓ (diagPairs r Θ)
diag-fresh r zero le = fresh-[]
diag-fresh r (suc Θ) le =
  fresh-∷ ne ne (diag-fresh r Θ (≤-trans (n≤1+n Θ) le))
  where
  ne : _ ≡ Θ → _
  ne refl = <-irrefl refl le

diag-wf : ∀ {E : Set₁} (r : ℕ → E) Θ → WFPairs (diagPairs r Θ)
diag-wf r zero = wf-[]
diag-wf r (suc Θ) = wf-∷ (diag-fresh r Θ ≤-refl) (diag-wf r Θ)

diag-bnd : ∀ {E : Set₁} (r : ℕ → E) Θ {Θ′} → Θ ≤ Θ′
  → Bounded Θ′ Θ′ (diagPairs r Θ)
diag-bnd r zero le = bnd-[]
diag-bnd r (suc Θ) le =
  bnd-∷ le le (diag-bnd r Θ (≤-trans (n≤1+n Θ) le))

diag-in : ∀ {E : Set₁} (r : ℕ → E) Θ {ℓ} → ℓ < Θ
  → ⟪ ℓ , ℓ , r ℓ ⟫ ∈ₚ diagPairs r Θ
diag-in r (suc Θ) {ℓ} (s≤s le) with ℓ ≟ Θ
... | yes refl = here
... | no ne = there (diag-in r Θ (≤∧≢⇒< le ne))

-- every name of Θ paired with itself, name ℓ with r ℓ
diagW : ∀ {k} → (ℕ → Rel k) → (Θ : ℕ) → PW.World k Θ Θ
diagW r Θ = world (diagPairs r Θ) (diag-wf r Θ) (diag-bnd r Θ ≤-refl)

diag-paired : ∀ {k Δ Θ} (r : ℕ → Rel k) (η : Δ ↪ᵗ Θ)
  → Paired (diagW r Θ) η η
diag-paired {Θ = Θ} r η =
  paired λ X → r (lvl Θ (toRenameᵗ η X)) , diag-in r Θ (lvl< _)

------------------------------------------------------------------------
-- No term variables: the composite without hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {M : Term Δ} {M′ : Term Δ′}
    {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    (d : Φ ∣ [] ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (fi : FundI Φ w ηL ηM δ)
    (σL : Subst (ΔL w)) (σM : Subst (storeR w))
    -- any relations at the names, per stage
    (r : ∀ k → ℕ → Rel k) where

  -- the left returns: the middle returns, and so does the middle again,
  -- related to itself with the relations r at its names
  forward₀ : ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → close ηL σL M —↠[ χs ] V → Value V
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηM) B V′ (close ηM σM M′)))
  forward₀ =
    open-forward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM (λ n ()) (λ k → diag-paired (r k) ηM) (λ k ())

  -- the middle returns: so does the middle again, related, and the
  -- left returns or blames
  backward₀ : ∀ {Θ} {χs : StoreChanges (storeR w) Θ} {W : Term Θ}
    → close ηM σM M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηM ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₀ =
    open-backward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM (λ n ()) (λ k → diagW (r k) (storeR w))
      (λ k → diag-paired (r k) ηM) (λ k ())

------------------------------------------------------------------------
-- Term variables bound to syntactic values: reflexivity
------------------------------------------------------------------------

-- a λ, a Λ or a constant
data Syn {Δ} : Term Δ → Set where
  sƛ : ∀ {N} → Syn (ƛ N)
  sΛ : ∀ {V} → Syn (Λ V)
  s$ : ∀ {κ} → Syn ($ κ)

-- a typed syntactic value, closed by two name embeddings, is related to
-- itself in every world that pairs them
refl𝒱 : ∀ {Δ} {V : Term Δ} {B} → Syn V → ⟨ Δ , liftsᵗ Δ , [] ⟩ ⊢ V ⦂ B
  → ∀ k {m n} (w : PW.World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → Paired w ηL ηR
  → PR.𝒱 k w (ρᴺ ηL ηR) B (close ηL `_ V) (close ηR `_ V)
refl𝒱 (sƛ {N}) (⊢ƛ d) k w ηL ηR pr =
  𝒱-ƛ {N = N} (PF.fundamental d) k w ηL ηR `_ `_ pr (λ ())
refl𝒱 (sΛ {V}) (⊢Λ v d) k w ηL ηR pr =
  𝒱-Λ {V = V} v (PF.fundamental d) k w ηL ηR `_ `_ pr (λ ())
refl𝒱 s$ (⊢$ κ) k w ηL ηR pr = 𝒱-const k w _ κ

value : ∀ {Δ} {V : Term Δ} {B} → Syn V → ⟨ Δ , liftsᵗ Δ , [] ⟩ ⊢ V ⦂ B
  → Value V
value sƛ (⊢ƛ d) = ƛ _
value sΛ (⊢Λ v d) = Λ v
value s$ (⊢$ κ) = $ κ

-- the environment's values are closings of typed syntactic values
SynEnv : ∀ {Δ Θ} → TermCtx Δ → Δ ↪ᵗ Θ → Subst Θ → Set
SynEnv {Δ} Γ η σ = ∀ {x B} → Γ ∋ x ⦂ B
  → Σ[ V ∈ Term Δ ]
      (Syn V × (⟨ Δ , liftsᵗ Δ , [] ⟩ ⊢ V ⦂ B) × σ x ≡ close η `_ V)

refl𝒢 : ∀ {Δ Θ} {Γ : TermCtx Δ} {η : Δ ↪ᵗ Θ} {σ : Subst Θ}
  → SynEnv Γ η σ
  → ∀ k (w : PW.World k Θ Θ) → Paired w η η
  → PC.𝒢 k w (ρᴺ η η) Γ σ σ
refl𝒢 {η = η} {σ} vals k w pr x∈ with vals x∈
... | V , s , d , eq =
  substₚ (λ U → (∥ Value U ∥ ∧ ∥ Value U ∥)
                ∧ PR.𝒱 k w (ρᴺ η η) _ U U)
    (sym eq)
    ((∣ vc ∣ , ∣ vc ∣) , refl𝒱 s d k w η η pr)
  where
  vc = subst-preserves-Value `_ (renameᵗᵐ-preserves-Value η (value s d))

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M : Term Δ}
    {M′ : Term Δ′} {A : Ty Δ} {B : Ty Δ′} {p : Φ ⊢ A ⊑ B}
    (d : Φ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ′ ↪ᵗ storeR w)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (fi : FundI Φ w ηL ηM δ)
    (σL : Subst (ΔL w)) (σM : Subst (storeR w))
    (vals : SynEnv (rightCtx γ) ηM σM)
    (r : ∀ k → ℕ → Rel k) where

  -- the left returns: the middle returns, related to itself with the
  -- relations r at its names
  forward₁ : (∀ n → LS.𝒢 ≺ n γ w δ σL σM)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {V : Term Θ}
    → close ηL σL M —↠[ χs ] V → Value V
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηM) B V′ (close ηM σM M′)))
  forward₁ g =
    open-forward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM g (λ k → diag-paired (r k) ηM)
      (λ k → refl𝒢 vals k _ (diag-paired (r k) ηM))

  -- the middle returns: related to itself, and the left returns or
  -- blames
  backward₁ : (∀ n → LS.𝒢 ≻ n γ w δ σL σM)
    → ∀ {Θ} {χs : StoreChanges (storeR w) Θ} {W : Term Θ}
    → close ηM σM M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηM ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ V ]
             ((close ηL σL M —↠[ χsᴸ ] V) × Value V))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₁ g =
    open-backward d w ηL ηM δ fi σL σM (λ k → diagW (r k) (storeR w)) ηM
      σM g (λ k → diagW (r k) (storeR w))
      (λ k → diag-paired (r k) ηM)
      (λ k → refl𝒢 vals k _ (diag-paired (r k) ηM))
