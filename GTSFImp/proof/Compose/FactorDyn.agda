{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.FactorDyn (res : Resizing) where

-- File Charter:
--   * The composite with the middle copied from the left, when some
--     environment variables are less precise in the middle
--     (notes/merged-relation.md, Section 14).
--   * A context is a list of kinds (`Kind`): `same A` (the entry
--     `A ⊑ A`, a value with eager casts typed in a runtime store,
--     copied as in `proof.Compose.Factor`),
--     `dyn ι` (the entry `ι ⊑ ★`, a constant κ on the left, its
--     injection `κ ⟨ ι ! ⟩` in the middle; the relation at `ι ⊑ ★` is
--     the injection itself), or `up r c` (the entry `A ⊑ A′` at r, a
--     value on the left as for `same A`, the middle's copy upcast by an
--     eager cast c : A ∼ A′ that is a value cast after any renaming).
--   * `up`, by example: `x : (∀X. X⇒X)⇒ℕ ⊑ (★⇒★)⇒ℕ` with
--     c = `gen (X! ↦ ？X) ↦ id ℕ`, the middle holding `V ⟨ c ⟩`.  The
--     copy is related to the left value by the general right cast alone
--     (`proof.LR.CompatCastR`, `castAtR`) from `reflᵖ A`, then read as a
--     value relation (`valInv∀`).  An upcast whose head is `inst`
--     (`x : (∀X. X⇒X) ⊑ ★⇒★`) is not a value cast: `V ⟨ inst … ⟩`
--     allocates before it is a value, so it is not an `up` entry.
--   * `forward₃`, `backward₃`: as `forward₂`, `backward₂` over such
--     contexts.

open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;
  subst)

open import Types
open import TyStore using (TyStore)
open import Primitives using (Const; constTy)
open import Consistency using (_↪ᵗ_; _⊢_∼_; id; _!; idᶜ;
  ∼★-ι-instance; Env∼; renameᵐᶜ; flipᵐ; _↦_)
open import proof.LR.EagerCast using (Eager)
open import proof.LR.CompatCastR using (castAtR)
open import CastTerms using (Term; Subst; Value; blame; `_; $; _⟨_⟩;
  ⟨_,_,_⟩; _⊢_⦂_; ⊢$; ⊢⟨⟩; _《_》; Inert)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.Precision using (_⊢_⊑_; ι⊑★; diag; reflᵖ)
open import proof.LR.CastPrecision using (PrecCtx; PrecEntry; ⟪_,_,_⟫;
  _∋ᵖ_⦂_; Zᵖ; Sᵖ; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR; ΣR)
open import proof.LR.Relation using (≺; ≻; Interp; Typedᴿ; typedᴿ)
open import proof.LR.Semantic using (FundI; close; rightCtx)
import proof.LR.Semantic as LS
open import proof.LR.CompatBase using (goodF; closeTypedΣ)
open import proof.LR.ConvRT using (BoundI; ΣB)
open import proof.LR.FundamentalRT using (Eagerᵗ; fundamentalRT; runRT)
open import Resizing hiding (Resizing)
import ParamWorld as PW
open import proof.Param.Compat res using (Paired; ρᴺ)
import proof.Param.Compat res as PC
open import proof.Compose.Adequacy res using (ArrivesG)
open import proof.Compose.Open res using (open-forward; open-backward)
open import proof.Compose.ValInv using (valInv∀)

open Inert

------------------------------------------------------------------------
-- Mixed contexts
------------------------------------------------------------------------

data Kind (Δ : TyCtx) : Set where
  same : Ty Δ → Kind Δ
  dyn : Base → Kind Δ
  up : ∀ {A A′} {μ : Env∼ Δ} → diag Δ ⊢ A ⊑ A′ → (c : μ ⊢ A ∼ A′)
    → Eager c → (∀ {Θ} (η : Δ ↪ᵗ Θ) → Inert (renameᵐᶜ η c)) → Kind Δ

entryOf : ∀ {Δ} → Kind Δ → PrecEntry (diag Δ)
entryOf (same A) = ⟪ A , A , reflᵖ A ⟫
entryOf (dyn ι) = ⟪ ‵ ι , ★ , ι⊑★ ⟫
entryOf (up {A} {A′} r c ec ic) = ⟪ A , A′ , r ⟫

mixCtx : ∀ {Δ} → List (Kind Δ) → PrecCtx (diag Δ)
mixCtx = map entryOf

data _∋ₖ_⦂_ {Δ} : List (Kind Δ) → ℕ → Kind Δ → Set where
  Zₖ : ∀ {K ks} → (K ∷ ks) ∋ₖ zero ⦂ K
  Sₖ : ∀ {K K′ ks x} → ks ∋ₖ x ⦂ K → (K′ ∷ ks) ∋ₖ suc x ⦂ K

mix∋⁻ : ∀ {Δ} {ks : List (Kind Δ)} {x A B p}
  → mixCtx ks ∋ᵖ x ⦂ ⟪ A , B , p ⟫
  → Σ[ K ∈ Kind Δ ] (ks ∋ₖ x ⦂ K × ⟪ A , B , p ⟫ ≡ entryOf K)
mix∋⁻ {ks = K ∷ ks} Zᵖ = K , Zₖ , refl
mix∋⁻ {ks = K ∷ ks} (Sᵖ x∈) with mix∋⁻ x∈
... | K′ , y∈ , eq = K′ , Sₖ y∈ , eq

-- what the left holds at a variable of each kind
Good : ∀ {Δ} → TyStore Δ → Kind Δ → Term Δ → Set
Good {Δ} Σ (same A) V =
  Value V × Eagerᵗ V × (⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ A)
Good Σ (dyn ι) V = Σ[ κ ∈ Const ] (V ≡ $ κ × constTy {0} κ ≡ ‵ ι)
Good Σ (up {A} r c ec ic) V = Good Σ (same A) V

LeftEnvK : ∀ {Δ} → TyStore Δ → List (Kind Δ) → (ℕ → Term Δ) → Set
LeftEnvK Σ ks V = ∀ {x K} → ks ∋ₖ x ⦂ K → Good Σ K (V x)

-- the injection of a base type into ★
injι : ∀ {Θ} (ι : Base) → idᶜ {Θ} ⊢ ‵ ι ∼ ★
injι ι = (id (‵ ι)) !

-- the middle's value at a variable of each kind
copyOne : ∀ {Δ Θ} → Kind Δ → (Δ ↪ᵗ Θ) → Term Δ → Term Θ
copyOne (same A) η V = close η `_ V
copyOne (dyn ι) η V = close η `_ V ⟨ injι ι ⟩
copyOne (up r c ec ic) η V = close η `_ (V ⟨ c ⟩)

copy : ∀ {Δ Θ} → List (Kind Δ) → (Δ ↪ᵗ Θ) → (ℕ → Term Δ) → Subst Θ
copy [] η V x = ` x
copy (K ∷ ks) η V zero = copyOne K η (V zero)
copy (K ∷ ks) η V (suc x) = copy ks η (λ y → V (suc y)) x

copy-∋ : ∀ {Δ Θ} {ks : List (Kind Δ)} {η : Δ ↪ᵗ Θ} {V x K}
  → ks ∋ₖ x ⦂ K → copy ks η V x ≡ copyOne K η (V x)
copy-∋ Zₖ = refl
copy-∋ (Sₖ x∈) = copy-∋ x∈

-- an upcast with a function head is a value cast after any renaming
-- (e.g. `gen (X! ↦ ？X) ↦ id ℕ`, from `(∀X. X⇒X)⇒ℕ` to `(★⇒★)⇒ℕ`)
funInert : ∀ {Δ} {μ : Env∼ Δ} {A A′ B B′}
    (c : flipᵐ μ ⊢ A′ ∼ A) (d : μ ⊢ B ∼ B′)
  → ∀ {Θ} (η : Δ ↪ᵗ Θ) → Inert (renameᵐᶜ η (c ↦ d))
funInert c d η = fun

------------------------------------------------------------------------
-- Graduality relates the left environment to its copy
------------------------------------------------------------------------

module _ {Δ} {Σ : TyStore Δ} {ks : List (Kind Δ)} {V : ℕ → Term Δ}
    (env : LeftEnvK Σ ks V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ) where

  copy𝒢K : ∀ d n
    → LS.𝒢 d n (mixCtx ks) w δ (λ x → close ηL `_ (V x)) (copy ks ηM V)
  copy𝒢K d n {x} x∈ with mix∋⁻ x∈
  ... | K , y∈ , eq rewrite copy-∋ {η = ηM} {V = V} y∈ = at K eq (env y∈)
    where
    at : ∀ K {A B p} → ⟪ A , B , p ⟫ ≡ entryOf K → Good Σ K (V x)
      → Value (close ηL `_ (V x)) × Value (copyOne K ηM (V x))
        × proof.LR.Relation.𝒱ᵀ d n p w δ (close ηL `_ (V x))
            (copyOne K ηM (V x))
    at (same A) refl (s , ea , t) =
      vc ηL , vc ηM ,
      closeTypedΣ d n {γ = []} {σL = `_} {σR = `_} t (ΣB bi) fi (λ ()) ,
      valInv∀ (reflᵖ _) w (goodF fi) d (vc ηL) (vc ηM)
        (λ m → runRT (fundamentalRT ea t) d m w ηL ηM δ fi bi `_ `_
                 (λ ()))
        n
      where
      vc : ∀ {Θ} (η : Δ ↪ᵗ Θ) → Value (close η `_ (V x))
      vc η = subst-preserves-Value `_
        (renameᵗᵐ-preserves-Value η s)
    at (dyn ι) refl (κ , eqV , eqT) rewrite eqV =
      $ κ , ($ κ 《 inj 》) ,
      typedᴿ ★ refl
        (⊢⟨⟩ (subst (λ T → ⟨ storeR w , ΣR w , [] ⟩ ⊢ $ κ ⦂ T)
                (constTy-any κ eqT) (⊢$ κ)) (injι ι)) ,
      base d n
      where
      constTy-any : ∀ {Θ′} κ′ → constTy {0} κ′ ≡ ‵ ι
        → constTy {Θ′} κ′ ≡ ‵ ι
      constTy-any (Primitives.κℕ m) refl = refl
      constTy-any (Primitives.κ𝔹 b) refl = refl

      base : ∀ d′ n′ → proof.LR.Relation.𝒱 d′ n′ ι⊑★ w δ ($ κ)
               ($ κ ⟨ injι ι ⟩)
      base ≺ n′ = refl , refl
      base ≻ zero = tt
      base ≻ (suc n′) = refl , refl
    at (up r c ec ic) refl (s , ea , t) =
      vc ηL , vM ,
      closeTypedΣ d n {γ = []} {σL = `_} {σR = `_} (⊢⟨⟩ t c) (ΣB bi) fi
        (λ ()) ,
      valInv∀ r w (goodF fi) d (vc ηL) vM
        (λ m → castAtR d m c ec (reflᵖ _) r fi (vc ηL) (vc ηM) (refl𝒱 m)
          (closeTypedΣ d m {γ = []} {σL = `_} {σR = `_} t (ΣB bi) fi
            (λ ())))
        n
      where
      vc : ∀ {Θ} (η : Δ ↪ᵗ Θ) → Value (close η `_ (V x))
      vc η = subst-preserves-Value `_
        (renameᵗᵐ-preserves-Value η s)

      vM : Value (copyOne (up r c ec ic) ηM (V x))
      vM = vc ηM 《 ic ηM 》

      -- the left value related to its copy before the cast
      refl𝒱 : ∀ m → proof.LR.Relation.𝒱 d m (reflᵖ _) w δ
        (close ηL `_ (V x)) (close ηM `_ (V x))
      refl𝒱 = valInv∀ (reflᵖ _) w (goodF fi) d (vc ηL) (vc ηM)
        (λ m → runRT (fundamentalRT ea t) d m w ηL ηM δ fi bi `_ `_
                 (λ ()))

------------------------------------------------------------------------
-- The composite over mixed contexts
------------------------------------------------------------------------

module _ {Δ} {ks : List (Kind Δ)} {M M′ : Term Δ} {A B : Ty Δ}
    {p : diag Δ ⊢ A ⊑ B}
    (d : diag Δ ∣ mixCtx ks ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    {Σ : TyStore Δ} {V : ℕ → Term Δ} (env : LeftEnvK Σ ks V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ)
    {n₀ : ℕ} (ηN : Δ ↪ᵗ n₀) (σN : Subst n₀) where

  private
    σL : Subst (ΔL w)
    σL = λ x → close ηL `_ (V x)
    σM : Subst (storeR w)
    σM = copy ks ηM V

  forward₃ : (wP : ∀ k → PW.World k (storeR w) n₀)
    → (∀ k → Paired (wP k) ηM ηN)
    → (∀ k → PC.𝒢 k (wP k) (ρᴺ ηM ηN) (rightCtx (mixCtx ks)) σM σN)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {W : Term Θ}
    → close ηL σL M —↠[ χs ] W → Value W
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηN) B V′ (close ηN σN M′)))
  forward₃ wP pr gP =
    open-forward d w ηL ηM δ fi σL σM wP ηN σN
      (copy𝒢K env w ηL ηM δ fi bi ≺) pr gP

  backward₃ : (wQ : ∀ k → PW.World k n₀ (storeR w))
    → (∀ k → Paired (wQ k) ηN ηM)
    → (∀ k → PC.𝒢 k (wQ k) (ρᴺ ηN ηM) (rightCtx (mixCtx ks)) σN σM)
    → ∀ {Θ} {χs : StoreChanges n₀ Θ} {W : Term Θ}
    → close ηN σN M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηN ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ U ]
             ((close ηL σL M —↠[ χsᴸ ] U) × Value U))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₃ wQ pr gP =
    open-backward d w ηL ηM δ fi σL σM
      (λ k → PW.world [] PW.wf-[] PW.bnd-[]) ηN σN
      (copy𝒢K env w ηL ηM δ fi bi ≻) wQ pr gP
