module experimental.RuntimeImprecision.Extrinsic.Relation where

-- File Charter:
--   * The value relation.  `𝒱` is indexed by an imprecision derivation
--     and an interpretation of its variables.  A value at a variable is
--     sealed at the variable's name, and its contents are related by
--     `𝒱ᴿ`, the value relation at runtime imprecision.
--   * The stage is charged where a closure's core is read (`𝒱ᴿ` at `clo`
--     and `atom`), not at the seals and tags around it.  In `≻` the core
--     is read by the guarded relation `G`: at the same stage into `★`
--     (the left seal has been removed, so the left term is smaller), one
--     stage down otherwise.  So there is no mode.

open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl; ≤′-step; _<_)
import Data.Fin as Fin
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Level using (Lift)
open import Data.List using ([])
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ)
open import Coercion using (_!)
open import CastTerms using (Term; $; _·_; _•; _⟨_⟩; blame; Value; renameᵗᵐ;
  ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.LR.Precision
open import proof.LR.Desc using (⊤₁; ⊥₁; atomRel)
open import proof.LR.Steps
open import proof.LR.Relation using (Dir; ≺; ≻; IsSeal; IsSealᴿ; IsInjVarᴿ;
  IsInj⇒; IsInj∀; baseInj; injOf; ≤′-trans)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World

-- a relation at every world, under an interpretation in it
IRel : TyCtx → TyCtx → Set₂
IRel Δ Δ′ = (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w) → Rel w

-- a right term is typed in the world's right store, at a store
-- preimage of the scope type T
record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ preTy

------------------------------------------------------------------------
-- The generic expression closure
------------------------------------------------------------------------

-- a value relation at the futures of w, at every stage up to n
VRel : ℕ → World → Set₂
VRel n w = ∀ {n′} → n′ ≤′ n → (w′ : World) → w′ ⊒ w → Rel w′

-- the world after two reductions, with chosen tags for the new left
-- store variables; the right ran in its store, taking reserved scope
-- variables first
Arrive : ∀ {ΔL′ ΘR′} (n n′ : ℕ) (w : World)
  → StoreChanges (ΔL w) ΔL′ → StoreChanges (storeR w) ΘR′
  → VRel n w → n′ ≤′ n → Term ΔL′ → Term ΘR′ → Set₁
Arrive {ΔL′} {ΘR′} n n′ w χsL χsR VR le Vl Vr =
  Σ[ Δ′ ∈ TyCtx ] Σ[ p′ ∈ Prefix ΘR′ Δ′ ] Σ[ ρ ∈ ΔR w ↪ᵗ Δ′ ]
  Σ[ st ∈ Steps (pre w) χsR p′ ρ ]
  Σ[ tags ∈ (TyVar ΔL′ → Entry ΔL′ Δ′) ]
  Σ[ ok ∈ (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
                   ≡ renE (embedᶜˢ χsL) ρ (tag w X)) ]
    VR le _ (stepExt {w = w} χsL χsR st tags ok) Vl Vr

ℰᵍ : Dir → (n : ℕ) (w : World) → VRel n w → Rel w
-- the left runs out, blames within the steps, or reaches a value in k
-- steps while the right reaches a related value
ℰᵍ ≺ n w VR Ml Mr =
  Runs Ml n
  ⊎ (Σ[ k ∈ ℕ ] Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (k < n × (Ml —→^ k [ χs ] blame)))
  ⊎ (Σ[ k ∈ ℕ ] Σ[ n′ ∈ ℕ ] Σ[ le ∈ n′ ≤′ n ]
     Σ[ ΔL′ ∈ TyCtx ] Σ[ χsL ∈ StoreChanges (ΔL w) ΔL′ ] Σ[ Vl ∈ Term ΔL′ ]
     Σ[ ΘR′ ∈ TyCtx ] Σ[ χsR ∈ StoreChanges (storeR w) ΘR′ ]
     Σ[ Vr ∈ Term ΘR′ ]
       (k + n′ ≡ n × (Ml —→^ k [ χsL ] Vl) × (Mr —↠[ χsR ] Vr)
        × Value Vl × Value Vr × Arrive n n′ w χsL χsR VR le Vl Vr))
-- the right runs out, the left blames, or the right reaches a value in k
-- steps while the left reaches a related value
ℰᵍ ≻ n w VR Ml Mr =
  Runs Mr n
  ⊎ (Σ[ Δ′ ∈ TyCtx ] Σ[ χs ∈ StoreChanges (ΔL w) Δ′ ]
       (Ml —↠[ χs ] blame))
  ⊎ (Σ[ k ∈ ℕ ] Σ[ n′ ∈ ℕ ] Σ[ le ∈ n′ ≤′ n ]
     Σ[ ΔL′ ∈ TyCtx ] Σ[ χsL ∈ StoreChanges (ΔL w) ΔL′ ] Σ[ Vl ∈ Term ΔL′ ]
     Σ[ ΘR′ ∈ TyCtx ] Σ[ χsR ∈ StoreChanges (storeR w) ΘR′ ]
     Σ[ Vr ∈ Term ΘR′ ]
       (k + n′ ≡ n × (Ml —↠[ χsL ] Vl) × (Mr —→^ k [ χsR ] Vr)
        × Value Vl × Value Vr × Arrive n n′ w χsL χsR VR le Vl Vr))

------------------------------------------------------------------------
-- The value relation
------------------------------------------------------------------------

mutual
  𝒱 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  -- `≺`, into `★` (the first clause makes `𝒱` wait for its direction)
  𝒱 ≺ n ★⊑★ w δ Vl Vr = star ≺ n w Vl Vr
  𝒱 ≺ n (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  𝒱 ≺ n (⇒⊑★ p q) w δ Vl Vr = funStar ≺ n p q w δ Vl Vr
  𝒱 ≺ n {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnly ≺ n p w δ Vl Vr
  𝒱 ≺ n (∀⊑★ p) w δ Vl Vr = allDeadStar ≺ n p w δ Vl Vr
  -- both directions
  𝒱 d n ι⊑ι w δ Vl Vr =
    Lift _ (Σ[ κ ∈ Const ] (Vl ≡ $ κ × Vr ≡ $ κ))
  𝒱 d n (X⊑Y {X = X} x) w δ (V ⟨ s ⟩) Vr =
    let e = leaf δ X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  𝒱 d n (X⊑Y {X = X} x) w δ Vl Vr = ⊥₁
  𝒱 d n (X⊑★ {X = X} x) w δ (V ⟨ s ⟩) Vr =
    let e = leaf δ X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  𝒱 d n (X⊑★ {X = X} x) w δ Vl Vr = ⊥₁
  𝒱 d n (⇒⊑⇒ p q) w δ Vl Vr = funRel d n p q w δ Vl Vr
  𝒱 d n (∀⊑∀ p) w δ Vl Vr = allPair d n p w δ Vl Vr
  𝒱 d n (∀⊑ᴸ {Y = Y} y Anv z p) w δ Vl Vr = allLink d n Y p w δ Vl Vr
  𝒱 d n bot-elim w δ Vl Vr = ⊥₁
  𝒱 d n bot⊑★ w δ Vl Vr = ⊥₁
  -- `≻`, into `★`: guarded
  𝒱 ≻ n {A′ = ★} p w δ Vl Vr = G n p w δ Vl Vr
  -- a left-only `∀` whose right type is not `★`
  𝒱 d n (∀⊑ Anv z p) w δ Vl Vr = allOnly d n p w δ Vl Vr

  -- the value relation at a lower stage
  𝒱≤ : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  𝒱≤ d {n′} ≤′-refl p = 𝒱 d n′ p
  𝒱≤ d (≤′-step le) p = 𝒱≤ d le p

  -- `≻` at a precision whose right type is `★`: nothing at stage 0, and
  -- otherwise the content read from stage n − 1, or from stage n on a
  -- smaller left term
  G : ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  G zero p w δ Vl Vr = ⊤₁
  G (suc k) ★⊑★ w δ Vl Vr = star ≻ (suc k) w Vl Vr
  G (suc k) (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  G (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar ≻ k p q w δ Vl Vr
  G (suc k) (X⊑★ {X = X} x) w δ (V ⟨ s ⟩) Vr =
    let e = leaf δ X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ ≻ (suc k) w (content e) V Vr
  G (suc k) (X⊑★ {X = X} x) w δ Vl Vr = ⊥₁
  G (suc k) {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG ≻ (suc k) p w δ Vl Vr
  G (suc k) (∀⊑★ p) w δ Vl Vr = allDeadStar ≻ k p w δ Vl Vr
  G (suc k) bot⊑★ w δ Vl Vr = ⊥₁
  G (suc k) p w δ Vl Vr = 𝒱 ≻ k p w δ Vl Vr

  -- `G` at the body of a left-only `∀` into `★` (notes/logrel-dgg.md,
  -- F2), used at `≻` only (the direction is a parameter so that `ℰᵍ`
  -- does not compute in the lemmas).  A body is not a variable and its
  -- bound variable occurs in it, so `★`, a base type and a variable are
  -- not bodies, and `Gᵇ` is empty there.  It reads the same stage only
  -- at a smaller body.
  Gᵇ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  Gᵇ d zero p w δ Vl Vr = ⊤₁
  Gᵇ d (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar d k p q w δ Vl Vr
  Gᵇ d (suc k) (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG d (suc k) p w δ Vl Vr
  Gᵇ d (suc k) (∀⊑★ p) w δ Vl Vr = allDeadStar d k p w δ Vl Vr
  Gᵇ d (suc k) ★⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) ι⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) (X⊑★ x) w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) bot⊑★ w δ Vl Vr = ⊥₁
  Gᵇ d (suc k) (∀⊑ᴸ y Anv z p) w δ Vl Vr = ⊥₁

  Gᵇ≤ : Dir → ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  Gᵇ≤ d {m} ≤′-refl p = Gᵇ d m p
  Gᵇ≤ d (≤′-step le) p = Gᵇ≤ d le p

  G≤ : ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
  G≤ {m} ≤′-refl p = G m p
  G≤ (≤′-step le) p = G≤ le p

  -- the value relation at runtime imprecision: one clause for each form
  𝒱ᴿ : Dir → ℕ → (w : World) → RImp (ΔL w) (ΔR w) → Rel w
  𝒱ᴿ d n w (sealᴿ D β B) V (V′ ⟨ s ⟩) =
    IsSealᴿ (ιʷ w) β B s × 𝒱ᴿ d n w D V V′
  𝒱ᴿ d n w (sealᴿ D β B) V V′ = ⊥₁
  𝒱ᴿ d n w (tagᴿ D β) V (V′ ⟨ c ⟩) = IsInjVarᴿ (ιʷ w) β c × 𝒱ᴿ d n w D V V′
  𝒱ᴿ d n w (tagᴿ D β) V V′ = ⊥₁
  𝒱ᴿ d zero w (atom A A′ R ρl ρr) V V′ = ⊤₁
  𝒱ᴿ d (suc k) w (atom A A′ R ρl ρr) V V′ =
    Lift _ (atomRel R ρl ρr (ιʷ w) k V V′)
  𝒱ᴿ ≺ zero w (clo p δ) V V′ = ⊤₁
  𝒱ᴿ ≺ (suc k) w (clo p δ) V V′ = 𝒱 ≺ k p w δ V V′
  𝒱ᴿ ≻ n w (clo p δ) V V′ = G n p w δ V V′

  -- `★`: both are injections, compared by the left ground
  star : Dir → ℕ → (w : World) → Rel w
  star d n w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround d n w g W Vr
  star d n w Vl Vr = ⊥₁

  starGround : Dir → ℕ → (w : World) → ∀ {G} → Ground G → Rel w
  starGround d n w (＇ X) (V ⟨ s ⟩) Vr =
    let e = tag w X in
    IsSeal (name e) (conTy e) s × 𝒱ᴿ d n w (content e) V Vr
  starGround d n w (＇ X) W Vr = ⊥₁
  starGround d n w (‵ ι) W Vr = Lift _ (baseInj ι W Vr)
  starGround d zero w ★⇒★ W Vr = ⊤₁
  starGround d (suc k) w ★⇒★ W Vr =
    funStar d k (★⊑★ {Φ = []}) ★⊑★ w closedI W Vr
  starGround d zero w ∀★ W Vr = ⊤₁
  starGround d (suc k) w ∀★ W Vr =
    allDeadStar d k (★⊑★ {Φ = dead []}) w closedI W Vr

  -- functions: related argument values in any future, the right one
  -- typed, give related results
  funRel : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → IRel Δ Δ′
  funRel d n {A′ = A′} p q w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) Wl Wr → Value Wl → Value Wr
    → 𝒱≤ d le p w′ (δ ↑ᴵ e) Wl Wr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) q w″ ((δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

  funStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★ → IRel Δ Δ′
  funStar d n p q w δ Vl (Wr ⟨ c ⟩) = IsInj⇒ c × funRel d n p q w δ Vl Wr
  funStar d n p q w δ Vl Vr = ⊥₁

  -- both instantiate, at a new pair of names; the producer chooses the
  -- new left name's tag (notes/step2-f2-options.md, A+)
  allPair : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B → IRel Δ Δ′
  allPair d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extPairI (entryᴺ np) (＇ βᴺ np)
            ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

  -- only the left instantiates, at a new left name, tagged as the
  -- producer chooses
  allOnly : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B → IRel Δ Δ′
  allOnly d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (no : NewOnly w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- only the left instantiates, at a new left name linked to the
  -- existing right name that Y stands for (notes/step2-q-check.md):
  -- `allOnly` with a link entry in place of a left-only one
  allLink : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → (Y : TyVar Δ′) → link Y Φ ⊢ A ⊑ B → IRel Δ Δ′
  allLink d n Y p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (entryᴸ nl) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- the same in `≻` into `★`, guarded (notes/logrel-dgg.md, F2), read
  -- at positive stages only: at stage k + 1 the body is read at every
  -- stage n′ ≤ k + 1, by `Gᵇ` (which is `𝒱` there at positive stages)
  allOnlyG : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → only Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allOnlyG d zero p w δ Vl Vr = ⊤₁
  allOnlyG d (suc k) p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ suc k) (no : NewOnly w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) ] ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → Gᵇ≤ d (≤′-trans le′ le) p w″
          (extOnlyI (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, with a dead variable: both
  -- instantiate, at a new pair of names, as in the pair clause, and the
  -- bodies are related at p.  The dead variable's leaf, the new left
  -- name's entry, is never read.  At `★⊑★` this is `∀★` against an
  -- injection at `∀★` (Section 6.5), and `★`'s `∀★` payload.
  allDead : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDead d n p w δ Vl Wr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (entryᴺ np)
            ((δ ↑ᴵ e) ↑ᴾ np) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •)

  allDeadStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → IRel Δ Δ′
  allDeadStar d n p w δ Vl (Wr ⟨ c ⟩) = IsInj∀ c × allDead d n p w δ Vl Wr
  allDeadStar d n p w δ Vl Vr = ⊥₁

------------------------------------------------------------------------
-- The expression relation
------------------------------------------------------------------------

ℰ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
ℰ d n p w δ = ℰᵍ d n w (λ le w′ e → 𝒱≤ d le p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Typed values
------------------------------------------------------------------------

-- related values whose right value is typed at its right type: the
-- hypothesis of the cast lemma and the fundamental lemma's
-- environments (notes/logrel-dgg.md, Section 7, "Typing the right")
𝒱ᵀ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Δ Δ′
𝒱ᵀ d n {A′ = A′} p w δ Vl Vr =
  Typedᴿ w (substᵗ (δr δ) A′) Vr × 𝒱 d n p w δ Vl Vr
