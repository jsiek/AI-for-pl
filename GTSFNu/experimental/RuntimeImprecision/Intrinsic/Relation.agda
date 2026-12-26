module experimental.RuntimeImprecision.Intrinsic.Relation where

-- File Charter:
--   * The value relation over runtime imprecision.  `𝒱` is indexed by an
--     imprecision derivation and an interpretation of its variables, `𝒟`
--     by a runtime derivation, `ℰnt` by an entry; the three are one
--     relation on the grammar `RImp` / `Entry`.  An interpretation is
--     indexed by the correspondence that it interprets.
--   * The stage is charged where a closure's core is read (`𝒟` at `clo`
--     and `atom`), not at the seals and tags around it.  In `≻` the core
--     is read by the guarded relation `G`: at the same stage into `★`
--     (the left seal has been removed, so the left term is smaller), one
--     stage down otherwise.  So there is no mode.

open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl; ≤′-step;
  _<_)
import Data.Fin as Fin
open import Data.Product using (Σ-syntax; _×_; _,_)
import Data.List as List
open import Data.Sum using (_⊎_)
open import Level using (Lift)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ)
open import Coercion using (_!)
open import CastTerms using (Term; $; _·_; _•; _⟨_⟩; blame;
  Value; renameᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.LR.Precision
open import proof.LR.Desc using (⊤₁; tt; ⊥₁; AtomRel; atomRel)
open import proof.LR.Steps
open import proof.LR.Relation using (Dir; ≺; ≻; IsSeal; IsSealᴿ;
  IsInjVarᴿ; IsInj⇒; IsInj∀; baseInj; injOf; ≤′-trans)
open import experimental.RuntimeImprecision.Intrinsic.Syntax
open import experimental.RuntimeImprecision.Intrinsic.World

-- a relation at every world, under an interpretation in it
IRel : ∀ {Δ Δ′} → Corr Δ Δ′ → Set₂
IRel Φ = (w : World) → Env (ΔL w) (ΔR w) Φ → Rel w

-- a right term is typed in the world's right store, at a store
-- preimage of the scope type T
record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , List.[] ⟩ ⊢ M ⦂ preTy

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
  Σ[ tags ∈ (∀ X → Entry ΔL′ Δ′ X ★) ]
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
  𝒱 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Φ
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
  𝒱 d n (X⊑Y {X = X} x) w δ Vl Vr = ℰnt d n w (entryˢ (leaf δ X)) Vl Vr
  𝒱 d n (X⊑★ {X = X} x) w δ Vl Vr = ℰnt d n w (entryˢ (leaf δ X)) Vl Vr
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
    → Φ ⊢ A ⊑ A′ → IRel Φ
  𝒱≤ d {n′} ≤′-refl p = 𝒱 d n′ p
  𝒱≤ d (≤′-step le) p = 𝒱≤ d le p

  -- `≻` at a precision whose right type is `★`: nothing at stage 0, and
  -- otherwise the content read from stage n − 1, or from stage n on a
  -- smaller left term
  G : ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Φ
  G zero p w δ Vl Vr = ⊤₁
  G (suc k) ★⊑★ w δ Vl Vr = star ≻ (suc k) w Vl Vr
  G (suc k) (ι⊑★ {ι = ι}) w δ Vl Vr = Lift _ (baseInj ι Vl Vr)
  G (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar ≻ k p q w δ Vl Vr
  G (suc k) (X⊑★ {X = X} x) w δ Vl Vr =
    ℰnt ≻ (suc k) w (entryˢ (leaf δ X)) Vl Vr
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
  Gᵇ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → Φ ⊢ A ⊑ ★ → IRel Φ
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
    → Φ ⊢ A ⊑ ★ → IRel Φ
  Gᵇ≤ d {m} ≤′-refl p = Gᵇ d m p
  Gᵇ≤ d (≤′-step le) p = Gᵇ≤ d le p

  G≤ : ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → IRel Φ
  G≤ {m} ≤′-refl p = G m p
  G≤ (≤′-step le) p = G≤ le p

  -- an entry: the left value is sealed at α
  ℰnt : Dir → ℕ → (w : World) → ∀ {α B} → Entry (ΔL w) (ΔR w) α B → Rel w
  ℰnt d n w (sealᴸ {α = α} {A} D) (V ⟨ s ⟩) Vr =
    IsSeal α A s × 𝒟 d n w D V Vr
  ℰnt d n w (sealᴸ D) Vl Vr = ⊥₁

  -- a runtime derivation
  𝒟 : Dir → ℕ → (w : World) → ∀ {A B} → RImp (ΔL w) (ΔR w) A B → Rel w
  𝒟 d n w (sealᴿ {B = B} {β} D) V (V′ ⟨ s ⟩) =
    IsSealᴿ (ιʷ w) β B s × 𝒟 d n w D V V′
  𝒟 d n w (sealᴿ D) V V′ = ⊥₁
  𝒟 d n w (tagᴿ {β = β} D) V (V′ ⟨ c ⟩) =
    IsInjVarᴿ (ιʷ w) β c × 𝒟 d n w D V V′
  𝒟 d n w (tagᴿ D) V V′ = ⊥₁
  𝒟 d zero w (atom A A′ R ρl ρr eA eB) V V′ = ⊤₁
  𝒟 d (suc k) w (atom A A′ R ρl ρr eA eB) V V′ =
    Lift _ (atomRel R ρl ρr (ιʷ w) k V V′)
  𝒟 ≺ zero w (clo p δ eA eB) V V′ = ⊤₁
  𝒟 ≺ (suc k) w (clo p δ eA eB) V V′ = 𝒱 ≺ k p w δ V V′
  𝒟 ≻ n w (clo p δ eA eB) V V′ = G n p w δ V V′

  -- `★`: both are injections, compared by the left ground
  star : Dir → ℕ → (w : World) → Rel w
  star d n w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround d n w g W Vr
  star d n w Vl Vr = ⊥₁

  starGround : Dir → ℕ → (w : World) → ∀ {G} → Ground G → Rel w
  starGround d n w (＇ X) W Vr = ℰnt d n w (tag w X) W Vr
  starGround d n w (‵ ι) W Vr = Lift _ (baseInj ι W Vr)
  starGround d zero w ★⇒★ W Vr = ⊤₁
  starGround d (suc k) w ★⇒★ W Vr =
    funStar d k (★⊑★ {Φ = []}) ★⊑★ w [] W Vr
  starGround d zero w ∀★ W Vr = ⊤₁
  starGround d (suc k) w ∀★ W Vr =
    allDeadStar d k (★⊑★ {Φ = dead []}) w [] W Vr

  -- functions: related argument values in any future, the right one
  -- typed, give related results
  funRel : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → IRel Φ
  funRel d n {A′ = A′} p q w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) Wl Wr → Value Wl → Value Wr
    → 𝒱≤ d le p w′ (δ ↑ᴵ e) Wl Wr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) q w″ ((δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

  funStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★ → IRel Φ
  funStar d n p q w δ Vl (Wr ⟨ c ⟩) = IsInj⇒ c × funRel d n p q w δ Vl Wr
  funStar d n p q w δ Vl Vr = ⊥₁

  -- both instantiate, at a new pair of names; the producer chooses the
  -- new left name's tag (notes/step2-f2-options.md, A+)
  allPair : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B → IRel Φ
  allPair d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) Fin.zero ★ ]
      ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (pair (entryᴺ np)
            (renI wk↪ᵗ (ρᴺ np) (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr •)

  -- only the left instantiates, at a new left name, tagged as the
  -- producer chooses
  allOnly : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B → IRel Φ
  allOnly d n p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (no : NewOnly w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) Fin.zero ★ ]
      ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (only (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- only the left instantiates, at a new left name linked to the
  -- existing right name that Y stands for (notes/step2-q-check.md):
  -- `allOnly` with a link entry in place of a left-only one
  allLink : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → (Y : TyVar Δ′) → link Y Φ ⊢ A ⊑ B → IRel Φ
  allLink d n Y p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (nl : NewLink w′ (δr (δ ↑ᴵ e) Y))
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) Fin.zero ★ ]
      ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (link (entryᴸ nl) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e))
            (link-eq (δ ↑ᴵ e) Y nl) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- the same in `≻` into `★`, guarded (notes/logrel-dgg.md, F2), read
  -- at positive stages only: at stage k + 1 the body is read at every
  -- stage n′ ≤ k + 1, by `Gᵇ` (which is `𝒱` there at positive stages)
  allOnlyG : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → only Φ ⊢ A ⊑ ★ → IRel Φ
  allOnlyG d zero p w δ Vl Vr = ⊤₁
  allOnlyG d (suc k) p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ suc k) (no : NewOnly w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔR w′) Fin.zero ★ ]
      ℰᵍ d n′ (leftW w′ t)
        (λ le′ w″ e′ → Gᵇ≤ d (≤′-trans le′ le) p w″
          (only (entryᴼ no) (renI wk↪ᵗ id↪ᵗ (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, with a dead variable: both
  -- instantiate, at a new pair of names, as in the pair clause, and the
  -- bodies are related at p.  The dead variable's leaf, the new left
  -- name's entry, is never read.  At `★⊑★` this is `∀★` against an
  -- injection at `∀★` (Section 6.5), and `★`'s `∀★` payload.
  allDead : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} → dead Φ ⊢ A ⊑ ★ → IRel Φ
  allDead d n p w δ Vl Wr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    → Σ[ t ∈ Entry (suc (ΔL w′)) (ΔRᴺ np) Fin.zero ★ ]
      ℰᵍ d n′ (pairW w′ np t)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (dead (entryᴺ np)
            (renI wk↪ᵗ (ρᴺ np) (δ ↑ᴵ e)) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl •) (renameᵗᵐ (ρS e) Wr •)

  allDeadStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → IRel Φ
  allDeadStar d n p w δ Vl (Wr ⟨ c ⟩) = IsInj∀ c × allDead d n p w δ Vl Wr
  allDeadStar d n p w δ Vl Vr = ⊥₁

------------------------------------------------------------------------
-- The expression relation
------------------------------------------------------------------------

ℰ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Φ
ℰ d n p w δ = ℰᵍ d n w (λ le w′ e → 𝒱≤ d le p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Typed values
------------------------------------------------------------------------

-- related values whose right value is typed at its right type: the
-- hypothesis of the cast lemma and the fundamental lemma's
-- environments (notes/logrel-dgg.md, Section 7, "Typing the right")
𝒱ᵀ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → IRel Φ
𝒱ᵀ d n {A′ = A′} p w δ Vl Vr =
  Typedᴿ w (substᵗ (δr δ) A′) Vr × 𝒱 d n p w δ Vl Vr
