module proof.LR.Relation where

-- File Charter:
--   * The step-indexed Kripke logical relation for the dynamic gradual
--     guarantee (notes/logrel-dgg.md, Sections 6 and 6.11), in two
--     directions: `≺` counts the left program's steps, `≻` the right
--     program's.
--   * `𝒱 d n p w δ Vl Vr`: the value relation at stage n, indexed by a
--     two-context precision derivation p, in world w, under an
--     interpretation δ of p's type variables.  `ℰ d n p w δ Ml Mr` is
--     its expression closure.
--   * An interpretation gives each left variable a left type and a
--     leaf: either a syntactic entry (`proof.LR.Desc`, a store-variable
--     leaf, read on demand) or a semantic relation (a type
--     application's bound variable after its reveal, built by the `∀`
--     clause from a descriptor and defined only below the clause's
--     stage).
--   * Well-foundedness:
--       - the value relation recurses on p at one stage;
--       - every leaf entry has a left seal, so it is read one stage down
--         (`≺`, or `≻` with a right wrapper), or by the guarded relation
--         `G` at the same stage after peeling a seal (`≻`, left-only);
--       - `G` reads the same stage only through tags and entries, each
--         of which peels the left term, or through the guarded left-only
--         clause (`allOnlyG`), whose body `Gᵇ` reads the same stage only
--         at a smaller body and whose leaf is bounded one stage down;
--         every other call drops the stage;
--       - the semantic leaves and the stage-bounded helpers recurse on
--         `≤′` proofs.
--   * The guard convention for `≻` (Section 6.6): a relation whose
--     right type is `★` is `G`, whose stage-n content reads stage n − 1
--     (or the same stage on a smaller left term).  The `∀⊑`-into-`★`
--     clause is read at the same stage, its new variable's leaf one
--     stage down (notes/logrel-dgg.md, F2): the left's instantiation
--     is not counted, so reading it one stage down paid the guard twice.
--   * The `∀⊑`-into-`★` clause also says, at every stage in `≺` and at
--     positive stages in `≻`, that the right value is injected at the
--     ground its body predicts (`injOf`; F1).
--   * Typing the right (notes/logrel-dgg.md, Section 7, "Typing the
--     right"): `Typedᴿ w T M` types M in the world's right store at a
--     store preimage of T.  A function clause takes typed right
--     arguments only; `𝒱ᵀ` is the value relation with the right value
--     typed, the hypothesis of the cast lemma.  Results of runs are
--     typed by preservation (`proof.LR.Expression`, `ℰᵍ-typed`).
--   * Right terms are in the world's right store; tags, descriptors and
--     interpretations are in its right scope (`proof.LR.World`, Design (W)).
--     A `∀` clause gives the right program the store preimages of its
--     type argument and annotation (`PreTy`), at the future it is read
--     in, so it holds vacuously where they name a reserved variable.
--   * The pair clause quantifies over well-formed sealed descriptors
--     (`WFS`); the left-only clause over well-formed ones whose right
--     values have type `★`: an outer right tag, or no wrapper and a core
--     into `★` (`OnlyS`, notes/logrel-dgg.md, Gaps D1 and D2), so that
--     the cast lemma's case 6 can read a left-only clause through a
--     pair clause at a right seal whose representation is `★`, and
--     case 7 at the goal's descriptor behind a right tag and seal.
--   * Right wrappers (`Wrap`: seals and tags at store variables) are
--     peeled by `peelW`.  The left-only leaf behind them reads its
--     descriptor one stage down in `≻` (`laterΩ`; notes/logrel-dgg.md,
--     "The wrapper rule", R1 and D-1), as an entry with the same
--     wrappers does.
--   * `∀★ ⊑ ★` is the pair clause at `★ ⊑ ★` (`starAll`), the same
--     relation as `★`'s `∀★` payload, and the dead-variable clause
--     instantiates at a descriptor's two types too: instantiations at
--     unrelated types (ℕ against 𝔹) are not given by the fundamental
--     lemma's `Λ⊑Λ` (notes/logrel-dgg.md, "`？` at ground `∀★`").

open import Data.Empty using (⊥)
import Data.Fin as Fin
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤′_; ≤′-refl; ≤′-step;
  _<_; _≤_; _<?_; _≤?_; _∸_)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency using (_⊢_∼_; _!; _↪ᵗ_; toRenameᵗ; id↪ᵗ; keep)
open import Conversion using (Conv↓; seal; _↦↓_; `∀↓_; id↓)
open import CastTerms using (Term; $; _·_; _⦂∀_[_]; _⟨_⟩; _↓_; blame;
  Value; renameᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_)
open import Primitives using (Const)
open import Reduction using (StoreChanges; _—↠[_]_; applyStores)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps

------------------------------------------------------------------------
-- Directions and interpretations
------------------------------------------------------------------------

-- which program's steps are counted
data Dir : Set where
  ≺ ≻ : Dir

data Leaf (ΔL ΔR : TyCtx) : Set₁ where
  syn : Entry ΔL ΔR → Leaf ΔL ΔR
  sem : RelΩ ΔL ΔR → Leaf ΔL ΔR

record Interp (Δ Δ′ ΔL ΔR : TyCtx) : Set₁ where
  constructor interp
  field
    δl : Δ ⇒ˢ ΔL
    δr : Δ′ ⇒ˢ ΔR
    leaf : TyVar Δ → Leaf ΔL ΔR

open Interp public

infixr 5 _•ˢ_ _•ˡ_

_•ˢ_ : ∀ {Δ Δ′} → Ty Δ′ → Δ ⇒ˢ Δ′ → suc Δ ⇒ˢ Δ′
(T •ˢ σ) Fin.zero = T
(T •ˢ σ) (Fin.suc X) = σ X

_•ˡ_ : ∀ {Δ ΔL ΔR}
  → Leaf ΔL ΔR → (TyVar Δ → Leaf ΔL ΔR) → TyVar (suc Δ) → Leaf ΔL ΔR
(l •ˡ ls) Fin.zero = l
(l •ˡ ls) (Fin.suc X) = ls X

transportLeaf : ∀ {ΔL ΔR ΔL′ ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Leaf ΔL ΔR → Leaf ΔL′ ΔR′
transportLeaf σL σR (syn e) = syn (renameEntry σL σR e)
transportLeaf σL σR (sem R) = sem (transportΩ σL σR R)

transportI : ∀ {Δ Δ′ ΔL ΔR ΔL′ ΔR′}
  → ΔL ↪ᵗ ΔL′ → ΔR ↪ᵗ ΔR′ → Interp Δ Δ′ ΔL ΔR → Interp Δ Δ′ ΔL′ ΔR′
transportI σL σR (interp δl δr leaf) =
  interp (λ X → renameᵗ (toRenameᵗ σL) (δl X))
    (λ Y → renameᵗ (toRenameᵗ σR) (δr Y))
    (λ X → transportLeaf σL σR (leaf X))

-- along an extension
_↑ᴵ_ : ∀ {Δ Δ′} {w w′ : World}
  → Interp Δ Δ′ (ΔL w) (ΔR w) → w′ ⊒ w → Interp Δ Δ′ (ΔL w′) (ΔR w′)
δ ↑ᴵ e = transportI (ρL e) (ρR e) δ

extPairI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Ty ΔR → Leaf ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) (suc Δ′) ΔL ΔR
extPairI T T′ l (interp δl δr leaf) =
  interp (T •ˢ δl) (T′ •ˢ δr) (l •ˡ leaf)

extOnlyI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL → Leaf ΔL ΔR
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) Δ′ ΔL ΔR
extOnlyI T l (interp δl δr leaf) = interp (T •ˢ δl) δr (l •ˡ leaf)

-- a dead variable occurs nowhere, so its leaf is never read
extDeadI : ∀ {Δ Δ′ ΔL ΔR} → Ty ΔL
  → Interp Δ Δ′ ΔL ΔR → Interp (suc Δ) Δ′ ΔL ΔR
extDeadI T δ = extOnlyI T (sem ⊤Ω) δ

-- the interpretation of a descriptor's own variables
envI : ∀ {Δ Δ′ ΔL ΔR}
  → Vec (Entry ΔL ΔR) Δ → Vec (Ty ΔR) Δ′ → Interp Δ Δ′ ΔL ΔR
envI env envR =
  interp (λ X → entryTy (lookup env X)) (lookup envR)
    (λ X → syn (lookup env X))

-- the empty interpretation, for closed precision derivations
closedI : ∀ {ΔL ΔR} → Interp zero zero ΔL ΔR
closedI = interp (λ ()) (λ ()) (λ ())

------------------------------------------------------------------------
-- Shapes of values
------------------------------------------------------------------------

-- the conversion seals with X, at the representation type R
IsSeal : ∀ {Δ A B} → TyVar Δ → Ty Δ → Conv↓ Δ A B → Set
IsSeal X R (seal X′ R′) = X′ ≡ X × R′ ≡ R
IsSeal X R (c ↦↓ d) = ⊥
IsSeal X R (`∀↓ c) = ⊥
IsSeal X R (id↓ A) = ⊥

-- a right store conversion seals with the scope variable Y, at R
IsSealᴿ : ∀ {Θ Δ A B} → Θ ↪ᵗ Δ → TyVar Δ → Ty Δ → Conv↓ Θ A B → Set
IsSealᴿ ι Y R (seal Y′ R′) =
  toRenameᵗ ι Y′ ≡ Y × renameᵗ (toRenameᵗ ι) R′ ≡ R
IsSealᴿ ι Y R (c ↦↓ d) = ⊥
IsSealᴿ ι Y R (`∀↓ c) = ⊥
IsSealᴿ ι Y R (id↓ A) = ⊥

-- a right store cast injects at the scope variable Y
IsInjVarᴿ : ∀ {Θ Δ} {μ} {A B : Ty Θ} → Θ ↪ᵗ Δ → TyVar Δ → μ ⊢ A ∼ B → Set
IsInjVarᴿ ι Y (_! ⦃ Gᵍ = ＇ Y′ ⦄ c) = toRenameᵗ ι Y′ ≡ Y
IsInjVarᴿ ι Y c = ⊥

-- a property of the store preimages of a scope type: vacuous when the
-- type names a reserved variable
PreTy : ∀ {Θ Δ} → Θ ↪ᵗ Δ → Ty Δ → (Ty Θ → Set) → Set
PreTy ι T P = ∀ T₀ → T ≡ renameᵗ (toRenameᵗ ι) T₀ → P T₀

-- a right term is typed in the world's right store, at a store
-- preimage of the scope type T
record Typedᴿ (w : World) (T : Ty (ΔR w)) (M : Term (storeR w)) : Set where
  constructor typedᴿ
  field
    preTy : Ty (storeR w)
    preTy≡ : T ≡ renameᵗ (toRenameᵗ (ιʷ w)) preTy
    typed : ⟨ storeR w , ΣR w , [] ⟩ ⊢ M ⦂ preTy

IsInjBase : ∀ {Δ} {μ} {A B : Ty Δ} → Base → μ ⊢ A ∼ B → Set
IsInjBase ι (_! ⦃ Gᵍ = ‵ ι′ ⦄ c) = ι′ ≡ ι
IsInjBase ι c = ⊥

IsInj⇒ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
IsInj⇒ (_! ⦃ Gᵍ = ★⇒★ ⦄ c) = ⊤
IsInj⇒ c = ⊥

IsInj∀ : ∀ {Δ} {μ} {A B : Ty Δ} → μ ⊢ A ∼ B → Set
IsInj∀ (_! ⦃ Gᵍ = ∀★ ⦄ c) = ⊤
IsInj∀ c = ⊥

-- a constant against its injection at a base type
baseInj : ∀ {ΔL ΔR} → Base → Term ΔL → Term ΔR → Set
baseInj ι ($ κ) (W ⟨ c ⟩) = IsInjBase ι c × W ≡ $ κ
baseInj ι Vl Vr = ⊥

-- a value injected at `★ → ★`, or at `∀★`
injFun injAll : ∀ {Θ} → Term Θ → Set
injFun (W ⟨ c ⟩) = IsInj⇒ c
injFun V = ⊥
injAll (W ⟨ c ⟩) = IsInj∀ c
injAll V = ⊥

-- the ground at which a left-only `∀`'s body into `★` says the right
-- value is injected (notes/logrel-dgg.md, F1): `★ → ★` for a function,
-- `∀★` for a `∀` over a dead variable, and the inner body's ground for
-- a `∀` over a left-only one.  The other derivations are not bodies.
injOf : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → ∀ {Θ} → Term Θ → Set
injOf (⇒⊑★ p q) V = injFun V
injOf (∀⊑ Anv z p) V = injOf p V
injOf ∀★⊑★ V = injAll V
injOf (∀⊑★ ns p) V = injAll V
injOf p V = ⊤

------------------------------------------------------------------------
-- Peeling a list of seals around a semantic relation
------------------------------------------------------------------------

peelSL : ∀ {ΘL ΘR Θ} → List (TyVar ΘL) → Desc ΘL ΘR
  → (Term ΘL → Term Θ → Set) → Term ΘL → Term Θ → Set
peelSL [] c P V V′ = P V V′
peelSL (X ∷ Xs) c P (V ↓ s) V′ = IsSeal X (repL Xs c) s × peelSL Xs c P V V′
peelSL (X ∷ Xs) c P V V′ = ⊥

-- peel one right wrapper, whose contents have type R, then P
peelW : ∀ {ΘR Θ} → Θ ↪ᵗ ΘR → Wrap ΘR → Ty ΘR → (Term Θ → Set)
  → Term Θ → Set
peelW ι (rseal Y) R P (V ↓ s) = IsSealᴿ ι Y R s × P V
peelW ι (rseal Y) R P V = ⊥
peelW ι (rtag Y) R P (V ⟨ c ⟩) = IsInjVarᴿ ι Y c × P V
peelW ι (rtag Y) R P V = ⊥

peelSR : ∀ {ΘL ΘR Θ} → Θ ↪ᵗ ΘR → List (Wrap ΘR) → Desc ΘL ΘR
  → (Term ΘL → Term Θ → Set) → Term ΘL → Term Θ → Set
peelSR ι [] c P V V′ = P V V′
peelSR ι (W ∷ Ys) c P V V′ = peelW ι W (repR Ys c) (peelSR ι Ys c P V) V′

------------------------------------------------------------------------
-- The generic expression closure
------------------------------------------------------------------------

-- a value relation at the futures of w, at every stage up to n
VRel : ℕ → World → Set₁
VRel n w = ∀ {n′} → n′ ≤′ n → (w′ : World) → w′ ⊒ w
  → Term (ΔL w′) → Term (storeR w′) → Set

-- the world after two reductions, with chosen tags for the new left
-- store variables; the right ran in its store, taking reserved scope
-- variables first
Arrive : ∀ {ΔL′ ΘR′} (n n′ : ℕ) (w : World)
  → StoreChanges (ΔL w) ΔL′ → StoreChanges (storeR w) ΘR′
  → VRel n w → n′ ≤′ n → Term ΔL′ → Term ΘR′ → Set
Arrive {ΔL′} {ΘR′} n n′ w χsL χsR VR le Vl Vr =
  Σ[ Δ′ ∈ TyCtx ] Σ[ p′ ∈ Prefix ΘR′ Δ′ ] Σ[ ρ ∈ ΔR w ↪ᵗ Δ′ ]
  Σ[ st ∈ Steps (pre w) χsR p′ ρ ]
  Σ[ tags ∈ (TyVar ΔL′ → Tag ΔL′ Δ′) ]
  Σ[ ok ∈ (∀ X → tags (toRenameᵗ (embedᶜˢ χsL) X)
                   ≡ renameTag (embedᶜˢ χsL) ρ (tag w X)) ]
    VR le (mkWorld ΔL′ Δ′ tags ΘR′ p′ (applyStores χsR (ΣR w)))
      (ext (embedᶜˢ χsL) ρ (embedᶜˢ χsR) (coh-steps st)
        (Steps-grows st) ok (StoreRen-steps χsR)) Vl Vr

ℰᵍ : Dir → (n : ℕ) (w : World) → VRel n w
  → Term (ΔL w) → Term (storeR w) → Set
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
-- Stage arithmetic
------------------------------------------------------------------------

≤′-trans : ∀ {a b c} → a ≤′ b → b ≤′ c → a ≤′ c
≤′-trans ab ≤′-refl = ab
≤′-trans ab (≤′-step bc) = ≤′-step (≤′-trans ab bc)

-- the bound of the guarded left-only clause's leaf (F2)
∸1-≤′ : ∀ {n′ k} → n′ ≤′ suc k → n′ ∸ 1 ≤′ k
∸1-≤′ ≤′-refl = ≤′-refl
∸1-≤′ {zero} (≤′-step le) = le
∸1-≤′ {suc n′} (≤′-step le) = ≤′-trans (≤′-step ≤′-refl) le

------------------------------------------------------------------------
-- The value relation
------------------------------------------------------------------------

-- how an entry's contents are read: one stage down, or by `G` at the
-- same stage (`≻`, no right wrapper)
data Mode : Set where
  later guarded : Mode

modeOf : ∀ {ΔR} → Dir → List (Wrap ΔR) → Mode
modeOf ≻ [] = guarded
modeOf ≻ (W ∷ Ys) = later
modeOf ≺ Ys = later

-- a relation read one stage down (`⊤` at stage 0): the left-only leaf
-- behind right wrappers in `≻` (notes/logrel-dgg.md, "The wrapper
-- rule", R1 and D-1)
laterΩ : ∀ {ΔL ΔR} → RelΩ ΔL ΔR → RelΩ ΔL ΔR
laterΩ R zero w τL τR V V′ = ⊤
laterΩ R (suc k) w τL τR V V′ = R k w τL τR V V′

mutual
  𝒱 : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  𝒱 ≺ n ★⊑★ w δ Vl Vr = star ≺ n w Vl Vr
  𝒱 ≻ n p@★⊑★ w δ Vl Vr = G n p w δ Vl Vr
  𝒱 d n ι⊑ι w δ Vl Vr = Σ[ κ ∈ Const ] (Vl ≡ $ κ × Vr ≡ $ κ)
  𝒱 d n (X⊑Y {X = X} x) w δ Vl Vr = leafRel d n w (leaf δ X) Vl Vr
  𝒱 d n (⇒⊑⇒ p q) w δ Vl Vr = funRel d n p q w δ Vl Vr
  𝒱 d n (∀⊑∀ p) w δ Vl Vr = allPair d n p w δ Vl Vr
  𝒱 ≺ n (⇒⊑★ p q) w δ Vl Vr = funStar ≺ n p q w δ Vl Vr
  𝒱 ≻ n r@(⇒⊑★ p q) w δ Vl Vr = G n r w δ Vl Vr
  𝒱 ≺ n (ι⊑★ {ι = ι}) w δ Vl Vr = baseInj ι Vl Vr
  𝒱 ≻ n p@ι⊑★ w δ Vl Vr = G n p w δ Vl Vr
  𝒱 d n (X⊑★ {X = X} x) w δ Vl Vr = leafRel d n w (leaf δ X) Vl Vr
  𝒱 ≺ n {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnly ≺ n p w δ Vl Vr
  𝒱 ≺ n (∀⊑ Anv z p) w δ Vl Vr = allOnly ≺ n p w δ Vl Vr
  𝒱 ≻ n {A′ = ★} r@(∀⊑ Anv z p) w δ Vl Vr = G n r w δ Vl Vr
  𝒱 ≻ n (∀⊑ Anv z p) w δ Vl Vr = allOnly ≻ n p w δ Vl Vr
  𝒱 ≺ n ∀★⊑★ w δ Vl Vr = starAll ≺ n w Vl Vr
  𝒱 ≻ n p@∀★⊑★ w δ Vl Vr = G n p w δ Vl Vr
  𝒱 ≺ n (∀⊑★ ns p) w δ Vl Vr = allDeadStar ≺ n p w δ Vl Vr
  𝒱 ≻ n r@(∀⊑★ ns p) w δ Vl Vr = G n r w δ Vl Vr
  𝒱 d n bot-elim w δ Vl Vr = ⊥
  𝒱 d n bot⊑★ w δ Vl Vr = ⊥

  -- the value relation at a lower stage
  𝒱≤ : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  𝒱≤ d {n′} ≤′-refl p = 𝒱 d n′ p
  𝒱≤ d (≤′-step le) p = 𝒱≤ d le p

  -- the value relation strictly below n
  𝒱< : Dir → ∀ {m n} → suc m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  𝒱< d {m} ≤′-refl p = 𝒱 d m p
  𝒱< d (≤′-step lt) p = 𝒱< d lt p

  -- `≻` at a precision whose right type is `★`: nothing at stage 0, and
  -- otherwise the content read from stage n − 1, or from stage n on a
  -- smaller left term
  G : ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  G zero p w δ Vl Vr = ⊤
  G (suc k) ★⊑★ w δ Vl Vr = star ≻ (suc k) w Vl Vr
  G (suc k) (ι⊑★ {ι = ι}) w δ Vl Vr = baseInj ι Vl Vr
  G (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar ≻ k p q w δ Vl Vr
  G (suc k) (X⊑★ {X = X} x) w δ Vl Vr = leafRel ≻ (suc k) w (leaf δ X) Vl Vr
  G (suc k) {A′ = ★} (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG ≻ (suc k) p w δ Vl Vr
  G (suc k) ∀★⊑★ w δ Vl Vr = starAll ≻ k w Vl Vr
  G (suc k) (∀⊑★ ns p) w δ Vl Vr = allDeadStar ≻ k p w δ Vl Vr
  G (suc k) bot⊑★ w δ Vl Vr = ⊥
  G (suc k) p w δ Vl Vr = 𝒱 ≻ k p w δ Vl Vr

  -- `G` at the body of a left-only `∀` into `★` (notes/logrel-dgg.md,
  -- F2), used at `≻` only (the direction is a parameter so that `ℰᵍ`
  -- does not compute in the lemmas).  A body is not a variable and its
  -- bound variable occurs in it, so `★`, a base type and a variable are
  -- not bodies, and `Gᵇ` is empty there.  It reads the same stage only
  -- at a smaller body.
  Gᵇ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → Φ ⊢ A ⊑ ★ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  Gᵇ d zero p w δ Vl Vr = ⊤
  Gᵇ d (suc k) (⇒⊑★ p q) w δ Vl Vr = funStar d k p q w δ Vl Vr
  Gᵇ d (suc k) (∀⊑ Anv z p) w δ Vl Vr =
    injOf p Vr × allOnlyG d (suc k) p w δ Vl Vr
  Gᵇ d (suc k) ∀★⊑★ w δ Vl Vr = starAll d k w Vl Vr
  Gᵇ d (suc k) (∀⊑★ ns p) w δ Vl Vr = allDeadStar d k p w δ Vl Vr
  Gᵇ d (suc k) ★⊑★ w δ Vl Vr = ⊥
  Gᵇ d (suc k) ι⊑★ w δ Vl Vr = ⊥
  Gᵇ d (suc k) (X⊑★ x) w δ Vl Vr = ⊥
  Gᵇ d (suc k) bot⊑★ w δ Vl Vr = ⊥

  Gᵇ≤ : Dir → ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → Φ ⊢ A ⊑ ★ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  Gᵇ≤ d {m} ≤′-refl p = Gᵇ d m p
  Gᵇ≤ d (≤′-step le) p = Gᵇ≤ d le p

  G≤ : ∀ {m n} → m ≤′ n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
    → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  G≤ {m} ≤′-refl p = G m p
  G≤ (≤′-step le) p = G≤ le p

  -- a leaf: a syntactic entry, or a semantic relation
  leafRel : Dir → ℕ → (w : World) → Leaf (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  leafRel d n w (syn e) Vl Vr = entry d n w e Vl Vr
  leafRel d n w (sem R) Vl Vr = R n w id↪ᵗ id↪ᵗ Vl Vr

  -- an entry: peel the seals, then read the contents
  entry : Dir → ℕ → (w : World) → Entry (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  entry d n w (seals X Xs Ys c) (V ↓ s) Vr =
    IsSeal X (repL Xs c) s × peelL d n w (modeOf d Ys) Xs Ys c V Vr
  entry d n w (seals X Xs Ys c) Vl Vr = ⊥

  peelL : Dir → ℕ → (w : World) → Mode → List (TyVar (ΔL w))
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  peelL d n w g [] Ys c V Vr = peelR d n w g Ys c V Vr
  peelL d n w g (X ∷ Xs) Ys c (V ↓ s) Vr =
    IsSeal X (repL Xs c) s × peelL d n w g Xs Ys c V Vr
  peelL d n w g (X ∷ Xs) Ys c V Vr = ⊥

  peelR : Dir → ℕ → (w : World) → Mode
    → List (Wrap (ΔR w)) → Desc (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  peelR d n w g [] c V V′ = contents d n w g c V V′
  peelR d n w g (W ∷ Ys) c V V′ =
    peelW (ιʷ w) W (repR Ys c) (peelR d n w g Ys c V) V′

  contents : Dir → ℕ → (w : World) → Mode → Desc (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  contents d zero w later c V V′ = ⊤
  contents d (suc k) w later (desc p env envR) V V′ =
    𝒱 d k p w (envI env envR) V V′
  contents d n w guarded (desc p env envR) V V′ =
    G n p w (envI env envR) V V′

  -- `★`: both are injections, compared by the left ground
  star : Dir → ℕ → (w : World) → Term (ΔL w) → Term (storeR w) → Set
  star d n w (W ⟨ _! ⦃ Gᵍ = g ⦄ c ⟩) Vr = starGround d n w g W Vr
  star d n w Vl Vr = ⊥

  starGround : Dir → ℕ → (w : World) → ∀ {G} → Ground G
    → Term (ΔL w) → Term (storeR w) → Set
  starGround d n w (＇ X) W Vr = tagRel d n w (tag w X) W Vr
  starGround d n w (‵ ι) W Vr = baseInj ι W Vr
  starGround d zero w ★⇒★ W Vr = ⊤
  starGround d (suc k) w ★⇒★ W Vr = starFun d k w W Vr
  starGround d zero w ∀★ W Vr = ⊤
  starGround d (suc k) w ∀★ W Vr = starAll d k w W Vr

  tagRel : Dir → ℕ → (w : World) → Tag (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  tagRel d n w (just Y , e) W (Wr ⟨ c ⟩) =
    IsInjVarᴿ (ιʷ w) Y c × entry d n w e W Wr
  tagRel d n w (just Y , e) W Vr = ⊥
  tagRel d n w (nothing , e) W Vr = entry d n w e W Vr

  starFun : Dir → ℕ → (w : World) → Term (ΔL w) → Term (storeR w) → Set
  starFun d k w W (Wr ⟨ c ⟩) =
    IsInj⇒ c × 𝒱 d k (⇒⊑⇒ {Φ = []} ★⊑★ ★⊑★) w closedI W Wr
  starFun d k w W Vr = ⊥

  -- functions: related argument values in any future, the right one
  -- typed, give related results
  funRel : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    → Φ ⊢ A ⊑ A′ → Φ ⊢ B ⊑ B′ → (w : World)
    → Interp Δ Δ′ (ΔL w) (ΔR w) → Term (ΔL w) → Term (storeR w) → Set
  funRel d n {A′ = A′} p q w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) Wl Wr → Value Wl → Value Wr
    → 𝒱≤ d le p w′ (δ ↑ᴵ e) Wl Wr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Wr
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) q w″ ((δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl · Wl) (renameᵗᵐ (ρS e) Vr · Wr)

  funStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → Φ ⊢ A ⊑ ★ → Φ ⊢ B ⊑ ★ → (w : World)
    → Interp Δ Δ′ (ΔL w) (ΔR w) → Term (ΔL w) → Term (storeR w) → Set
  funStar d n p q w δ Vl (Wr ⟨ c ⟩) = IsInj⇒ c × funRel d n p q w δ Vl Wr
  funStar d n p q w δ Vl Vr = ⊥

  -- a semantic leaf from a descriptor, defined below the stage n′ ≤ n
  leafBelow : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {ΔL ΔR}
    → Desc ΔL ΔR → RelΩ ΔL ΔR
  leafBelow d {n′} le c m w τL τR V V′ with suc m ≤? n′
  ... | yes lt =
    descBelow d (≤′-trans (≤⇒≤′ lt) le) w (renameDesc τL τR c) V V′
  ... | no _ = ⊥

  descBelow : Dir → ∀ {m n} → suc m ≤′ n → (w : World)
    → Desc (ΔL w) (ΔR w) → Term (ΔL w) → Term (storeR w) → Set
  descBelow d lt w (desc p env envR) V V′ = 𝒱< d lt p w (envI env envR) V V′

  -- `≻`, left-only: the leaf is `G` itself, at stages up to n′ ≤ n
  leafG : ∀ {n′ n} → n′ ≤′ n → ∀ {ΔL ΔR} → Desc ΔL ΔR → RelΩ ΔL ΔR
  leafG {n′} le c m w τL τR V V′ with m ≤? n′
  ... | yes le′ = descG (≤′-trans (≤⇒≤′ le′) le) w (renameDesc τL τR c) V V′
  ... | no _ = ⊥

  descG : ∀ {m n} → m ≤′ n → (w : World)
    → Desc (ΔL w) (ΔR w) → Term (ΔL w) → Term (storeR w) → Set
  descG le w (desc p env envR) V V′ = G≤ le p w (envI env envR) V V′

  -- the leaf for a left-only variable, behind the right wrappers Ys:
  -- in `≺` the descriptor below n′; in `≻` with no wrapper `G` up to
  -- n′, and with a wrapper the descriptor one stage down (R1)
  onlyLeaf : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {ΔL ΔR}
    → List (Wrap ΔR) → Desc ΔL ΔR → RelΩ ΔL ΔR
  onlyLeaf ≺ le Ys c = leafBelow ≺ le c
  onlyLeaf ≻ le [] c = leafG le c
  onlyLeaf ≻ le (W ∷ Ys) c = laterΩ (leafBelow ≻ le c)

  -- a sealed descriptor's leaf: peel the seals, then read the
  -- descriptor below n′ at the same stage
  leafBelowS : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {ΔL ΔR}
    → SDesc ΔL ΔR → RelΩ ΔL ΔR
  leafBelowS d le (sdesc Xs Ys c) m w τL τR =
    peelSL (map (renameVar τL) Xs) (renameDesc τL τR c)
      (peelSR (ιʷ w) (map (renameWrap τR) Ys) (renameDesc τL τR c)
        (leafBelow d le c m w τL τR))

  -- both instantiate, at any well-formed sealed descriptor
  allPair : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → pair Φ ⊢ A ⊑ B → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  allPair d n {A = A} {B = B} p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (c : SDesc (ΔL w′) (ΔR w′))
    → WFS c
    → PreTy (ιʷ w′) (rightTyS c) λ T₀ →
      PreTy (keep (ιʷ w′)) (substᵗ (extsᵗ (δr (δ ↑ᴵ e))) B) λ B₀ →
      ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extPairI (leftTyS c) (rightTyS c) (sem (leafBelowS d le c))
            (δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
        (renameᵗᵐ (ρS e) Vr ⦂∀ B₀ [ T₀ ])

  -- a sealed descriptor's leaf for a left-only variable: peel the left
  -- seals and the right wrappers, then the left-only leaf of the
  -- descriptor
  onlyLeafS : Dir → ∀ {n′ n} → n′ ≤′ n → ∀ {ΔL ΔR}
    → SDesc ΔL ΔR → RelΩ ΔL ΔR
  onlyLeafS d le (sdesc Xs Ys c) m w τL τR =
    peelSL (map (renameVar τL) Xs) (renameDesc τL τR c)
      (peelSR (ιʷ w) (map (renameWrap τR) Ys) (renameDesc τL τR c)
        (onlyLeaf d le Ys c m w τL τR))

  -- only the left instantiates, at any well-formed sealed descriptor
  -- whose core relates into `★`
  allOnly : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    → only Φ ⊢ A ⊑ B → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  allOnly d n {A = A} p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (c : SDesc (ΔL w′) (ΔR w′))
    → OnlyS c
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extOnlyI (leftTyS c) (sem (onlyLeafS d le c)) (δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
        (renameᵗᵐ (ρS e) Vr)

  -- the same in `≻` into `★`, guarded (notes/logrel-dgg.md, F2), read
  -- at positive stages only: at stage k + 1 the body is read at every
  -- stage n′ ≤ k + 1, by `Gᵇ` (which is `𝒱` there at positive stages),
  -- and the new variable's leaf is bounded by n′ − 1 ≤ k
  allOnlyG : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → only Φ ⊢ A ⊑ ★ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  allOnlyG d zero p w δ Vl Vr = ⊤
  allOnlyG d (suc k) {A = A} p w δ Vl Vr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ suc k)
      (c : SDesc (ΔL w′) (ΔR w′))
    → OnlyS c
    → ℰᵍ d n′ w′
        (λ le′ w″ e′ → Gᵇ≤ d (≤′-trans le′ le) p w″
          (extOnlyI (leftTyS c) (sem (onlyLeafS d (∸1-≤′ le) c))
            (δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
        (renameᵗᵐ (ρS e) Vr)

  -- left `∀`, right `∀★` payload, with a dead variable: both
  -- instantiate, at a well-formed sealed descriptor's two types, as in
  -- the pair clause (so that `∀X.★` with X dead is `∀★⊑★`)
  allDead : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  allDead d n {A = A} p w δ Vl Wr =
    ∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (c : SDesc (ΔL w′) (ΔR w′))
    → WFS c
    → PreTy (ιʷ w′) (rightTyS c) λ T₀ →
      ℰᵍ d n′ w′
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) p w″
          (extDeadI (leftTyS c) (δ ↑ᴵ e) ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Vl ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS c ])
        (renameᵗᵐ (ρS e) Wr ⦂∀ ★ [ T₀ ])

  allDeadStar : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
    → dead Φ ⊢ A ⊑ ★ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
    → Term (ΔL w) → Term (storeR w) → Set
  allDeadStar d n p w δ Vl (Wr ⟨ c ⟩) = IsInj∀ c × allDead d n p w δ Vl Wr
  allDeadStar d n p w δ Vl Vr = ⊥

  -- `∀★` against an injection at `∀★`: the pair clause at `★⊑★`
  -- (Section 6.5), both instantiate at a well-formed sealed
  -- descriptor's two types and the bodies are related at `★`.  It is
  -- `★`'s `∀★` payload too.  The bodies are read by `starAt`, not `𝒱`,
  -- so that the clause at `∀★⊑★` does not call `𝒱` at the same stage.
  starAll : Dir → ℕ → (w : World) → Term (ΔL w) → Term (storeR w) → Set
  starAll d n w Vl (Wr ⟨ c ⟩) =
    IsInj∀ c
    × (∀ {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
         (c₀ : SDesc (ΔL w′) (ΔR w′))
       → WFS c₀
       → PreTy (ιʷ w′) (rightTyS c₀) λ T₀ →
         ℰᵍ d n′ w′
           (λ le′ w″ e′ → starAt d (≤′-trans le′ le) w″)
           (renameᵗᵐ (ρL e) Vl ⦂∀ ★ [ leftTyS c₀ ])
           (renameᵗᵐ (ρS e) Wr ⦂∀ ★ [ T₀ ]))
  starAll d n w Vl Vr = ⊥

  -- `★` at a stage up to n
  starAt : Dir → ∀ {m n} → m ≤′ n → (w : World)
    → Term (ΔL w) → Term (storeR w) → Set
  starAt ≺ {m} ≤′-refl w = star ≺ m w
  starAt ≻ {m} ≤′-refl w = G m (★⊑★ {Φ = []}) w closedI
  starAt d (≤′-step le) w = starAt d le w

------------------------------------------------------------------------
-- The expression relation
------------------------------------------------------------------------

ℰ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Set
ℰ d n p w δ = ℰᵍ d n w (λ le w′ e → 𝒱≤ d le p w′ (δ ↑ᴵ e))

------------------------------------------------------------------------
-- Typed values
------------------------------------------------------------------------

-- related values whose right value is typed at its right type: the
-- hypothesis of the cast lemma and the fundamental lemma's
-- environments (notes/logrel-dgg.md, Section 7, "Typing the right")
𝒱ᵀ : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  → Φ ⊢ A ⊑ A′ → (w : World) → Interp Δ Δ′ (ΔL w) (ΔR w)
  → Term (ΔL w) → Term (storeR w) → Set
𝒱ᵀ d n {A′ = A′} p w δ Vl Vr =
  Typedᴿ w (substᵗ (δr δ) A′) Vr × 𝒱 d n p w δ Vl Vr
