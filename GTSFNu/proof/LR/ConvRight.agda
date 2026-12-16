module proof.LR.ConvRight where

-- File Charter:
--   * The right-only conversion lemma (notes/logrel-dgg.md, Section 7,
--     "Gap in the oracle"): the right converts and the left does not
--     move.  A reveal turns values related with the right side's
--     variable as a store variable α′ (sealed on the right) into values
--     related with it as its representation; the conceal turns them
--     back.
--   * Modes: X paired with Y and the right converts Y's store variable
--     (`r-pair`), or no variable is converted and α′ is fresh
--     (`r-none`, the closure of other leaves).
--   * Hypotheses (`RConvI`): X's leaves are tied by `SealR`; the other
--     leaves are the same on both sides and closed under the conversion
--     at hand (`convP`) and under right conversions at store variables
--     created later (`genR`, `genRS`); the clauses' own leaves are
--     closed below the bound (`OracleR`).  The right is in its store:
--     σs, σt are store types for the interpretations' right types, the
--     store preimages of the right type at hand (`PreS`), and a type
--     application allocates in the store (`worldR`, `extR`).
--   * The right store binds the converted variable to its
--     representation (`rcΣ`, and a hypothesis of `FreshR`), so that
--     function clauses' typed arguments stay typed.
--   * In `≻` the right's seal is a right wrapper, so `SealR` reads the
--     other leaf one stage down in both halves (notes/logrel-dgg.md,
--     Section 7, "The wrapper rule").  The conceal borrows that stage
--     from the right's counted step before the concealed value is used:
--     `ConR` reads its target one stage up at the converted variable
--     (`upS`), and the callers pay it (`conBind`, `ℰ-shift≻`).
--   * The lemma, with a reveal and a conceal half, by induction on the
--     precision derivation.  Into `★` the right takes an identity step
--     and the relation reads only the left (`proof.LR.StarAgree`).  At
--     `∀⊑∀` the right instantiates its proxy and the left's
--     instantiation is read from the clause, the mirror of
--     `PairRevL`/`PairConL` in `proof.LR.ConvLemma`.

open import Data.Bool using (Bool; true; false; _∧_; not)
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
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; wk↪ᵗ; toRenameᵗ-∘; _∘↪_)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq;
  renameᵗᵐ-preserves-Value)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import Coercion
open import CastTerms using (Term; `_; ƛ_; _·_; Λ_; _⦂∀_[_]; $; _⊕[_]_;
  _⟨_⟩; blame; Value; renameᵗᵐ; ⇑ᵗᵐ)
import CastTerms as CT
open import Reduction using (_—→_; β-id; seal-unseal; _—→[_]_; bind; keep;
  StoreChange; StoreChanges; applyBody; []; _∷_; ↠-refl; ↠-step;
  applyStores)
open import proof.LR.Steps using (embedᶜˢ; more; none)
open import Data.List using (List; []; _∷_; map)
open import proof.LR.Frame using (Frame; cast; app₂; plug; renameFrame)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (ℰᵍ-zero; _⇔_; iff; to; from; 𝒱-XY;
  𝒱-X★)
open import proof.LR.ConvSyntax
open import proof.LR.ConvBase
open import proof.LR.ConvLemma
open import proof.LR.PrecisionUnique using (↔-unique)
open import proof.LR.ConvMain using (allPair-from; allOnly-from; inst≡;
  revM-fun; revM-all; conM-fun; conM-all; 𝒱-⇒; 𝒱-∀; 𝒱-∀⊑⇒; 𝒱-∀⊑∀;
  𝒱-bot; nv⊑var; ⊑ι-closed; pre∀; ℰ-pairI)
open import proof.LR.StarAgree

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Modes
------------------------------------------------------------------------

data RMode {Δ Δ′} (Φ : Corr Δ Δ′) (X : TyVar Δ) (ΘR : TyCtx) : Set where
  -- X is paired with Y, and the right converts its store variable α′
  r-pair : ∀ {Y} → Φ ∋ X ↔ Y → TyVar ΘR → RMode Φ X ΘR
  -- no variable is the converted one: the store variable and the
  -- representation are given
  r-none : TyVar ΘR → Ty ΘR → RMode Φ X ΘR

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  -- the store variable and the representation
  rα : RMode Φ X ΘR → TyVar ΘR
  rα (r-pair x α′) = α′
  rα (r-none α′ R′) = α′

  rR : RMode Φ X ΘR → (Δ′ ⇒ˢ ΘR) → Ty ΘR
  rR (r-pair {Y = Y} x α′) σ = σ Y
  rR (r-none α′ R′) σ = R′

  -- the right side's conversion, as an optional one that is present
  rcR : RMode Φ X ΘR → (Δ′ ⇒ˢ ΘR) → RConv ΘR
  rcR m σ = just (rα m , rR m σ)

  -- the variables that are not converted
  OtherR : RMode Φ X ΘR → TyVar Δ → Set
  OtherR (r-pair x α′) Z = Z ≢ X
  OtherR (r-none α′ R′) Z = ⊤

  RMode-↑ : ∀ {ΘR′} → ΘR ↪ᵗ ΘR′ → RMode Φ X ΘR → RMode Φ X ΘR′
  RMode-↑ ρ (r-pair x α′) = r-pair x (toRenameᵗ ρ α′)
  RMode-↑ ρ (r-none α′ R′) = r-none (toRenameᵗ ρ α′) (renameᵗ (toRenameᵗ ρ) R′)

  rR-↑ : ∀ {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR) σ
    → rR (RMode-↑ ρ m) (λ Y → renameᵗ (toRenameᵗ ρ) (σ Y))
      ≡ renameᵗ (toRenameᵗ ρ) (rR m σ)
  rR-↑ ρ (r-pair x α′) σ = refl
  rR-↑ ρ (r-none α′ R′) σ = refl

  rα-↑ : ∀ {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR)
    → rα (RMode-↑ ρ m) ≡ toRenameᵗ ρ (rα m)
  rα-↑ ρ (r-pair x α′) = refl
  rα-↑ ρ (r-none α′ R′) = refl

  rcR-↑ : ∀ {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR) σ
    → rcR (RMode-↑ ρ m) (λ Y → renameᵗ (toRenameᵗ ρ) (σ Y))
      ≡ renRConv ρ (rcR m σ)
  rcR-↑ ρ m σ = cong₂ (λ a b → just (a , b)) (rα-↑ ρ m) (rR-↑ ρ m σ)

  OtherR-↑ : ∀ {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR) Z
    → OtherR (RMode-↑ ρ m) Z → OtherR m Z
  OtherR-↑ ρ (r-pair x α′) Z o = o
  OtherR-↑ ρ (r-none α′ R′) Z o = o

  -- a left-only variable is never the converted one
  OtherR-only : ∀ (m : RMode Φ X ΘR) {Z} → Φ ∋ Z only → OtherR m Z
  OtherR-only (r-pair x α′) z refl = ↔-only-⊥ x z
  OtherR-only (r-none α′ R′) z = tt

-- under a binder
RMode-pair : ∀ {Φ : Corr Δ Δ′} {X} → RMode Φ X ΘR
  → RMode (pair Φ) (suc X) ΘR
RMode-pair (r-pair x α′) = r-pair (↔-pair x) α′
RMode-pair (r-none α′ R′) = r-none α′ R′

RMode-only : ∀ {Φ : Corr Δ Δ′} {X} → RMode Φ X ΘR
  → RMode (only Φ) (suc X) ΘR
RMode-only (r-pair x α′) = r-pair (↔-only x) α′
RMode-only (r-none α′ R′) = r-none α′ R′

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  rα-pair : ∀ (m : RMode Φ X ΘR) → rα (RMode-pair m) ≡ rα m
  rα-pair (r-pair x α′) = refl
  rα-pair (r-none α′ R′) = refl

  rR-pair : ∀ (m : RMode Φ X ΘR) σ T′
    → rR (RMode-pair m) (T′ •ˢ σ) ≡ rR m σ
  rR-pair (r-pair x α′) σ T′ = refl
  rR-pair (r-none α′ R′) σ T′ = refl

  rα-only : ∀ (m : RMode Φ X ΘR) → rα (RMode-only m) ≡ rα m
  rα-only (r-pair x α′) = refl
  rα-only (r-none α′ R′) = refl

  rR-only : ∀ (m : RMode Φ X ΘR) σ → rR (RMode-only m) σ ≡ rR m σ
  rR-only (r-pair x α′) σ = refl
  rR-only (r-none α′ R′) σ = refl

  OtherR-pair : ∀ (m : RMode Φ X ΘR) Z
    → OtherR (RMode-pair m) (suc Z) → OtherR m Z
  OtherR-pair (r-pair x α′) Z o = λ eq → o (cong suc eq)
  OtherR-pair (r-none α′ R′) Z o = tt

  OtherR-only′ : ∀ (m : RMode Φ X ΘR) Z
    → OtherR (RMode-only m) (suc Z) → OtherR m Z
  OtherR-only′ (r-pair x α′) Z o = λ eq → o (cong suc eq)
  OtherR-only′ (r-none α′ R′) Z o = tt

------------------------------------------------------------------------
-- Closure under right conversions at new store variables
------------------------------------------------------------------------

-- a right store variable created after the extension's source
NewR : ∀ {w w′ : World} → w′ ⊒ w → TyVar (storeR w′) → Set
NewR e β′ = ∀ Y → toRenameᵗ (ρS e) Y ≢ β′

-- a paired leaf with right store type T′, closed under later right
-- conversions
FreshR : Dir → (w : World) → Leaf (ΔL w) (ΔR w) → Ty (storeR w) → Set
FreshR d w L T′ =
  ∀ {w′} (e : w′ ⊒ w) {β′ R′} → NewR e β′ → RCΣ w′ (just (β′ , R′))
  → ∀ {k} (s′ : Spot β′)
  → (∀ {Vl Vr} → Value Vl → Value Vr
       → leafRel d k w′ (transportLeaf (ρL e) (ρR e) L) Vl Vr
       → ℰL d k w′ (transportLeaf (ρL e) (ρR e) L) Vl
           (Vr ⟨ rev s′ R′ (renameᵗ (toRenameᵗ (ρS e)) T′) ⟩))
    × (∀ {Vl Wr} → Value Vl → Value Wr
       → leafRel d k w′ (transportLeaf (ρL e) (ρR e) L) Vl Wr
       → ℰL d k w′ (transportLeaf (ρL e) (ρR e) L) Vl
           (Wr ⟨ con s′ R′ (renameᵗ (toRenameᵗ (ρS e)) T′) ⟩))

-- the clauses' leaves, for bounds up to N, at each store preimage of
-- the descriptor's right type
OracleR : Dir → ℕ → Set
OracleR d N =
  ∀ {w} {n′ n} (le : n′ ≤′ n) → n′ ≤ N → (c : SDesc (ΔL w) (ΔR w))
  → WFS c → PreTy (ιʷ w) (rightTyS c) λ T₀
  → FreshR d w (sem (leafBelowS d le c)) T₀

OracleR-down : ∀ {d N N′} → N′ ≤ N → OracleR d N → OracleR d N′
OracleR-down le o l b c wf = o l (≤-trans b le) c wf

-- an other variable's leaf under the conversion at hand, in every
-- future; the store variable and the types are in the right store
ConvLeafR : Dir → ℕ → (w : World) → TyVar (storeR w) → Ty (storeR w)
  → (Ls Lt : Leaf (ΔL w) (ΔR w)) → Ty (storeR w) → Set
ConvLeafR d N w α′ R′ Ls Lt T′ =
  ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ N → (s′ : Spot (toRenameᵗ (ρS e) α′))
  → (∀ {Vl Vr} → Value Vl → Value Vr
       → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Ls) Vl Vr
       → ℰL d k w′ (transportLeaf (ρL e) (ρR e) Lt) Vl
           (Vr ⟨ rev s′ (renameᵗ (toRenameᵗ (ρS e)) R′)
                   (renameᵗ (toRenameᵗ (ρS e)) T′) ⟩))
    × (∀ {Vl Wr} → Value Vl → Value Wr
       → leafRel d k w′ (transportLeaf (ρL e) (ρR e) Lt) Vl Wr
       → ℰL d k w′ (transportLeaf (ρL e) (ρR e) Ls) Vl
           (Wr ⟨ con s′ (renameᵗ (toRenameᵗ (ρS e)) R′)
                   (renameᵗ (toRenameᵗ (ρS e)) T′) ⟩))

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

-- the stage of a right-sealed leaf's contents: the same in `≺`, one
-- down in `≻`
rStage : Dir → ℕ → ℕ
rStage ≺ k = k
rStage ≻ k = pred k

-- the bound for sealing: inclusive in `≺`, strict in `≻`
rBelow : Dir → ℕ → ℕ → Set
rBelow ≺ k N = k ≤ N
rBelow ≻ k N = k < N

-- the stages at which a conceal is needed
ConBR : Dir → ℕ → ℕ → Set
ConBR ≺ k N = k ≤ N
ConBR ≻ k N = k < N

ConBR-≤ : ∀ d {k N} → ConBR d k N → k ≤ N
ConBR-≤ ≺ cb = cb
ConBR-≤ ≻ cb = <⇒≤ cb

ConBR-down : ∀ d {k n N} → k ≤ n → ConBR d n N → ConBR d k N
ConBR-down ≺ le cb = ≤-trans le cb
ConBR-down ≻ le cb = ≤-<-trans le cb

-- The conceal's bound by mode: `ConBR` for the converted variable's
-- seal hypothesis, and up to the bound in mode none, where no variable
-- is converted.
isNoneR : ∀ {Φ : Corr Δ Δ′} {X} → RMode Φ X ΘR → Bool
isNoneR (r-pair x α′) = false
isNoneR (r-none α′ R′) = true

ConRb : Dir → Bool → ℕ → ℕ → Set
ConRb d false k N = ConBR d k N
ConRb d true k N = k ≤ N

ConRm : ∀ {Φ : Corr Δ Δ′} {X} → Dir → RMode Φ X ΘR → ℕ → ℕ → Set
ConRm d m k N = ConRb d (isNoneR m) k N

ConRb-≤ : ∀ d b {k N} → ConRb d b k N → k ≤ N
ConRb-≤ d false cb = ConBR-≤ d cb
ConRb-≤ d true cb = cb

ConRb-down : ∀ d b {k n N} → k ≤ n → ConRb d b n N → ConRb d b k N
ConRb-down d false le cb = ConBR-down d le cb
ConRb-down d true le cb = ≤-trans le cb

ConBR→ConRb : ∀ d b {k N} → ConBR d k N → ConRb d b k N
ConBR→ConRb d false cb = cb
ConBR→ConRb d true cb = ConBR-≤ d cb

module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  isNoneR-↑ : ∀ {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR)
    → isNoneR (RMode-↑ ρ m) ≡ isNoneR m
  isNoneR-↑ ρ (r-pair x α′) = refl
  isNoneR-↑ ρ (r-none α′ R′) = refl

  isNoneR-pair : (m : RMode Φ X ΘR) → isNoneR (RMode-pair m) ≡ isNoneR m
  isNoneR-pair (r-pair x α′) = refl
  isNoneR-pair (r-none α′ R′) = refl

  isNoneR-only : (m : RMode Φ X ΘR) → isNoneR (RMode-only m) ≡ isNoneR m
  isNoneR-only (r-pair x α′) = refl
  isNoneR-only (r-none α′ R′) = refl

  -- the bound of a mode moved to a future, at a lower stage
  ConRm-↑ : ∀ d {ΘR′} (ρ : ΘR ↪ᵗ ΘR′) (m : RMode Φ X ΘR) {k n N} → k ≤ n
    → ConRm d m n N → ConRm d (RMode-↑ ρ m) k N
  ConRm-↑ d ρ m le cb =
    subst (λ b → ConRb d b _ _) (sym (isNoneR-↑ ρ m))
      (ConRb-down d (isNoneR m) le cb)

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} where

  -- the converted variable's store type under the source substitution
  SelfR : ∀ {ΘR} → RMode Φ X ΘR → (Δ′ ⇒ˢ ΘR) → Set
  SelfR (r-pair {Y = Y} x α′) σs = σs Y ≡ ＇ α′
  SelfR (r-none α′ R′) σs = ⊤

  -- X's leaves, in every future: the source leaf (δs) holds of values
  -- sealed on the right, at the store type σt Y, whose contents the
  -- target leaf (δt) relates.  Both halves lose a stage in `≻`
  -- (`rStage`): the right's seal is a right wrapper, read one stage
  -- down (notes/logrel-dgg.md, Section 7, "The wrapper rule").  In the
  -- conceal the stage is paid by the right's counted step before the
  -- concealed value is used (`upS`).
  SealR : Dir → ℕ → (w : World) → RMode Φ X (storeR w)
    → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) → Δ′ ⇒ˢ storeR w → Set
  SealR d N w (r-pair {Y = Y} x α′) δs δt σt =
    (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
       → leafRel d k w′ (leaf (δs ↑ᴵ e) X) Vl Vr
       → sealedR (toRenameᵗ (ρS e) α′) ((σt ↑ˢ e) Y)
           (leafRel d (rStage d k) w′ (leaf (δt ↑ᴵ e) X)) Vl Vr)
    × (∀ {w′} (e : w′ ⊒ w) {k} → 0 < k → k ≤ N
       → (s′ : Spot (toRenameᵗ (ρS e) α′)) → ∀ {Vl Wr}
       → leafRel d k w′ (leaf (δt ↑ᴵ e) X) Vl Wr
       → leafRel d (rStage d k) w′ (leaf (δs ↑ᴵ e) X) Vl
           (Wr ⟨ sealᶜ s′ ((σt ↑ˢ e) Y) ⟩))
  SealR d N w (r-none α′ R′) δs δt σt = ⊤

  -- σs, σt: the store preimages of δs's and δt's right types
  record RConvI (d : Dir) (N : ℕ) (w : World) (m : RMode Φ X (storeR w))
      (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
      (σs σt : Δ′ ⇒ˢ storeR w) : Set₁ where
    field
      goodS : GoodI δs
      goodT : GoodI δt
      selfR : SelfR m σs
      tyL : ∀ Z → δl δs Z ≡ δl δt Z
      tyR : ∀ Y′ → replaceTy (rα m) (rR m σt) (σs Y′) ≡ σt Y′
      rcΣ : RCΣ w (rcR m σt)
      leafO : ∀ Z → OtherR m Z → leaf δs Z ≈ˡ leaf δt Z
      convP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → OtherR m Z
        → ConvLeafR d N w (rα m) (rR m σt) (leaf δs Z) (leaf δt Z) (σs Y′)
      genR : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → FreshR d w (leaf δt Z) (σt Y′)
      genRS : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → FreshR d w (leaf δs Z) (σs Y′)
      sealR : SealR d N w m δs δt σt
      oracleR : OracleR d N

  open RConvI public

  -- the two interpretations agree on the left
  agreeR : ∀ {d N w} {m : RMode Φ X (storeR w)} {δs δt σs σt}
    → RConvI d N w m δs δt σs σt → Φ ⊢ δs ≈ᴸ δt
  δl≡ᴸ (agreeR h) = tyL h
  leaf≈ᴸ (agreeR {m = m} h) {Z} z = leafO h Z (OtherR-only m z)

-- an interpretation whose leaves are closed under later right
-- conversions; σ gives the store preimages of its right types
record FreshIR {Δ Δ′} (Φ : Corr Δ Δ′) (d : Dir) (N : ℕ) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (σ : Δ′ ⇒ˢ storeR w) : Set₁ where
  field
    fgoodR : GoodI δ
    fR : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → FreshR d w (leaf δ Z) (σ Y′)
    forcR : OracleR d N

open FreshIR public

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d N} {w : World}
    {m : RMode Φ X (storeR w)} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} where

  freshTR : RConvI d N w m δs δt σs σt → FreshIR Φ d N w δt σt
  fgoodR (freshTR h) = goodT h
  fR (freshTR h) = genR h
  forcR (freshTR h) = oracleR h

  freshSR : RConvI d N w m δs δt σs σt → FreshIR Φ d N w δs σs
  fgoodR (freshSR h) = goodS h
  fR (freshSR h) = genRS h
  forcR (freshSR h) = oracleR h

------------------------------------------------------------------------
-- Closure moves to future worlds
------------------------------------------------------------------------

NewR-∘ : ∀ {w w′ w″ : World} (e′ : w″ ⊒ w′) (e : w′ ⊒ w) {β′}
  → NewR e′ β′ → NewR (⊒-trans e′ e) β′
NewR-∘ e′ e nb Y eq =
  nb (toRenameᵗ (ρS e) Y) (trans (sym (toRenameᵗ-∘ (ρS e′) (ρS e) Y)) eq)

module _ {d} {w w′ : World} (e : w′ ⊒ w) {L : Leaf (ΔL w) (ΔR w)} where

  private
    L′ = transportLeaf (ρL e) (ρR e) L

  FreshR-↑ : ∀ {T′} → FreshR d w L T′
    → FreshR d w′ L′ (renameᵗ (toRenameᵗ (ρS e)) T′)
  FreshR-↑ {T′} f {w″} e′ {β′} {R′} nb bs {k} s′ =
    (λ {Vl} {Vr} vl vr r →
      ℰL-resp d k w″ (≈ˡ-sym L∘)
        (ℰL-≡ d k w″ L₂ refl
          (cong (λ C → Vr ⟨ rev s′ R′ C ⟩)
            (sym (renameTy-∘ (ρS e′) (ρS e) T′)))
          (proj₁ g vl vr (leafRel-resp d k w″ L∘ r)))) ,
    (λ {Vl} {Wr} vl wr r →
      ℰL-resp d k w″ (≈ˡ-sym L∘)
        (ℰL-≡ d k w″ L₂ refl
          (cong (λ C → Wr ⟨ con s′ R′ C ⟩)
            (sym (renameTy-∘ (ρS e′) (ρS e) T′)))
          (proj₂ g vl wr (leafRel-resp d k w″ L∘ r))))
    where
    L∘ = transportLeaf-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) L
    L₂ = transportLeaf (ρL e′ ∘↪ ρL e) (ρR e′ ∘↪ ρR e) L
    g = f (⊒-trans e′ e) (NewR-∘ e′ e nb) bs {k} s′

------------------------------------------------------------------------
-- The hypotheses move to future worlds
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w w′ : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w} (e : w′ ⊒ w) where

  private
    ρl = toRenameᵗ (ρL e)
    ρs = toRenameᵗ (ρS e)

  SelfR-↑ : ∀ (m : RMode Φ X (storeR w)) → SelfR m σs
    → SelfR (RMode-↑ (ρS e) m) (σs ↑ˢ e)
  SelfR-↑ (r-pair x α′) a = cong (renameᵗ ρs) a
  SelfR-↑ (r-none α′ R′) a = tt

  module CompR (m : RMode Φ X (storeR w)) {w″} (e′ : w″ ⊒ w′) where

    α∘ : toRenameᵗ (ρS (⊒-trans e′ e)) (rα m)
      ≡ toRenameᵗ (ρS e′) (rα (RMode-↑ (ρS e) m))
    α∘ = trans (toRenameᵗ-∘ (ρS e′) (ρS e) (rα m))
      (cong (toRenameᵗ (ρS e′)) (sym (rα-↑ (ρS e) m)))

    R∘ : renameᵗ (toRenameᵗ (ρS (⊒-trans e′ e))) (rR m σt)
      ≡ renameᵗ (toRenameᵗ (ρS e′)) (rR (RMode-↑ (ρS e) m) (σt ↑ˢ e))
    R∘ = trans (sym (renameTy-∘ (ρS e′) (ρS e) (rR m σt)))
      (cong (renameᵗ (toRenameᵗ (ρS e′))) (sym (rR-↑ (ρS e) m σt)))

  ConvLeafR-↑ : ∀ (m : RMode Φ X (storeR w)) {Z Y′}
    → ConvLeafR d N w (rα m) (rR m σt) (leaf δs Z) (leaf δt Z) (σs Y′)
    → ConvLeafR d N w′ (rα (RMode-↑ (ρS e) m))
        (rR (RMode-↑ (ρS e) m) (σt ↑ˢ e))
        (leaf (δs ↑ᴵ e) Z) (leaf (δt ↑ᴵ e) Z) ((σs ↑ˢ e) Y′)
  ConvLeafR-↑ m {Z} {Y′} h {w″} e′ {k} k≤N s′ =
    (λ {Vl} {Vr} vl vr r →
      ℰL-resp d k w″ (≈ˡ-sym (leaf≈ (↑ᴵ-trans δt e′ e) Z))
        (ℰL-≡ d k w″ (leaf (δt ↑ᴵ ⊒-trans e′ e) Z) refl
          (⟨rev⟩-≡ (CompR.α∘ m e′) s′ (CompR.R∘ m e′)
            (sym (↑ˢ-trans σs e′ e Y′)))
          (proj₁ g vl vr
            (leafRel-resp d k w″ (leaf≈ (↑ᴵ-trans δs e′ e) Z) r)))) ,
    (λ {Vl} {Wr} vl wr r →
      ℰL-resp d k w″ (≈ˡ-sym (leaf≈ (↑ᴵ-trans δs e′ e) Z))
        (ℰL-≡ d k w″ (leaf (δs ↑ᴵ ⊒-trans e′ e) Z) refl
          (⟨con⟩-≡ (CompR.α∘ m e′) s′ (CompR.R∘ m e′)
            (sym (↑ˢ-trans σs e′ e Y′)))
          (proj₂ g vl wr
            (leafRel-resp d k w″ (leaf≈ (↑ᴵ-trans δt e′ e) Z) r))))
    where
    g = h (⊒-trans e′ e) k≤N (moveₛ (sym (CompR.α∘ m e′)) s′)

  SealR-↑ : ∀ (m : RMode Φ X (storeR w)) → SealR d N w m δs δt σt
    → SealR d N w′ (RMode-↑ (ρS e) m) (δs ↑ᴵ e) (δt ↑ᴵ e) (σt ↑ˢ e)
  SealR-↑ (r-pair {Y = Y} x α′) (hrev , hcon) = rev′ , con′
    where
    rev′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → k ≤ N → ∀ {Vl Vr}
      → leafRel d k w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl Vr
      → sealedR (toRenameᵗ (ρS e′) (ρs α′)) (((σt ↑ˢ e) ↑ˢ e′) Y)
          (leafRel d (rStage d k) w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X)) Vl Vr
    rev′ {w″} e′ {k} pos le r =
      sealedR-map (toRenameᵗ-∘ (ρS e′) (ρS e) α′)
        (sym (↑ˢ-trans σt e′ e Y))
        (leafRel-resp d (rStage d k) w″
          (≈ˡ-sym (leaf≈ (↑ᴵ-trans δt e′ e) X)))
        (hrev (⊒-trans e′ e) pos le
          (leafRel-resp d k w″ (leaf≈ (↑ᴵ-trans δs e′ e) X) r))
    con′ : ∀ {w″} (e′ : w″ ⊒ w′) {k} → 0 < k → k ≤ N
      → (s′ : Spot (toRenameᵗ (ρS e′) (ρs α′)))
      → ∀ {Vl Wr} → leafRel d k w″ (leaf ((δt ↑ᴵ e) ↑ᴵ e′) X) Vl Wr
      → leafRel d (rStage d k) w″ (leaf ((δs ↑ᴵ e) ↑ᴵ e′) X) Vl
          (Wr ⟨ sealᶜ s′ (((σt ↑ˢ e) ↑ˢ e′) Y) ⟩)
    con′ {w″} e′ {k} pos lt s′ {Vl} {Wr} r =
      leafRel-resp d (rStage d k) w″
        (≈ˡ-sym (leaf≈ (↑ᴵ-trans δs e′ e) X))
        (subst (leafRel d (rStage d k) w″
                  (leaf (δs ↑ᴵ ⊒-trans e′ e) X) Vl)
          (⟨seal⟩-≡ (toRenameᵗ-∘ (ρS e′) (ρS e) α′) s′
            (sym (↑ˢ-trans σt e′ e Y)))
          (hcon (⊒-trans e′ e) pos lt
            (moveₛ (sym (toRenameᵗ-∘ (ρS e′) (ρS e) α′)) s′)
            (leafRel-resp d k w″ (leaf≈ (↑ᴵ-trans δt e′ e) X) r)))
  SealR-↑ (r-none α′ R′) h = tt

  RConvI-↑ : ∀ {m : RMode Φ X (storeR w)}
    → RConvI d N w m δs δt σs σt
    → RConvI d N w′ (RMode-↑ (ρS e) m) (δs ↑ᴵ e) (δt ↑ᴵ e)
        (σs ↑ˢ e) (σt ↑ˢ e)
  goodS (RConvI-↑ h) = GoodI-↑ {δ = δs} (goodS h) e
  goodT (RConvI-↑ h) = GoodI-↑ {δ = δt} (goodT h) e
  selfR (RConvI-↑ {m = m} h) = SelfR-↑ m (selfR h)
  tyL (RConvI-↑ h) Z = cong (renameᵗ ρl) (tyL h Z)
  tyR (RConvI-↑ {m = m} h) Y′ =
    trans (cong₂ (λ a R → replaceTy a R (renameᵗ ρs (σs Y′)))
            (rα-↑ (ρS e) m) (rR-↑ (ρS e) m σt))
      (trans (sym (replaceTy-rename ρs (toRenameᵗ-injective (ρS e)) (rα m)
               (rR m σt) (σs Y′)))
        (cong (renameᵗ ρs) (tyR h Y′)))
  rcΣ (RConvI-↑ {m = m} h) =
    subst (RCΣ w′) (sym (rcR-↑ (ρS e) m σt))
      (RCΣ-ren e (rcR m σt) (rcΣ h))
  leafO (RConvI-↑ {m = m} h) Z o =
    transportLeaf-resp (ρL e) (ρR e) (leafO h Z (OtherR-↑ (ρS e) m Z o))
  convP (RConvI-↑ {m = m} h) {Z} z o =
    ConvLeafR-↑ m (convP h z (OtherR-↑ (ρS e) m Z o))
  genR (RConvI-↑ h) {Z} {Y′} z =
    FreshR-↑ {d = d} e {L = leaf δt Z} {σt Y′} (genR h z)
  genRS (RConvI-↑ h) {Z} {Y′} z =
    FreshR-↑ {d = d} e {L = leaf δs Z} {σs Y′} (genRS h z)
  sealR (RConvI-↑ {m = m} h) = SealR-↑ m (sealR h)
  oracleR (RConvI-↑ h) = oracleR h

------------------------------------------------------------------------
-- The hypotheses under binders
------------------------------------------------------------------------

SelfR-pair : ∀ {Φ : Corr Δ Δ′} {X} (m : RMode Φ X ΘR)
    {σs : Δ′ ⇒ˢ ΘR} {T′}
  → SelfR m σs → SelfR (RMode-pair m) (T′ •ˢ σs)
SelfR-pair (r-pair x α′) h = h
SelfR-pair (r-none α′ R′) h = h

SelfR-only : ∀ {Φ : Corr Δ Δ′} {X} (m : RMode Φ X ΘR)
    {σs : Δ′ ⇒ˢ ΘR}
  → SelfR m σs → SelfR (RMode-only m) σs
SelfR-only (r-pair x α′) h = h
SelfR-only (r-none α′ R′) h = h

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w}
    {T : Ty (ΔL w)} {l : Leaf (ΔL w) (ΔR w)} where

  SealR-pair : ∀ (m : RMode Φ X (storeR w)) {T′ T₀}
    → SealR d N w m δs δt σt
    → SealR d N w (RMode-pair m) (extPairI T T′ l δs) (extPairI T T′ l δt)
        (T₀ •ˢ σt)
  SealR-pair (r-pair x α′) h = h
  SealR-pair (r-none α′ R′) h = h

  SealR-only : ∀ (m : RMode Φ X (storeR w))
    → SealR d N w m δs δt σt
    → SealR d N w (RMode-only m) (extOnlyI T l δs) (extOnlyI T l δt) σt
  SealR-only (r-pair x α′) h = h
  SealR-only (r-none α′ R′) h = h

  -- a paired binder: the new variable is T on the left and the store
  -- variable β′ on the right, with the same leaf on both sides
  RConvI-extPair : ∀ {m : RMode Φ X (storeR w)} {β′ : TyVar (storeR w)}
    → GoodLeaf l → β′ ≢ rα m
    → ConvLeafR d N w (rα m) (rR m σt) l l (＇ β′)
    → FreshR d w l (＇ β′)
    → RConvI d N w m δs δt σs σt
    → RConvI d N w (RMode-pair m)
        (extPairI T (ιT w (＇ β′)) l δs) (extPairI T (ιT w (＇ β′)) l δt)
        (＇ β′ •ˢ σs) (＇ β′ •ˢ σt)
  goodS (RConvI-extPair {β′ = β′} gl ne cv fr h) =
    GoodI-extPairI {T = T} {T′ = ιT w (＇ β′)} {δ = δs} gl (goodS h)
  goodT (RConvI-extPair {β′ = β′} gl ne cv fr h) =
    GoodI-extPairI {T = T} {T′ = ιT w (＇ β′)} {δ = δt} gl (goodT h)
  selfR (RConvI-extPair {m = m} {β′} gl ne cv fr h) =
    SelfR-pair m {σs = σs} {T′ = ＇ β′} (selfR h)
  tyL (RConvI-extPair gl ne cv fr h) zero = refl
  tyL (RConvI-extPair gl ne cv fr h) (suc Z) = tyL h Z
  tyR (RConvI-extPair {m = m} {β′} gl ne cv fr h) zero =
    subst₂ (λ a R → replaceTy a R (＇ β′) ≡ ＇ β′)
      (sym (rα-pair m)) (sym (rR-pair m σt (＇ β′)))
      (replaceTy-other _ ne)
  tyR (RConvI-extPair {m = m} {β′} gl ne cv fr h) (suc Y′) =
    subst₂ (λ a R → replaceTy a R (σs Y′) ≡ σt Y′)
      (sym (rα-pair m)) (sym (rR-pair m σt (＇ β′))) (tyR h Y′)
  rcΣ (RConvI-extPair {m = m} {β′} gl ne cv fr h) =
    subst₂ (λ a R → RCΣ w (just (a , R)))
      (sym (rα-pair m)) (sym (rR-pair m σt (＇ β′))) (rcΣ h)
  leafO (RConvI-extPair gl ne cv fr h) zero o = ≈ˡ-refl
  leafO (RConvI-extPair {m = m} gl ne cv fr h) (suc Z) o =
    leafO h Z (OtherR-pair m Z o)
  convP (RConvI-extPair {m = m} {β′} gl ne cv fr h) ↔-here o =
    subst₂ (λ a R → ConvLeafR d N w a R l l (＇ β′))
      (sym (rα-pair m)) (sym (rR-pair m σt (＇ β′))) cv
  convP (RConvI-extPair {m = m} {β′} gl ne cv fr h)
      {suc Z} {suc Y′} (↔-pair z) o =
    subst₂ (λ a R → ConvLeafR d N w a R (leaf δs Z) (leaf δt Z) (σs Y′))
      (sym (rα-pair m)) (sym (rR-pair m σt (＇ β′)))
      (convP h z (OtherR-pair m Z o))
  genR (RConvI-extPair gl ne cv fr h) ↔-here = fr
  genR (RConvI-extPair gl ne cv fr h) (↔-pair z) = genR h z
  genRS (RConvI-extPair gl ne cv fr h) ↔-here = fr
  genRS (RConvI-extPair gl ne cv fr h) (↔-pair z) = genRS h z
  sealR (RConvI-extPair {m = m} gl ne cv fr h) = SealR-pair m (sealR h)
  oracleR (RConvI-extPair gl ne cv fr h) = oracleR h

  -- a left-only binder: the new variable is T, with the same leaf on
  -- both sides
  RConvI-extOnly : ∀ {m : RMode Φ X (storeR w)}
    → GoodLeaf l → RConvI d N w m δs δt σs σt
    → RConvI d N w (RMode-only m) (extOnlyI T l δs) (extOnlyI T l δt)
        σs σt
  goodS (RConvI-extOnly gl h) = GoodI-extOnlyI {T = T} {δ = δs} gl (goodS h)
  goodT (RConvI-extOnly gl h) = GoodI-extOnlyI {T = T} {δ = δt} gl (goodT h)
  selfR (RConvI-extOnly {m = m} gl h) = SelfR-only m {σs = σs} (selfR h)
  tyL (RConvI-extOnly gl h) zero = refl
  tyL (RConvI-extOnly gl h) (suc Z) = tyL h Z
  tyR (RConvI-extOnly {m = m} gl h) Y′ =
    subst₂ (λ a R → replaceTy a R (σs Y′) ≡ σt Y′)
      (sym (rα-only m)) (sym (rR-only m σt)) (tyR h Y′)
  rcΣ (RConvI-extOnly {m = m} gl h) =
    subst₂ (λ a R → RCΣ w (just (a , R)))
      (sym (rα-only m)) (sym (rR-only m σt)) (rcΣ h)
  leafO (RConvI-extOnly gl h) zero o = ≈ˡ-refl
  leafO (RConvI-extOnly {m = m} gl h) (suc Z) o =
    leafO h Z (OtherR-only′ m Z o)
  convP (RConvI-extOnly {m = m} gl h) {suc Z} {Y′} (↔-only z) o =
    subst₂ (λ a R → ConvLeafR d N w a R (leaf δs Z) (leaf δt Z) (σs Y′))
      (sym (rα-only m)) (sym (rR-only m σt))
      (convP h z (OtherR-only′ m Z o))
  genR (RConvI-extOnly gl h) (↔-only z) = genR h z
  genRS (RConvI-extOnly gl h) (↔-only z) = genRS h z
  sealR (RConvI-extOnly {m = m} gl h) = SealR-only m (sealR h)
  oracleR (RConvI-extOnly gl h) = oracleR h

------------------------------------------------------------------------
-- Leaves at right store variables: a conversion is an identity step
------------------------------------------------------------------------

module _ (d : Dir) (k : ℕ) (w : World) (L : Leaf (ΔL w) (ΔR w))
    (gl : GoodLeaf L) where

  -- the leaf is read as the only variable of an interpretation
  idRevR : ∀ {α′ γ′ : TyVar (storeR w)} {R′} → γ′ ≢ α′ → (s′ : Spot α′)
    → ∀ {Vl Vr} → Value Vl → Value Vr → leafRel d k w L Vl Vr
    → ℰL d k w L Vl (Vr ⟨ rev s′ R′ (＇ γ′) ⟩)
  idRevR {α′} {γ′} {R′} ne s′ {Vl} {Vr} vl vr r =
    XY→ℰL d k (↔-here {Φ = []}) w
      {δ = extPairI ★ (ιT w (＇ γ′)) L closedI}
      (ℰ-≡ d k (X⊑Y ↔-here) w (extPairI ★ (ιT w (＇ γ′)) L closedI)
        refl (sym (⟨⟩-pk (rev-other s′ R′ refl ne)))
        (ℰ-steps? d k (X⊑Y ↔-here) w
          (GoodI-extPairI {T = ★} {T′ = ιT w (＇ γ′)} {δ = closedI} gl
            good-closedI)
          stay (step (β-id vr)) vl vr (to (𝒱-XY d k ↔-here w) r)))

  idConR : ∀ {α′ γ′ : TyVar (storeR w)} {R′} → γ′ ≢ α′ → (s′ : Spot α′)
    → ∀ {Vl Wr} → Value Vl → Value Wr → leafRel d k w L Vl Wr
    → ℰL d k w L Vl (Wr ⟨ con s′ R′ (＇ γ′) ⟩)
  idConR {α′} {γ′} {R′} ne s′ {Vl} {Wr} vl wr r =
    XY→ℰL d k (↔-here {Φ = []}) w
      {δ = extPairI ★ (ιT w (＇ γ′)) L closedI}
      (ℰ-≡ d k (X⊑Y ↔-here) w (extPairI ★ (ιT w (＇ γ′)) L closedI)
        refl (sym (⟨⟩-pk (con-other s′ R′ refl ne)))
        (ℰ-steps? d k (X⊑Y ↔-here) w
          (GoodI-extPairI {T = ★} {T′ = ιT w (＇ γ′)} {δ = closedI} gl
            good-closedI)
          stay (step (β-id wr)) vl wr (to (𝒱-XY d k ↔-here w) r)))

module _ {d : Dir} {N : ℕ} {w : World} {L : Leaf (ΔL w) (ΔR w)}
    (gl : GoodLeaf L) {γ′ : TyVar (storeR w)} where

  -- under the conversion at hand, at another store variable
  storeConvR : ∀ R′ {α′} → γ′ ≢ α′ → ConvLeafR d N w α′ R′ L L (＇ γ′)
  storeConvR R′ ne {w′} e {k} k≤N s′ =
    (λ vl vr r →
      idRevR d k w′ (transportLeaf (ρL e) (ρR e) L)
        (GoodLeaf-transport (ρL e) (ρR e) gl)
        (λ eq → ne (toRenameᵗ-injective (ρS e) eq)) s′ vl vr r) ,
    (λ vl wr r →
      idConR d k w′ (transportLeaf (ρL e) (ρR e) L)
        (GoodLeaf-transport (ρL e) (ρR e) gl)
        (λ eq → ne (toRenameᵗ-injective (ρS e) eq)) s′ vl wr r)

  -- under later conversions
  storeFreshR : FreshR d w L (＇ γ′)
  storeFreshR {w′} e {β′} {R′} nb bs {k} s′ =
    (λ vl vr r →
      idRevR d k w′ (transportLeaf (ρL e) (ρR e) L)
        (GoodLeaf-transport (ρL e) (ρR e) gl) (nb γ′) s′ vl vr r) ,
    (λ vl wr r →
      idConR d k w′ (transportLeaf (ρL e) (ρR e) L)
        (GoodLeaf-transport (ρL e) (ρR e) gl) (nb γ′) s′ vl wr r)

------------------------------------------------------------------------
-- Closure under the conversion at a new right store variable
------------------------------------------------------------------------

module _ {d} {w w₁ : World} (e₁ : w₁ ⊒ w) {L : Leaf (ΔL w) (ΔR w)}
    {β′ : TyVar (storeR w₁)} (nb : ∀ Y → toRenameᵗ (ρS e₁) Y ≢ β′) where

  private
    L₁ = transportLeaf (ρL e₁) (ρR e₁) L

  fresh→convR : ∀ {T′ N} (R′ : Ty (storeR w₁)) → RCΣ w₁ (just (β′ , R′))
    → FreshR d w L T′
    → ConvLeafR d N w₁ β′ R′ L₁ L₁ (renameᵗ (toRenameᵗ (ρS e₁)) T′)
  fresh→convR {T′} R′ bs f {w′} e′ {k} k≤N s′ =
    (λ {Vl} {Vr} vl vr r →
      ℰL-resp d k w′ (≈ˡ-sym L∘)
        (ℰL-≡ d k w′ L₂ refl
          (cong (λ C → Vr ⟨ rev s′ (renameᵗ (toRenameᵗ (ρS e′)) R′) C ⟩)
            (sym (renameTy-∘ (ρS e′) (ρS e₁) T′)))
          (proj₁ g vl vr (leafRel-resp d k w′ L∘ r)))) ,
    (λ {Vl} {Wr} vl wr r →
      ℰL-resp d k w′ (≈ˡ-sym L∘)
        (ℰL-≡ d k w′ L₂ refl
          (cong (λ C → Wr ⟨ con s′ (renameᵗ (toRenameᵗ (ρS e′)) R′) C ⟩)
            (sym (renameTy-∘ (ρS e′) (ρS e₁) T′)))
          (proj₂ g vl wr (leafRel-resp d k w′ L∘ r))))
    where
    L∘ = transportLeaf-∘ (ρL e′) (ρL e₁) (ρR e′) (ρR e₁) L
    L₂ = transportLeaf (ρL e′ ∘↪ ρL e₁) (ρR e′ ∘↪ ρR e₁) L
    g = f (⊒-trans e′ e₁) (NewR-after e₁ e′ nb)
          (RCΣ-ren e′ (just (β′ , R′)) bs) {k} s′

------------------------------------------------------------------------
-- The hypotheses, in the current world
------------------------------------------------------------------------

module NowR {Δ Δ′} {Φ : Corr Δ Δ′} {X : TyVar Δ} {d : Dir} {N : ℕ}
    {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σs σt : Δ′ ⇒ˢ storeR w}
    {m : RMode Φ X (storeR w)} (h : RConvI d N w m δs δt σs σt) where

  private
    ≈s = ↑ᴵ-refl {w = w} δs
    ≈t = ↑ᴵ-refl {w = w} δt

    s₀ : Spot (rα m) → Spot (toRenameᵗ (ρS (⊒-refl w)) (rα m))
    s₀ s′ = moveₛ (sym (toRename-id-eq (rα m))) s′

  revP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → OtherR m Z → ∀ {k} → k ≤ N
    → (s′ : Spot (rα m))
    → ∀ {Vl Vr} → Value Vl → Value Vr → leafRel d k w (leaf δs Z) Vl Vr
    → ℰ d k (X⊑Y z) w δt Vl (Vr ⟨ rev s′ (rR m σt) (σs Y′) ⟩)
  revP {Z} {Y′} z o {k} le s′ {Vl} {Vr} vl vr r =
    ℰL→XY d k z w
      (ℰL-resp d k w (leaf≈ ≈t Z)
        (ℰL-≡ d k w (leaf (δt ↑ᴵ ⊒-refl w) Z) refl
          (⟨rev⟩-≡ (toRename-id-eq (rα m)) s′ (renameTy-id (rR m σt))
            (renameTy-id (σs Y′)))
          (proj₁ (convP h z o (⊒-refl w) le (s₀ s′)) vl vr
            (leafRel-resp d k w (≈ˡ-sym (leaf≈ ≈s Z)) r))))

  conP : ∀ {Z Y′} (z : Φ ∋ Z ↔ Y′) → OtherR m Z → ∀ {k} → k ≤ N
    → (s′ : Spot (rα m))
    → ∀ {Vl Wr} → Value Vl → Value Wr → leafRel d k w (leaf δt Z) Vl Wr
    → ℰ d k (X⊑Y z) w δs Vl (Wr ⟨ con s′ (rR m σt) (σs Y′) ⟩)
  conP {Z} {Y′} z o {k} le s′ {Vl} {Wr} vl wr r =
    ℰL→XY d k z w
      (ℰL-resp d k w (leaf≈ ≈s Z)
        (ℰL-≡ d k w (leaf (δs ↑ᴵ ⊒-refl w) Z) refl
          (⟨con⟩-≡ (toRename-id-eq (rα m)) s′ (renameTy-id (rR m σt))
            (renameTy-id (σs Y′)))
          (proj₂ (convP h z o (⊒-refl w) le (s₀ s′)) vl wr
            (leafRel-resp d k w (≈ˡ-sym (leaf≈ ≈t Z)) r))))

-- X's own leaves, now
module NowXR {Δ Δ′} {Φ : Corr Δ Δ′} {X Y} {x : Φ ∋ X ↔ Y} {d : Dir}
    {N : ℕ} {w : World} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {σt : Δ′ ⇒ˢ storeR w} {α′ : TyVar (storeR w)}
    (si : SealR d N w (r-pair x α′) δs δt σt) where

  private
    ≈s = ↑ᴵ-refl {w = w} δs
    ≈t = ↑ᴵ-refl {w = w} δt

  sealRev : ∀ {k} → 0 < k → k ≤ N
    → ∀ {Vl Vr} → leafRel d k w (leaf δs X) Vl Vr
    → sealedR α′ (σt Y) (leafRel d (rStage d k) w (leaf δt X)) Vl Vr
  sealRev {k} pos le r =
    sealedR-map (toRename-id-eq α′) (renameTy-id (σt Y))
      (leafRel-resp d (rStage d k) w (leaf≈ ≈t X))
      (proj₁ si (⊒-refl w) pos le
        (leafRel-resp d k w (≈ˡ-sym (leaf≈ ≈s X)) r))

  sealCon : ∀ {k} → 0 < k → k ≤ N → (s′ : Spot α′)
    → ∀ {Vl Wr} → leafRel d k w (leaf δt X) Vl Wr
    → leafRel d (rStage d k) w (leaf δs X) Vl (Wr ⟨ sealᶜ s′ (σt Y) ⟩)
  sealCon {k} pos lt s′ {Vl} {Wr} r =
    leafRel-resp d (rStage d k) w (leaf≈ ≈s X)
      (subst (leafRel d (rStage d k) w (leaf (δs ↑ᴵ ⊒-refl w) X) Vl)
        (⟨seal⟩-≡ (toRename-id-eq α′) s′ (renameTy-id (σt Y)))
        (proj₂ si (⊒-refl w) pos lt (moveₛ (sym (toRename-id-eq α′)) s′)
          (leafRel-resp d k w (≈ˡ-sym (leaf≈ ≈t X)) r)))

------------------------------------------------------------------------
-- The statements
------------------------------------------------------------------------

RevR : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → Set₁
RevR d {Φ = Φ} {A} {B} p =
  ∀ {N w X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
  → RConvI d N w m δs δt σs σt → (s′ : Spot (rα m))
  → PreS w δs δt σs σt B → ∀ {k} → k ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d k p w δs Vl Vr
  → ℰ d k p w δt Vl (revM (rcR m σt) s′ (substᵗ σs B) Vr)

-- The stage at which a conceal reads its target: one up in `≻` at the
-- converted variable itself (`slackOf`), whose right seal is a right
-- wrapper (notes/logrel-dgg.md, Section 7, "The wrapper rule").  Every
-- caller pays it with a counted right step taken before the concealed
-- value is used: the β step of a function proxy, the instantiation of a
-- `∀` proxy (`conBind`).
upS : Bool → Dir → ℕ → ℕ
upS false d k = k
upS true ≺ k = k
upS true ≻ k = suc k

isVarP : ∀ {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → Bool
isVarP ★⊑★ = false
isVarP ι⊑ι = false
isVarP (X⊑Y x) = true
isVarP (⇒⊑⇒ p q) = false
isVarP (∀⊑∀ p) = false
isVarP (⇒⊑★ p q) = false
isVarP ι⊑★ = false
isVarP (X⊑★ x) = false
isVarP (∀⊑ a z p) = false
isVarP (∀⊑★ p) = false
isVarP bot-elim = false
isVarP bot⊑★ = false

-- the slack of a conceal at p, given whether the mode is none
slackOf : ∀ {Φ : Corr Δ Δ′} {A B} → Bool → Φ ⊢ A ⊑ B → Bool
slackOf b p = isVarP p ∧ not b

ConR : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → Set₁
ConR d {Φ = Φ} {A} {B} p =
  ∀ {N w X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
  → RConvI d N w m δs δt σs σt → (s′ : Spot (rα m))
  → PreS w δs δt σs σt B
  → ∀ {k} → ConRm d m k N
  → ∀ {Wl Wr} → Value Wl → Value Wr
  → 𝒱 d (upS (slackOf (isNoneR m) p) d k) p w δt Wl Wr
  → ℰ d k p w δs Wl (conM (rcR m σt) s′ (substᵗ σs B) Wr)

-- the statement without slack, the same away from variables
ConR₀ : Dir → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → Set₁
ConR₀ d {Φ = Φ} {A} {B} p =
  ∀ {N w X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
  → RConvI d N w m δs δt σs σt → (s′ : Spot (rα m))
  → PreS w δs δt σs σt B
  → ∀ {k} → ConRm d m k N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
  → ℰ d k p w δs Wl (conM (rcR m σt) s′ (substᵗ σs B) Wr)

slack0 : ∀ b {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → isVarP p ≡ false
  → slackOf b p ≡ false
slack0 b p eq = cong (λ x → x ∧ not b) eq

toConR₀ : ∀ d {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → isVarP p ≡ false
  → ConR d p → ConR₀ d p
toConR₀ d p eq c {m = m} h s′ ps {k} cb {Wl} {Wr} wl wr r =
  c h s′ ps cb wl wr
    (subst (λ sl → 𝒱 d (upS sl d k) p _ _ Wl Wr)
      (sym (slack0 (isNoneR m) p eq)) r)

fromConR₀ : ∀ d {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → isVarP p ≡ false
  → ConR₀ d p → ConR d p
fromConR₀ d p eq c {m = m} h s′ ps {k} cb {Wl} {Wr} wl wr r =
  c h s′ ps cb wl wr
    (subst (λ sl → 𝒱 d (upS sl d k) p _ _ Wl Wr) (slack0 (isNoneR m) p eq)
      r)

-- no slack away from variables
noVar★ : ∀ {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → isVarP p ≡ false
noVar★ ★⊑★ = refl
noVar★ (⇒⊑★ p q) = refl
noVar★ ι⊑★ = refl
noVar★ (X⊑★ x) = refl
noVar★ (∀⊑ a z p) = refl
noVar★ (∀⊑★ p) = refl
noVar★ bot⊑★ = refl

noVar⇒ : ∀ {Φ : Corr Δ Δ′} {A B₁ B₂} (p : Φ ⊢ A ⊑ B₁ ⇒ B₂)
  → isVarP p ≡ false
noVar⇒ (⇒⊑⇒ p q) = refl
noVar⇒ (∀⊑ a z p) = refl

noVar∀ : ∀ {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ `∀ B) → isVarP p ≡ false
noVar∀ (∀⊑∀ p) = refl
noVar∀ (∀⊑ a z p) = refl
noVar∀ bot-elim = refl

upS≤tick : ∀ sl d k → upS sl d k ≤ tickR d k
upS≤tick false ≺ k = ≤-refl
upS≤tick false ≻ k = n≤1+n k
upS≤tick true ≺ k = ≤-refl
upS≤tick true ≻ k = ≤-refl

≤tickR : ∀ d k → k ≤ tickR d k
≤tickR ≺ k = ≤-refl
≤tickR ≻ k = n≤1+n k

≤upS : ∀ sl d k → k ≤ upS sl d k
≤upS false d k = ≤-refl
≤upS true ≺ k = ≤-refl
≤upS true ≻ k = n≤1+n k

-- the target, read at the stage itself
downS : ∀ sl d {k} {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → GoodI δ → 𝒱 d (upS sl d k) p w δ V V′ → 𝒱 d k p w δ V V′
downS false d p w g r = r
downS true ≺ p w g r = r
downS true ≻ {k} p w g r = 𝒱-down ≻ (n≤1+n k) p w g r

------------------------------------------------------------------------
-- Variables
------------------------------------------------------------------------

-- X itself
rev-pairXR : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w {N α′ δs δt σs σt}
  → RConvI d N w (r-pair x α′) δs δt σs σt → (s′ : Spot α′) → n ≤ N
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (X⊑Y x) w δs Vl Vr
  → ℰ d n (X⊑Y x) w δt Vl (Vr ⟨ rev s′ (σt Y) (σs Y) ⟩)
rev-pairXR d zero x w h s′ le vl vr r = ℰ-zero d (X⊑Y x) w
rev-pairXR d (suc k) {Φ} {X} {Y} x w {N} {α′} {δs} {δt} {σt = σt} h s′ le
    vl vr r
    with sealedR-inv
      (NowXR.sealRev {x = x} {d = d} {N = N} {w = w} {δs = δs} {δt = δt}
        {σt = σt} {α′ = α′} (sealR h) (s≤s z≤n) le
        (from (𝒱-XY d (suc k) x w {δ = δs}) r))
rev-pairXR ≺ (suc k) {Φ} {X} {Y} x w {N} {α′} {δs} {δt} {σt = σt} h s′ le
    vl vr r | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≺ (suc k) (X⊑Y x) w δt refl
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (selfR h))))
    (ℰ-stepR ≺ (suc k) (X⊑Y x) w
      (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
      (ℰ-value ≺ (suc k) (X⊑Y x) w vl (value-sealed vr)
        (to (𝒱-XY ≺ (suc k) x w {δ = δt}) r′)))
rev-pairXR ≻ (suc k) {Φ} {X} {Y} x w {N} {α′} {δs} {δt} {σt = σt} h s′ le
    vl vr r | W′ , (μ′ , m♯′ , refl) , r′ =
  ℰ-≡ ≻ (suc k) (X⊑Y x) w δt refl
    (sym (⟨⟩-pk (rev-self s′ (σt Y) (selfR h))))
    (ℰ-stepR ≻ k (X⊑Y x) w
      (seal-unseal ⦃ m♯′ ⦄ ⦃ spot‼ s′ ⦄ (value-sealed vr))
      (ℰ-value ≻ k (X⊑Y x) w vl (value-sealed vr)
        (to (𝒱-XY ≻ k x w {δ = δt}) r′)))

con-pairXR : ∀ d n {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w {N α′ δs δt σs σt}
  → RConvI d N w (r-pair x α′) δs δt σs σt → (s′ : Spot α′) → ConBR d n N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d (upS true d n) (X⊑Y x) w δt Wl Wr
  → ℰ d n (X⊑Y x) w δs Wl (Wr ⟨ con s′ (σt Y) (σs Y) ⟩)
con-pairXR d zero x w h s′ cb wl wr r = ℰ-zero d (X⊑Y x) w
con-pairXR ≺ (suc k) {Φ} {X} {Y} x w {N} {α′} {δs} {δt} {σt = σt}
    h s′ cb wl wr r =
  ℰ-≡ ≺ (suc k) (X⊑Y x) w δs refl
    (sym (⟨⟩-pk (con-self s′ (σt Y) (selfR h))))
    (ℰ-value ≺ (suc k) (X⊑Y x) w wl (wr CT.《 CT.seal ⦃ spot‼ s′ ⦄ 》)
      (to (𝒱-XY ≺ (suc k) x w {δ = δs})
        (NowXR.sealCon {x = x} {d = ≺} {N = N} {w = w} {δs = δs} {δt = δt}
          {σt = σt} {α′ = α′} (sealR h) (s≤s z≤n) cb s′
          (from (𝒱-XY ≺ (suc k) x w {δ = δt}) r))))
con-pairXR ≻ (suc k) {Φ} {X} {Y} x w {N} {α′} {δs} {δt} {σt = σt}
    h s′ cb wl wr r =
  ℰ-≡ ≻ (suc k) (X⊑Y x) w δs refl
    (sym (⟨⟩-pk (con-self s′ (σt Y) (selfR h))))
    (ℰ-value ≻ (suc k) (X⊑Y x) w wl (wr CT.《 CT.seal ⦃ spot‼ s′ ⦄ 》)
      (to (𝒱-XY ≻ (suc k) x w {δ = δs})
        (NowXR.sealCon {x = x} {d = ≻} {N = N} {w = w} {δs = δs} {δt = δt}
          {σt = σt} {α′ = α′} (sealR h) (s≤s z≤n) cb s′
          (from (𝒱-XY ≻ (suc (suc k)) x w {δ = δt}) r))))

-- a paired variable
rev-varR : ∀ d {Φ : Corr Δ Δ′} {Z Y′} (z : Φ ∋ Z ↔ Y′) → RevR d (X⊑Y z)
rev-varR d z {m = r-none α′ R′} h s′ ps {k} le vl vr r =
  NowR.revP h z tt le s′ vl vr (from (𝒱-XY d k z _) r)
rev-varR d {Z = Z} z {X = X} {m = r-pair x α′} h s′ ps le vl vr r
    with Z ≟ X
rev-varR d {Z = Z} z {X = X} {m = r-pair x α′} h s′ ps {k} le vl vr r
    | no ne =
  NowR.revP h z ne le s′ vl vr (from (𝒱-XY d k z _) r)
rev-varR d {Z = .X} z {X = X} {m = r-pair x α′} h s′ ps le vl vr r
    | yes refl with ↔-functional x z
rev-varR d {Z = .X} z {X = X} {m = r-pair x α′} h s′ ps le vl vr r
    | yes refl | refl with ↔-unique x z
rev-varR d {Z = .X} .x {X = X} {m = r-pair x α′} h s′ ps {k} le vl vr r
    | yes refl | refl | refl =
  rev-pairXR d k x _ h s′ le vl vr r

con-varR : ∀ d {Φ : Corr Δ Δ′} {Z Y′} (z : Φ ∋ Z ↔ Y′) → ConR d (X⊑Y z)
con-varR d z {m = r-none α′ R′} h s′ ps {k} cb wl wr r =
  NowR.conP h z tt cb s′ wl wr (from (𝒱-XY d k z _) r)
con-varR d {Z = Z} z {X = X} {m = r-pair x α′} h s′ ps cb wl wr r
    with Z ≟ X
con-varR d {Z = Z} z {X = X} {m = r-pair x α′} h s′ ps {k} cb wl wr r
    | no ne =
  NowR.conP h z ne (ConBR-≤ d cb) s′ wl wr
    (from (𝒱-XY d k z _) (downS true d (X⊑Y z) _ (goodT h) r))
con-varR d {Z = .X} z {X = X} {m = r-pair x α′} h s′ ps cb wl wr r
    | yes refl with ↔-functional x z
con-varR d {Z = .X} z {X = X} {m = r-pair x α′} h s′ ps cb wl wr r
    | yes refl | refl with ↔-unique x z
con-varR d {Z = .X} .x {X = X} {m = r-pair x α′} h s′ ps {k} cb wl wr r
    | yes refl | refl | refl =
  con-pairXR d k x _ h s′ cb wl wr r

------------------------------------------------------------------------
-- Into `★` and at base types: the right's identity step
------------------------------------------------------------------------

revR★ : ∀ d {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → RevR d p
revR★ ≺ p h s′ ps {k} le vl vr r =
  ℰ-stepR ≺ k p _ (β-id vr)
    (ℰ-value ≺ k p _ vl vr (𝒱★-agree ≺ k p _ (agreeR h) r))
revR★ ≻ p h s′ ps {zero} le vl vr r = ℰ-zero ≻ p _
revR★ ≻ p h s′ ps {suc k} le vl vr r =
  ℰ-stepR ≻ k p _ (β-id vr)
    (ℰ-value ≻ k p _ vl vr
      (𝒱★-agree ≻ k p _ (agreeR h) (𝒱-down ≻ (n≤1+n k) p _ (goodS h) r)))

conR★₀ : ∀ d {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → ConR₀ d p
conR★₀ ≺ p h s′ ps {k} cb wl wr r =
  ℰ-stepR ≺ k p _ (β-id wr)
    (ℰ-value ≺ k p _ wl wr (𝒱★-agree ≺ k p _ (≈ᴸ-sym (agreeR h)) r))
conR★₀ ≻ p h s′ ps {zero} cb wl wr r = ℰ-zero ≻ p _
conR★₀ ≻ p h s′ ps {suc k} cb wl wr r =
  ℰ-stepR ≻ k p _ (β-id wr)
    (ℰ-value ≻ k p _ wl wr
      (𝒱★-agree ≻ k p _ (≈ᴸ-sym (agreeR h))
        (𝒱-down ≻ (n≤1+n k) p _ (goodT h) r)))

conR★ : ∀ d {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → ConR d p
conR★ d p = fromConR₀ d p (noVar★ p) (conR★₀ d p)

revRι : ∀ d {Φ : Corr Δ Δ′} {ι} → RevR d (ι⊑ι {Φ = Φ} {ι = ι})
revRι d h s′ ps {k} le vl vr r =
  ℰ-steps? d k ι⊑ι _ (goodT h) stay (step (β-id vr)) vl vr (ιι-δ d k r)

conRι : ∀ d {Φ : Corr Δ Δ′} {ι} → ConR d (ι⊑ι {Φ = Φ} {ι = ι})
conRι d h s′ ps {k} cb wl wr r =
  ℰ-steps? d k ι⊑ι _ (goodS h) stay (step (β-id wr)) wl wr (ιι-δ d k r)

------------------------------------------------------------------------
-- Functions
------------------------------------------------------------------------

-- the right's step of an application: counted in `≻` only
ℰ-app-stepsR : ∀ d {n N} {Φ : Corr Δ Δ′} {B B′} (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr Mr′}
  → n ≤ N → Mr —→ Mr′
  → (∀ {s} → tickR d s ≤ n → ConBR d s N → ℰ d s q w δ Ml Mr′)
  → ℰ d n q w δ Ml Mr
ℰ-app-stepsR ≺ {n} q w le sr k = ℰ-stepR ≺ n q w sr (k ≤-refl le)
ℰ-app-stepsR ≻ {zero} q w le sr k = ℰ-zero ≻ q w
ℰ-app-stepsR ≻ {suc n} q w le sr k = ℰ-stepR ≻ n q w sr (k ≤-refl le)

-- a conceal bound around a related pair: the pair is related at the
-- conceal's stage one up when it has slack (`upS`), and its values are
-- read one stage up too (`ℰ-shift≻`)
conBind : ∀ d sl {s} {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {A A′ B B′} (p : Φ₁ ⊢ A ⊑ A′) (q : Φ₂ ⊢ B ⊑ B′) w
    {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    (Fl : MFrame (ΔL w)) (Fr : MFrame (storeR w)) {Ml Mr}
  → ℰ d (upS sl d s) p w δ₁ Ml Mr
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Vl Vr} → Value Vl → Value Vr
       → 𝒱 d (upS sl d k) p w′ (δ₁ ↑ᴵ e) Vl Vr
       → ℰ d k q w′ (δ₂ ↑ᴵ e) (mplug (renameMFrame (ρL e) Fl) Vl)
           (mplug (renameMFrame (ρS e) Fr) Vr))
  → ℰ d s q w δ₂ (mplug Fl Ml) (mplug Fr Mr)
conBind d false p q w Fl Fr r K = ℰ-bind₂ d _ p q w Fl Fr r K
conBind ≺ true p q w Fl Fr r K = ℰ-bind₂ ≺ _ p q w Fl Fr r K
conBind ≻ true {s} p q w Fl Fr r K =
  ℰᵍ-bind₂ ≻ s w q Fl Fr (ℰ-shift≻ s p w r)
    (λ e {n′} le vl vr a → K e (≤′⇒≤ le) vl vr a)

-- the right side's spot and conversion, renamed into a future
module _ {Φ : Corr Δ Δ′} {X : TyVar Δ} {w w′ : World} (e : w′ ⊒ w)
    (m : RMode Φ X (storeR w)) (σs σt : Δ′ ⇒ˢ storeR w) where

  sR : Spot (rα m) → Spot (rα (RMode-↑ (ρS e) m))
  sR s′ = RS-↑ (ρS e) (rcR-↑ (ρS e) m σt) s′

  revVR : ∀ (s′ : Spot (rα m)) (V : Term (storeR w)) C
    → renameᵗᵐ (ρS e) (revM (rcR m σt) s′ (substᵗ σs C) V)
      ≡ revM (rcR (RMode-↑ (ρS e) m) (σt ↑ˢ e)) (sR s′)
          (substᵗ (σs ↑ˢ e) C) (renameᵗᵐ (ρS e) V)
  revVR s′ V C =
    trans (revM-ren (ρS e) (rcR m σt) s′ σs C V)
      (sym (revM-≡ (rcR-↑ (ρS e) m σt) (renRS (ρS e) (rcR m σt) s′) refl))

  conVR : ∀ (s′ : Spot (rα m)) (V : Term (storeR w)) C
    → renameᵗᵐ (ρS e) (conM (rcR m σt) s′ (substᵗ σs C) V)
      ≡ conM (rcR (RMode-↑ (ρS e) m) (σt ↑ˢ e)) (sR s′)
          (substᵗ (σs ↑ˢ e) C) (renameᵗᵐ (ρS e) V)
  conVR s′ V C =
    trans (conM-ren (ρS e) (rcR m σt) s′ σs C V)
      (sym (conM-≡ (rcR-↑ (ρS e) m σt) (renRS (ρS e) (rcR m σt) s′) refl))

module FunConvR {Δ Δ′} {Φ : Corr Δ Δ′} (d : Dir) (N : ℕ)
    {A A′ B B′} (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
    (revp : RevR d p) (conp : ConR d p) (revq : RevR d q) (conq : ConR d q)
    where

  -- a converted function applied, in the world of the function
  rev-at : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (A′ ⇒ B′) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n p w δt Ul Ur
    → Typedᴿ w (substᵗ (δr δt) A′) Ur
    → ℰ d n q w δt (Vl · Ul)
        (revM (rcR m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr · Ur)
  rev-at w {m = m} {δs} {δt} {σs} {σt} h s′ ps le {Vl} {Vr} vl vr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-stepsR d q w le (rightApp (rcR m σt) s′ vr ur)
      (λ {s} t≤n cb →
        let s≤n = ≤-trans (≤tickR d s) t≤n in
        app-core d s p q w vl vr nothing
          (revFrame (rcR m σt) s′ (substᵗ σs B′))
          (conTyped (rcR m σt) (flipₛ s′) A′ (rcΣ h) (tyR h)
            (PreM-just refl (PreS-⇒₁ ps)) tU)
          (conp h (flipₛ s′) (PreS-⇒₁ ps) (ConBR→ConRb d (isNoneR m) cb)
            ul ur
            (𝒱-down d
              (≤-trans (upS≤tick (slackOf (isNoneR m) p) d s) t≤n)
              p w (goodT h) a))
          (funRel-down d s≤n p q w f)
          (λ e₂ {k} k≤s {Ql} {Qr} ql qr r →
            ℰᵍ-≡ refl (revM-↑ e₂ (rcR-↑ (ρS e₂) m σt) s′ σs Qr B′)
              (revq (RConvI-↑ e₂ h) (sR e₂ m σs σt s′)
                (PreS-↑ (PreS-⇒₂ ps) e₂)
                (≤-trans k≤s (≤-trans s≤n le))
                ql qr r)))

  con-at : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (A′ ⇒ B′) → ConRm d m n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → funRel d n p q w δt Wl Wr
    → ∀ {Ul Ur} → Value Ul → Value Ur → 𝒱 d n p w δs Ul Ur
    → Typedᴿ w (substᵗ (δr δs) A′) Ur
    → ℰ d n q w δs (Wl · Ul)
        (conM (rcR m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr · Ur)
  con-at w {m = m} {δs} {δt} {σs} {σt} h s′ ps cb {Wl} {Wr} wl wr f
      {Ul} {Ur} ul ur a tU =
    ℰ-app-stepsR d q w (ConRb-≤ d (isNoneR m) cb)
      (rightAppC (rcR m σt) s′ wr ur)
      (λ {s} t≤n cb′ →
        let sl = slackOf (isNoneR m) q
            u≤n = ≤-trans (upS≤tick sl d s) t≤n in
        conBind d sl q q w {δ₁ = δt} {δ₂ = δs} nothing
          (conFrame (rcR m σt) s′ (substᵗ σs B′))
          (app-core d (upS sl d s) p q w wl wr nothing nothing
            (revTyped (rcR m σt) (flipₛ s′) A′ (rcΣ h) (tyR h)
              (PreM-just refl (PreS-⇒₁ ps)) tU)
            (revp h (flipₛ s′) (PreS-⇒₁ ps)
              (≤-trans u≤n (ConRb-≤ d (isNoneR m) cb))
              ul ur
              (𝒱-down d u≤n p w (goodS h) a))
            (funRel-down d u≤n p q w f)
            (λ e₂ k≤ ql qr r → ℰ-value d _ q _ ql qr r))
          (λ {w₂} e₂ {k} k≤s {Ql} {Qr} ql qr r →
            ℰᵍ-≡ refl (conM-↑ e₂ (rcR-↑ (ρS e₂) m σt) s′ σs Qr B′)
              (conq (RConvI-↑ e₂ h) (sR e₂ m σs σt s′)
                (PreS-↑ (PreS-⇒₂ ps) e₂)
                (subst (λ b → ConRb d b k N) (sym (isNoneR-↑ (ρS e₂) m))
                  (ConBR→ConRb d (isNoneR m) (ConBR-down d k≤s cb′)))
                ql qr
                (subst (λ b → 𝒱 d (upS (slackOf b q) d k) q w₂
                                (δt ↑ᴵ e₂) Ql Qr)
                  (sym (isNoneR-↑ (ρS e₂) m)) r))))

  fun-rev : ∀ {n w X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (A′ ⇒ B′) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → funRel d n p q w δs Vl Vr
    → funRel d n p q w δt Vl
        (revM (rcR m σt) s′ (substᵗ σs (A′ ⇒ B′)) Vr)
  fun-rev {n} {w} {m = m} {δs} {δt} {σs} {σt} h s′ ps le {Vl} {Vr} vl vr f
      {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′ (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) q w″)
      (ℰᵍ-≡ refl (cong (_· Ur) (sym (revVR e m σs σt s′ Vr (A′ ⇒ B′))))
        (rev-at w′ (RConvI-↑ e h) (sR e m σs σt s′) (PreS-↑ ps e)
          (≤-trans (≤′⇒≤ le′) le)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (funRel-down d (≤′⇒≤ le′) p q w′ (funRel-mono d n p q e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl p w′ a) tU))

  fun-con : ∀ {n w X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (A′ ⇒ B′) → ConRm d m n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → funRel d n p q w δt Wl Wr
    → funRel d n p q w δs Wl
        (conM (rcR m σt) s′ (substᵗ σs (A′ ⇒ B′)) Wr)
  fun-con {n} {w} {m = m} {δs} {δt} {σs} {σt} h s′ ps cb {Wl} {Wr} wl wr f
      {w′} e {n′} le′ Ul Ur ul ur a tU =
    ℰᵍ-map d n′ w′ (λ le″ w″ e″ V V′ → 𝒱≤-cast d le″ (≤′-trans le″ le′) q w″)
      (ℰᵍ-≡ refl (cong (_· Ur) (sym (conVR e m σs σt s′ Wr (A′ ⇒ B′))))
        (con-at w′ (RConvI-↑ e h) (sR e m σs σt s′) (PreS-↑ ps e)
          (ConRm-↑ d (ρS e) m (≤′⇒≤ le′) cb)
          (renameᵗᵐ-preserves-Value (ρL e) wl)
          (renameᵗᵐ-preserves-Value (ρS e) wr)
          (funRel-down d (≤′⇒≤ le′) p q w′ (funRel-mono d n p q e f))
          ul ur (𝒱≤-cast d le′ ≤′-refl p w′ a) tU))

------------------------------------------------------------------------
-- `∀⊑`: only the left instantiates, and its instantiation is read
-- from the clause
------------------------------------------------------------------------

module OnlyVR (d : Dir) (N : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    (p : only Φ ⊢ A ⊑ B) (revIH : RevR d p) (conIH : ConR₀ d p) where

  private
    -- the clause at the descriptor's own bound, with the left types of
    -- another interpretation that agrees with it on the left
    clauseAt : ∀ {n} w {δ δ′ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      → (∀ Z → δl δ Z ≡ δl δ′ Z)
      → ∀ {Vl Vr} → allOnly d n p w δ Vl Vr
      → ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → (c : SDesc (ΔL w′) (ΔR w′))
      → OnlyS c
      → ℰ d n′ p w′ (extOnlyI (leftTyS c)
            (sem (onlyLeafS d (≤′-refl {n′}) c)) (δ ↑ᴵ e))
          (renameᵗᵐ (ρL e) Vl ⦂∀ substᵗ (extsᵗ (δl (δ′ ↑ᴵ e))) A
            [ leftTyS c ])
          (renameᵗᵐ (ρS e) Vr)
    clauseAt w {δ} {δ′} eqL {Vl} {Vr} r e {n′} le c oc =
      ℰᵍ-≡
        (cong (λ C → renameᵗᵐ (ρL e) Vl ⦂∀ C [ leftTyS c ])
          (substᵗ-cong A (exts-cong (λ Z →
            cong (renameᵗ (toRenameᵗ (ρL e))) (eqL Z)))))
        refl
        (ℰᵍ-map d _ _
          (λ le′ w″ e′ V V′ r′ →
            𝒱≤-resp d le′ p w″
              (↑ᴵ-resp
                (extOnlyI-resp (onlyLeafS-≈ d (≤⇒≤′ le) ≤′-refl c) ≈ᴵ-refl)
                e′)
              (𝒱≤-cast d (≤′-trans le′ (≤⇒≤′ le)) le′ p w″ r′))
          (r e (≤⇒≤′ le) c oc))

    -- the mode of the body, and the right side's spot there
    eqO : ∀ {Θ X} (m : RMode Φ X Θ) σ → rcR (RMode-only m) σ ≡ rcR m σ
    eqO m σ = cong₂ (λ a b → just (a , b)) (rα-only m) (rR-only m σ)

    sO : ∀ {Θ X} (m : RMode Φ X Θ) σ → Spot (rα m)
      → Spot (rα (RMode-only m))
    sO m σ s′ = subst RSpot (sym (eqO m σ)) s′

  revV : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt B → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → allOnly d n p w δs Vl Vr
    → allOnly d n p w δt Vl (revM (rcR m σt) s′ (substᵗ σs B) Vr)
  revV {n} w {m = m} {δs} {δt} {σs} {σt} h s′ ps le {Vl} {Vr} vl vr r =
    allOnly-from d n p w {δ = δt} λ {w′} e {n′} le′ c oc →
      ℰᵍ-≡ refl (sym (revVR e m σs σt s′ Vr B))
        (ℰ-bind₂ d n′ p p _
          {δ₁ = extOnlyI (leftTyS c) (L w′ n′ c) (δs ↑ᴵ e)}
          {δ₂ = extOnlyI (leftTyS c) (L w′ n′ c) (δt ↑ᴵ e)}
          nothing
          (revFrame (rcR (RMode-↑ (ρS e) m) (σt ↑ˢ e)) (sR e m σs σt s′)
            (substᵗ (σs ↑ˢ e) B))
          (clauseAt w {δ = δs} {δ′ = δt} (tyL h) r e le′ c oc)
          (λ e₂ {k} k≤ {Ql} {Qr} ql qr q →
            ℰᵍ-≡ refl
              (trans (revM-↑ e₂ (rcR-↑ (ρS e₂) (mO e) (σt ↑ˢ e)) (s₁ e)
                       (σs ↑ˢ e) Qr B)
                (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                  (revF-≡ (eqO (RMode-↑ (ρS e) m) (σt ↑ˢ e))
                    (sR e m σs σt s′))))
              (revIH (RConvI-↑ e₂
                       (RConvI-extOnly {T = leftTyS c} {l = L w′ n′ c}
                         (onlyLeafS-good d (≤′-refl {n′}) c) (RConvI-↑ e h)))
                (sR e₂ (mO e) (σs ↑ˢ e) (σt ↑ˢ e) (s₁ e))
                (pS (PreS-↑ (PreS-↑ ps e) e₂) ,ᵖ pT (PreS-↑ (PreS-↑ ps e) e₂))
                (≤-trans k≤ (≤-trans le′ le)) ql qr q)))
    where
    L : ∀ w′ n′ (c : SDesc (ΔL w′) (ΔR w′)) → Leaf (ΔL w′) (ΔR w′)
    L w′ n′ c = sem (onlyLeafS d (≤′-refl {n′}) c)
    mO : ∀ {w′} (e : w′ ⊒ w) → RMode (only Φ) (suc _) (storeR w′)
    mO e = RMode-only (RMode-↑ (ρS e) m)
    s₁ : ∀ {w′} (e : w′ ⊒ w) → Spot (rα (mO e))
    s₁ e = sO (RMode-↑ (ρS e) m) (σt ↑ˢ e) (sR e m σs σt s′)

  conV : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt B → ConRm d m n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → allOnly d n p w δt Wl Wr
    → allOnly d n p w δs Wl (conM (rcR m σt) s′ (substᵗ σs B) Wr)
  conV {n} w {m = m} {δs} {δt} {σs} {σt} h s′ ps cb {Wl} {Wr} wl wr r =
    allOnly-from d n p w {δ = δs} λ {w′} e {n′} le′ c oc →
      ℰᵍ-≡ refl (sym (conVR e m σs σt s′ Wr B))
        (ℰ-bind₂ d n′ p p _
          {δ₁ = extOnlyI (leftTyS c) (L w′ n′ c) (δt ↑ᴵ e)}
          {δ₂ = extOnlyI (leftTyS c) (L w′ n′ c) (δs ↑ᴵ e)}
          nothing
          (conFrame (rcR (RMode-↑ (ρS e) m) (σt ↑ˢ e)) (sR e m σs σt s′)
            (substᵗ (σs ↑ˢ e) B))
          (clauseAt w {δ = δt} {δ′ = δs} (λ Z → sym (tyL h Z)) r e le′ c oc)
          (λ e₂ {k} k≤ {Ql} {Qr} ql qr q →
            ℰᵍ-≡ refl
              (trans (conM-↑ e₂ (rcR-↑ (ρS e₂) (mO e) (σt ↑ˢ e)) (s₁ e)
                       (σs ↑ˢ e) Qr B)
                (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                  (conF-≡ (eqO (RMode-↑ (ρS e) m) (σt ↑ˢ e))
                    (sR e m σs σt s′))))
              (conIH (RConvI-↑ e₂
                       (RConvI-extOnly {T = leftTyS c} {l = L w′ n′ c}
                         (onlyLeafS-good d (≤′-refl {n′}) c) (RConvI-↑ e h)))
                (sR e₂ (mO e) (σs ↑ˢ e) (σt ↑ˢ e) (s₁ e))
                (pS (PreS-↑ (PreS-↑ ps e) e₂) ,ᵖ pT (PreS-↑ (PreS-↑ ps e) e₂))
                (subst (λ b → ConRb d b k _)
                  (sym (trans
                    (isNoneR-↑ (ρS e₂) (RMode-only (RMode-↑ (ρS e) m)))
                    (trans (isNoneR-only (RMode-↑ (ρS e) m))
                      (isNoneR-↑ (ρS e) m))))
                  (ConRb-down d (isNoneR m) (≤-trans k≤ le′) cb))
                ql qr q)))
    where
    L : ∀ w′ n′ (c : SDesc (ΔL w′) (ΔR w′)) → Leaf (ΔL w′) (ΔR w′)
    L w′ n′ c = sem (onlyLeafS d (≤′-refl {n′}) c)
    mO : ∀ {w′} (e : w′ ⊒ w) → RMode (only Φ) (suc _) (storeR w′)
    mO e = RMode-only (RMode-↑ (ρS e) m)
    s₁ : ∀ {w′} (e : w′ ⊒ w) → Spot (rα (mO e))
    s₁ e = sO (RMode-↑ (ρS e) m) (σt ↑ˢ e) (sR e m σs σt s′)

------------------------------------------------------------------------
-- Allocating a right store variable
------------------------------------------------------------------------

-- the right allocates in its store; the left stays
tagsR : (w : World) (A : Ty (storeR w)) → TyVar (ΔL w)
  → Tag (ΔL w) (ΔRᴬ w A)
tagsR w A X = renameTag id↪ᵗ (ρᴬ w A) (tag w X)

okBindR : ∀ (w : World) (A : Ty (storeR w)) X
  → tagsR w A (toRenameᵗ (embedᶜˢ ([] {ΔL w})) X)
    ≡ renameTag (embedᶜˢ ([] {ΔL w})) (ρᴬ w A) (tag w X)
okBindR w A X = cong (tagsR w A) (toRename-id-eq X)

worldR : (w : World) → Ty (storeR w) → World
worldR w A = mkWorld (ΔL w) (ΔRᴬ w A) (tagsR w A) (suc (storeR w)) (preᴬ w A)
  (applyStores (bind A ∷ []) (ΣR w))

extR : ∀ (w : World) (A : Ty (storeR w)) → worldR w A ⊒ w
extR w A =
  stepExt {w = w} [] (bind A ∷ []) (stᴬ w A) (tagsR w A) (okBindR w A)

-- whether a right-only conversion's stage may stay at the target's
-- bound
UpBR : Dir → ℕ → ℕ → Set
UpBR ≺ s n = n ≤ s
UpBR ≻ s n = ⊤

upUp : ∀ sl d {s n} → UpBR d s n → UpBR d (upS sl d s) n
upUp false d up = up
upUp true ≺ up = up
upUp true ≻ up = tt

-- one right store step, counted in `≻` only; it runs in the right
-- store (`Steps`)
antiR₁ : ∀ d {n N} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘR Δ₁} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {Mr′ : Term ΘR} {χR : StoreChange (storeR w) ΘR}
    {p₁ : Prefix ΘR Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → n ≤ N → Mr —→[ χR ] Mr′
  → (st : Steps (pre w) (χR ∷ []) p₁ ρ)
  → (tags : TyVar (ΔL w) → Tag (ΔL w) Δ₁)
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ ([] {ΔL w})) X)
            ≡ renameTag (embedᶜˢ ([] {ΔL w})) ρ (tag w X))
  → (∀ {s} → s ≤′ n → s ≤ N → UpBR d s n → tickR d s ≤ n
       → ℰ d s p
           (mkWorld (ΔL w) Δ₁ tags ΘR p₁ (applyStores (χR ∷ []) (ΣR w)))
           (δ ↑ᴵ stepExt {w = w} [] (χR ∷ []) st tags ok) Ml Mr′)
  → ℰ d n p w δ Ml Mr
antiR₁ ≺ {n} p le sr st tags ok k =
  ℰ-anti-≺ p none (↠-step sr ↠-refl) st tags ok
    (k ≤′-refl le ≤-refl ≤-refl)
antiR₁ ≻ {zero} p le sr st tags ok k = ℰ-zero ≻ p _
antiR₁ ≻ {suc s} p le sr st tags ok k =
  ℰ-anti-≻ p ↠-refl (more sr none) st tags ok
    (k (≤′-step ≤′-refl) (≤-trans (n≤1+n s) le) tt ≤-refl)

------------------------------------------------------------------------
-- A right prefix of a sealed descriptor
------------------------------------------------------------------------

module _ (d : Dir) {n′ n} (le : n′ ≤′ n) {ΘL ΘR}
    (Xs : List (TyVar ΘL)) (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR)
    (β′ : TyVar ΘR) (k : ℕ) (w : World)
    (τL : ΘL ↪ᵗ ΔL w) (τR : ΘR ↪ᵗ ΔR w) where

  private
    c′ = renameDesc τL τR c
    Xs′ = map (renameVar τL) Xs
    Ys′ = map (renameWrap τR) Ys

  sealSR→ : ∀ {V V′}
    → leafBelowS d le (sdesc Xs (rseal β′ ∷ Ys) c) k w τL τR V V′
    → sealedRᴿ (ιʷ w) (renameVar τR β′) (repR Ys′ c′)
        (leafBelowS d le (sdesc Xs Ys c) k w τL τR) V V′
  sealSR→ r =
    peelSL-sealedR (ιʷ w) Xs′ c′
      (peelSL-map Xs′ c′ (peelSR→ {Ys = Ys′} {c = c′}) r)

  sealSR← : ∀ {V V′}
    → sealedRᴿ (ιʷ w) (renameVar τR β′) (repR Ys′ c′)
        (leafBelowS d le (sdesc Xs Ys c) k w τL τR) V V′
    → leafBelowS d le (sdesc Xs (rseal β′ ∷ Ys) c) k w τL τR V V′
  sealSR← r =
    peelSL-map Xs′ c′ (peelSR← {ι = ιʷ w} {Ys = Ys′} {c = c′})
      (sealedR-peelSL (ιʷ w) Xs′ c′ r)

-- the stage of a right-sealed leaf is at most the stage
rStage-≤ : ∀ d k → rStage d k ≤ k
rStage-≤ ≺ k = ≤-refl
rStage-≤ ≻ zero = z≤n
rStage-≤ ≻ (suc k) = n≤1+n k

-- a positive stage up to the bound, read one stage down in `≻`, is
-- strictly below it there
rBelowS : ∀ d {k s} → 0 < k → k ≤ s → rBelow d (rStage d k) s
rBelowS ≺ pos le = le
rBelowS ≻ {zero} () le
rBelowS ≻ {suc k} pos le = le

-- the target leaf, written into the prefixed descriptor's core, at the
-- stages a right-only conceal needs
writeUpR : ∀ d {s n a b} (le_s : s ≤′ a) (le_n : n ≤′ b) {w w₁ : World}
    (e₁ : w₁ ⊒ w) (c₀ : SDesc (ΔL w) (ΔR w)) {w′} (e : w′ ⊒ w₁) k
  → UpBR d s n → rBelow d k s → ∀ {V V′}
  → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
      (transportLeaf (ρL e₁) (ρR e₁) (sem (leafBelowS d le_n c₀)))) V V′
  → leafBelowS d le_s (renameSDesc (ρL e₁) (ρR e₁) c₀) k w′
      (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
writeUpR ≺ le_s le_n e₁ c₀ e k up lt r =
  from (leafBelowS-ren ≺ le_s (ρL e₁) (ρR e₁) c₀ k _ _ _)
    (leafBelowS-up ≺ le_n le_s c₀ up _ _ _ r)
writeUpR ≻ le_s le_n e₁ c₀ e k up lt r =
  from (leafBelowS-ren ≻ le_s (ρL e₁) (ρR e₁) c₀ k _ _ _)
    (leafBelowS-bound ≻ le_n le_s c₀ lt _ _ _ r)

------------------------------------------------------------------------
-- The seal hypotheses for a type application's bound variable
------------------------------------------------------------------------

-- V's clause, used at the new right store variable: the leaf of the
-- prefixed descriptor, with bound s, against the target's leaf, with
-- bound n
module SealNewR (d : Dir) {s n a b} (le_s : s ≤′ a) (le_n : n ≤′ b)
    (s≤n : s ≤ n) {w w₁ : World} (e₁ : w₁ ⊒ w)
    (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c : Desc (ΔL w) (ΔR w)) where

  private
    c₀ = sdesc Xs Ys c
    cs₁ = renameSDesc (ρL e₁) (ρR e₁) c₀
    Lt = sem (leafBelowS d le_n c₀)
    Xs₁ = map (renameVar (ρL e₁)) Xs
    Ys₁ = map (renameWrap (ρR e₁)) Ys
    c₁ = renameDesc (ρL e₁) (ρR e₁) c

  -- the target leaf, read in a future of w₁
  readT : ∀ {w′} (e : w′ ⊒ w₁) k {V V′}
    → leafBelowS d le_s cs₁ k w′ (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) V V′
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
        (transportLeaf (ρL e₁) (ρR e₁) Lt)) V V′
  readT e k r =
    leafBelowS-up d le_s le_n c₀ s≤n _ _ _
      (to (leafBelowS-ren d le_s (ρL e₁) (ρR e₁) c₀ k _ _ _) r)

  -- the representation of the new seal
  repβ′ : ∀ {w′} (e : w′ ⊒ w₁)
    → repR (map (renameWrap (id↪ᵗ ∘↪ ρR e)) Ys₁)
        (renameDesc (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) c₁)
      ≡ renameᵗ (toRenameᵗ (ρR e)) (renameᵗ (toRenameᵗ (ρR e₁)) (repR Ys c))
  repβ′ e =
    trans (repR-rename (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) Ys₁ c₁)
      (trans (cong (λ σ → renameᵗ (toRenameᵗ σ) (repR Ys₁ c₁))
               (∘↪-idˡ (ρR e)))
        (cong (renameᵗ (toRenameᵗ (ρR e)))
          (repR-rename (ρL e₁) (ρR e₁) Ys c)))

  varβR : ∀ {w′} (e : w′ ⊒ w₁) (Y : TyVar (ΔR w₁))
    → renameVar (id↪ᵗ ∘↪ ρR e) Y ≡ toRenameᵗ (ρR e) Y
  varβR e Y = cong (λ σ → toRenameᵗ σ Y) (∘↪-idˡ (ρR e))

  -- the new seal's variable and representation, in a future of w₁
  eY : ∀ (β′ : TyVar (storeR w₁)) {w′} (e : w′ ⊒ w₁)
    → renameVar (id↪ᵗ ∘↪ ρR e) (toRenameᵗ (ιʷ w₁) β′)
      ≡ toRenameᵗ (ιʷ w′) (toRenameᵗ (ρS e) β′)
  eY β′ e = trans (varβR e (toRenameᵗ (ιʷ w₁) β′)) (coh e β′)

  TrS : Ty (storeR w) → ∀ {w′} (e : w′ ⊒ w₁) → Ty (storeR w′)
  TrS Tr e = renameᵗ (toRenameᵗ (ρS e)) (renameᵗ (toRenameᵗ (ρS e₁)) Tr)

  eR : ∀ {Tr} → repR Ys c ≡ ιT w Tr → ∀ {w′} (e : w′ ⊒ w₁)
    → repR (map (renameWrap (id↪ᵗ ∘↪ ρR e)) Ys₁)
        (renameDesc (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) c₁)
      ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (TrS Tr e)
  eR {Tr} hTr e =
    trans (repβ′ e)
      (trans (cong (λ T → renameᵗ (toRenameᵗ (ρR e))
                            (renameᵗ (toRenameᵗ (ρR e₁)) T)) hTr)
        (trans (cong (renameᵗ (toRenameᵗ (ρR e))) (coh-ty e₁ Tr))
          (coh-ty e (renameᵗ (toRenameᵗ (ρS e₁)) Tr))))

  -- the conceal at the same stage, strictly below the bound: the
  -- target leaf, sealed, is the prefixed descriptor's leaf
  conS : ∀ (β′ : TyVar (storeR w₁)) {Tr} → repR Ys c ≡ ιT w Tr
    → UpBR d s n → ∀ {w′} (e : w′ ⊒ w₁) {k} → rBelow d k s
    → (sp′ : Spot (toRenameᵗ (ρS e) β′)) → ∀ {Vl Wr}
    → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
        (transportLeaf (ρL e₁) (ρR e₁) Lt)) Vl Wr
    → leafBelowS d le_s
        (sdesc Xs₁ (rseal (toRenameᵗ (ιʷ w₁) β′) ∷ Ys₁) c₁) k w′
        (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) Vl (Wr ⟨ sealᶜ sp′ (TrS Tr e) ⟩)
  conS β′ {Tr} hTr up {w′} e {k} lt sp′ {Vl} {Wr} r =
    sealSR← d le_s Xs₁ Ys₁ c₁ (toRenameᵗ (ιʷ w₁) β′) k w′
      (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) {V′ = Wr ⟨ sealᶜ sp′ (TrS Tr e) ⟩}
      ((sym (eY β′ e) , sym (eR hTr e)) ,
        writeUpR d le_s le_n e₁ c₀ e k up lt r)

  -- a paired binder whose right converts at the store variable β′ and
  -- whose left does not move; the descriptor's right type Ys, c has the
  -- store preimage Tr
  sealNewR : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
      {σt : Δ′ ⇒ˢ storeR w} {T : Ty (ΔL w₁)} (β′ : TyVar (storeR w₁))
      {Tr : Ty (storeR w)}
    → repR Ys c ≡ ιT w Tr → UpBR d s n
    → SealR d s w₁ (r-pair {Φ = pair Φ} {X = zero} ↔-here β′)
        (extPairI T (ιT w₁ (＇ β′))
          (sem (leafBelowS d le_s
            (sdesc Xs₁ (rseal (toRenameᵗ (ιʷ w₁) β′) ∷ Ys₁) c₁)))
          (δt ↑ᴵ e₁))
        (extPairI (repL Xs c) (ιT w Tr) Lt δt ↑ᴵ e₁) ((Tr •ˢ σt) ↑ˢ e₁)
  sealNewR β′ {Tr} hTr up = sRev , sCon
    where
    β″ = toRenameᵗ (ιʷ w₁) β′

    sRev : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → k ≤ s → ∀ {Vl Vr}
      → leafBelowS d le_s (sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁) k w′
          (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) Vl Vr
      → sealedR (toRenameᵗ (ρS e) β′) (TrS Tr e)
          (leafRel d (rStage d k) w′ (transportLeaf (ρL e) (ρR e)
            (transportLeaf (ρL e₁) (ρR e₁) Lt))) Vl Vr
    sRev {w′} e {k} pos le r =
      sealedRᴿ→ (ιʷ w′)
        (sealedRᴿ-map (eY β′ e) (eR hTr e)
          (λ q → leafBelowS-down d le_n c₀ (rStage-≤ d k) w′ _ _
                   (readT e k q))
          (sealSR→ d le_s Xs₁ Ys₁ c₁ β″ k w′ (id↪ᵗ ∘↪ ρL e)
            (id↪ᵗ ∘↪ ρR e) r))

    -- one stage down in `≻`: the target is read there first
    sCon : ∀ {w′} (e : w′ ⊒ w₁) {k} → 0 < k → k ≤ s
      → (sp′ : Spot (toRenameᵗ (ρS e) β′)) → ∀ {Vl Wr}
      → leafRel d k w′ (transportLeaf (ρL e) (ρR e)
          (transportLeaf (ρL e₁) (ρR e₁) Lt)) Vl Wr
      → leafBelowS d le_s (sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁) (rStage d k) w′
          (id↪ᵗ ∘↪ ρL e) (id↪ᵗ ∘↪ ρR e) Vl
          (Wr ⟨ sealᶜ sp′ (TrS Tr e) ⟩)
    sCon {w′} e {k} pos le sp′ r =
      conS β′ hTr up e (rBelowS d pos le) sp′
        (leafRel-down d (rStage-≤ d k) w′
          (GoodLeaf-transport (ρL e) (ρR e)
            (GoodLeaf-transport (ρL e₁) (ρR e₁)
              (leafBelowS-good d le_n c₀)))
          r)

------------------------------------------------------------------------
-- The hypotheses for a type application's bound variable
------------------------------------------------------------------------

module _ {Δ Δ′} {Φ : Corr Δ Δ′} {d : Dir} {N : ℕ}
    {w : World} {δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {σt : Δ′ ⇒ˢ storeR w}
    {w₁ : World} (e₁ : w₁ ⊒ w)
    {β′ : TyVar (storeR w₁)} (nb : ∀ Y → toRenameᵗ (ρS e₁) Y ≢ β′)
    {Ls : Leaf (ΔL w₁) (ΔR w₁)} {Lt : Leaf (ΔL w) (ΔR w)}
    {Tr : Ty (storeR w)} where

  private
    ρl = toRenameᵗ (ρL e₁)
    ρs = toRenameᵗ (ρS e₁)


  -- a paired binder; the left does not convert, and is instantiated at
  -- Tl itself
  RConvI-newR : ∀ {Tl : Ty (ΔL w)} {T : Ty (ΔL w₁)} {Nβ}
    → T ≡ renameᵗ ρl Tl → Nβ ≤ N
    → FreshIR Φ d N w δt σt
    → GoodLeaf Ls → GoodLeaf Lt → FreshR d w Lt Tr
    → SealR d Nβ w₁ (r-pair {Φ = pair Φ} {X = zero} ↔-here β′)
        (extPairI T (ιT w₁ (＇ β′)) Ls (δt ↑ᴵ e₁))
        (extPairI Tl (ιT w Tr) Lt δt ↑ᴵ e₁) ((Tr •ˢ σt) ↑ˢ e₁)
    → RCΣ w₁ (just (β′ , renameᵗ ρs Tr))
    → RConvI d Nβ w₁ (r-pair {Φ = pair Φ} {X = zero} ↔-here β′)
        (extPairI T (ιT w₁ (＇ β′)) Ls (δt ↑ᴵ e₁))
        (extPairI Tl (ιT w Tr) Lt δt ↑ᴵ e₁)
        (＇ β′ •ˢ (σt ↑ˢ e₁)) ((Tr •ˢ σt) ↑ˢ e₁)
  goodS (RConvI-newR {T = T} eqT le h gs gt ft si bs) =
    GoodI-extPairI {T = T} {T′ = ιT w₁ (＇ β′)} {δ = δt ↑ᴵ e₁} gs
      (GoodI-↑ {δ = δt} (fgoodR h) e₁)
  goodT (RConvI-newR {Tl = Tl} eqT le h gs gt ft si bs) =
    GoodI-↑ {δ = extPairI Tl (ιT w Tr) Lt δt}
      (GoodI-extPairI {T = Tl} {T′ = ιT w Tr} {δ = δt} gt (fgoodR h)) e₁
  selfR (RConvI-newR eqT le h gs gt ft si bs) = refl
  tyL (RConvI-newR eqT le h gs gt ft si bs) zero = eqT
  tyL (RConvI-newR eqT le h gs gt ft si bs) (suc Z) = refl
  tyR (RConvI-newR eqT le h gs gt ft si bs) zero = replaceTy-self β′ _
  tyR (RConvI-newR eqT le h gs gt ft si bs) (suc Y) =
    replaceTy-new ρs _ nb (σt Y)
  rcΣ (RConvI-newR eqT le h gs gt ft si bs) = bs
  leafO (RConvI-newR eqT le h gs gt ft si bs) zero o = ⊥-elim (o refl)
  leafO (RConvI-newR eqT le h gs gt ft si bs) (suc Z) o = ≈ˡ-refl
  convP (RConvI-newR eqT le h gs gt ft si bs) ↔-here o = ⊥-elim (o refl)
  convP (RConvI-newR eqT le h gs gt ft si bs) (↔-pair {X = Z} {Y = Y′} z) o =
    fresh→convR {d = d} e₁ {L = leaf δt Z} nb (renameᵗ ρs Tr) bs
      (fR h z)
  genR (RConvI-newR eqT le h gs gt ft si bs) ↔-here =
    FreshR-↑ {d = d} e₁ {L = Lt} {Tr} ft
  genR (RConvI-newR eqT le h gs gt ft si bs) (↔-pair {X = Z} {Y = Y′} z) =
    FreshR-↑ {d = d} e₁ {L = leaf δt Z} {σt Y′} (fR h z)
  genRS (RConvI-newR eqT le h gs gt ft si bs) ↔-here =
    storeFreshR {d = d} {N = N} {w = w₁} {L = Ls} gs {γ′ = β′}
  genRS (RConvI-newR eqT le h gs gt ft si bs) (↔-pair {X = Z} {Y = Y′} z) =
    FreshR-↑ {d = d} e₁ {L = leaf δt Z} {σt Y′} (fR h z)
  sealR (RConvI-newR eqT le h gs gt ft si bs) = si
  oracleR (RConvI-newR eqT le h gs gt ft si bs) = OracleR-down le (forcR h)

------------------------------------------------------------------------
-- `∀⊑∀`: the right instantiates its proxy; the left's instantiation is
-- read from the clause at a right-sealed descriptor
------------------------------------------------------------------------

module PairR (d : Dir) (N : ℕ) {Δ Δ′} {Φ : Corr Δ Δ′} {A B}
    (p : pair Φ ⊢ A ⊑ B) (revIH : RevR d p) (conIH : ConR d p) where

  private
    cong₃′ : ∀ {Θ} {M M′ : Term Θ} {C C′ T T″}
      → M ≡ M′ → C ≡ C′ → T ≡ T″ → M ⦂∀ C [ T ] ≡ M′ ⦂∀ C′ [ T″ ]
    cong₃′ refl refl refl = refl

  -- the descriptor's right type has the store preimage Tr, at which the
  -- right instantiates
  pairRevR : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (`∀ B) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → allPair d n p w δs Vl Vr
    → ∀ Xs Ys c → WFDesc c → ∀ {Tr} → repR Ys c ≡ ιT w Tr
    → ℰ d n p w (extPairI (repL Xs c) (ιT w Tr)
          (sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c))) δt)
        (Vl ⦂∀ substᵗ (extsᵗ (δl δt)) A [ repL Xs c ])
        ((Vr ⟨ ∀♯ (rev (sucₛ s′) (⇑ᵗ (rR m σt)) (substᵗ (extsᵗ σs) B)) ⟩)
           ⦂∀ substᵗ (extsᵗ σt) B [ Tr ])
  pairRevR {n} w {X} {m} {δs} {δt} {σs} {σt} h s′ ps le {Vl} {Vr} vl vr r
      Xs Ys c wf {Tr} hTr =
    antiR₁ d p le stepR (stᴬ w Tr) (tagsR w Tr) (okBindR w Tr) inner
    where
    Tl = repL Xs c
    α′ = rα m
    R′ = rR m σt
    cR = rev (sucₛ s′) (⇑ᵗ R′) (substᵗ (extsᵗ σs) B)
    BtL = substᵗ (extsᵗ (δl δt)) A
    BtR = substᵗ (extsᵗ σt) B
    stepR = instStep cR vr (tgt-body α′ R′ σs σt (tyR h) B)

    e₁ = extR w Tr
    w₁ = worldR w Tr
    ρL₁ = ρL e₁
    ρR₁ = ρR e₁
    ρS₁ = ρS e₁
    β″ = toRenameᵗ (ιʷ w₁) zero
    Xs₁ = map (renameVar ρL₁) Xs
    Ys₁ = map (renameWrap ρR₁) Ys
    c₁ = renameDesc ρL₁ ρR₁ c
    T₁ = repL Xs₁ c₁
    Lt = sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c))
    m₀ = RMode-↑ ρS₁ m
    m₁ = RMode-pair m₀
    mβ = r-pair {Φ = pair Φ} {X = zero} ↔-here zero

    rc₁≡ : rcR m₁ (＇ zero •ˢ (σt ↑ˢ e₁)) ≡ just (suc α′ , ⇑ᵗ R′)
    rc₁≡ = cong₂ (λ a b → just (a , b))
      (trans (rα-pair m₀) (trans (rα-↑ ρS₁ m) (embed-var Tr α′)))
      (trans (rR-pair m₀ (σt ↑ˢ e₁) (＇ zero))
        (trans (rR-↑ ρS₁ m σt) (shift-ty Tr R′)))

    -- the body's spot
    sα′ : Spot (rα m₁)
    sα′ = subst RSpot (sym rc₁≡) (sucₛ s′)

    ne₀ : zero ≢ rα m₀
    ne₀ eq = new-bind Tr α′ (sym (trans eq (rα-↑ ρS₁ m)))

    inner : ∀ {s} → s ≤′ n → s ≤ N → UpBR d s n → tickR d s ≤ n
      → ℰ d s p w₁ (extPairI Tl (ιT w Tr) Lt δt ↑ᴵ e₁)
          (Vl ⦂∀ BtL [ Tl ])
          ((⇑ᵗᵐ Vr ⦂∀ (bind Tr ▷ᵇ substᵗ (extsᵗ σs) B) [ ＇ zero ])
             ⟨ cR ⟩ ⟨ rev (sealₛ zero) (⇑ᵗ Tr) BtR ⟩)
    inner {s} le_s s≤N up t =
      ℰ-bind₂ d s p p w₁ {δ₁ = δtβ} {δ₂ = δtg}
        nothing (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BtR)))
        (ℰ-bind₂ d s p p w₁ {δ₁ = δsβ} {δ₂ = δtβ}
          nothing (just (cast cR)) clause K₁)
        K₂
      where
      c″ = sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁
      Ls = sem (leafBelowS d le_s c″)
      gLs = leafBelowS-good d le_s c″
      δsβ = extPairI T₁ (ιT w₁ (＇ zero)) Ls (δs ↑ᴵ e₁)
      δtβ = extPairI T₁ (ιT w₁ (＇ zero)) Ls (δt ↑ᴵ e₁)
      δtg = extPairI Tl (ιT w Tr) Lt δt ↑ᴵ e₁
      σsβ = ＇ zero •ˢ (σs ↑ˢ e₁)
      σtβ = ＇ zero •ˢ (σt ↑ˢ e₁)
      σtg = (Tr •ˢ σt) ↑ˢ e₁

      psα : PreS w₁ δsβ δtβ σsβ σtβ B
      psα = PreB-ext B (PreB-↑ (pS ps) e₁) (＇ zero) ,ᵖ
        PreB-ext B (PreB-↑ (pT ps) e₁) (＇ zero)

      hα : RConvI d N w₁ m₁ δsβ δtβ σsβ σtβ
      hα = RConvI-extPair {T = T₁} {l = Ls} gLs ne₀
        (storeConvR {d = d} {N = N} {w = w₁} gLs {γ′ = zero}
          (rR m₀ (σt ↑ˢ e₁)) ne₀)
        (storeFreshR {d = d} {N = N} {w = w₁} gLs {γ′ = zero})
        (RConvI-↑ e₁ h)

      hβ : RConvI d s w₁ mβ δtβ δtg σtβ σtg
      psβ : PreS w₁ δtβ δtg σtβ σtg B
      psβ = pT psα ,ᵖ PreB-↑ (PreB-ext B (pT ps) Tr) e₁
      hβ = RConvI-newR e₁ (new-bind Tr) {Ls = Ls} {Lt = Lt} {Tr = Tr}
        {Tl = Tl} {T = T₁} (repL-rename ρL₁ ρR₁ Xs c) s≤N (freshTR h) gLs
        (leafBelowS-good d (≤′-refl {n}) (sdesc Xs Ys c))
        (oracleR h (≤′-refl {n}) le (sdesc Xs Ys c) wf Tr hTr)
        (SealNewR.sealNewR d le_s (≤′-refl {n}) (≤′⇒≤ le_s) e₁ Xs Ys c
          {Φ = Φ} {δt = δt} {σt = σt} {T = T₁} zero hTr up)
        (bind-Σ (ΣR w) Tr)

      clause : ℰ d s p w₁ δsβ (Vl ⦂∀ BtL [ Tl ])
        (⇑ᵗᵐ Vr ⦂∀ (bind Tr ▷ᵇ substᵗ (extsᵗ σs) B) [ ＇ zero ])
      clause =
        ℰᵍ-≡
          (cong₃′ (renameᵗᵐ-id Vl)
            (substᵗ-cong A (exts-cong (λ Z →
              trans (renameTy-id (δl δs Z)) (tyL h Z))))
            (trans (repL-rename ρL₁ ρR₁ Xs c) (renameTy-id Tl)))
          (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term Tr Vr)
            (annot Tr σs B))
          (ℰᵍ-map d s w₁
            (λ le′ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le′ le_s) le′ p w″)
            (r e₁ le_s c″ (WFDesc-rename ρL₁ ρR₁ c wf) (＇ zero) refl
              (substᵗ (extsᵗ (σs ↑ˢ e₁)) B)
              (PreB-body B (PreB-↑ (pS ps) e₁))))

      K₁ : ∀ {w₂} (e₂ : w₂ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
        → Value Ql → Value Qr → 𝒱 d k p w₂ (δsβ ↑ᴵ e₂) Ql Qr
        → ℰ d k p w₂ (δtβ ↑ᴵ e₂) Ql
            (mplug (renameMFrame (ρS e₂) (just (cast cR))) Qr)
      K₁ e₂ {k} k≤s {Ql} {Qr} ql qr q =
        ℰᵍ-≡ refl
          (trans (revM-↑ e₂ (rcR-↑ (ρS e₂) m₁ σtβ) sα′ σsβ Qr B)
            (trans (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                     (revF-≡ rc₁≡ (sucₛ s′)))
              (⟨rev⟩-ren (ρS e₂) refl (sucₛ s′) refl (open0 Tr σs B))))
          (revIH (RConvI-↑ e₂ hα) (sR e₂ m₁ σsβ σtβ sα′)
            (PreS-↑ psα e₂) (≤-trans k≤s s≤N) ql qr q)

      K₂ : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
        → Value Ql → Value Qr → 𝒱 d k p w₃ (δtβ ↑ᴵ e₃) Ql Qr
        → ℰ d k p w₃ (δtg ↑ᴵ e₃) Ql
            (mplug (renameMFrame (ρS e₃)
              (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BtR)))) Qr)
      K₂ e₃ {k} k≤s {Ql} {Qr} ql qr q =
        ℰᵍ-≡ refl
          (trans (revM-↑ e₃ (rcR-↑ (ρS e₃) mβ σtg) (sealₛ zero) σtβ Qr B)
            (⟨rev⟩-ren (ρS e₃) refl (sealₛ zero) (shift-ty Tr Tr)
              (open0 Tr σt B)))
          (revIH (RConvI-↑ e₃ hβ) (sR e₃ mβ σtβ σtg (sealₛ zero))
            (PreS-↑ psβ e₃) k≤s ql qr q)

  pairConR : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (`∀ B) → ConRm d m n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → allPair d n p w δt Wl Wr
    → ∀ Xs Ys c → WFDesc c → ∀ {Tr} → repR Ys c ≡ ιT w Tr
    → ℰ d n p w (extPairI (repL Xs c) (ιT w Tr)
          (sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c))) δs)
        (Wl ⦂∀ substᵗ (extsᵗ (δl δs)) A [ repL Xs c ])
        ((Wr ⟨ ∀♯ (con (sucₛ s′) (⇑ᵗ (rR m σt)) (substᵗ (extsᵗ σs) B)) ⟩)
           ⦂∀ substᵗ (extsᵗ σs) B [ Tr ])
  pairConR {n} w {X} {m} {δs} {δt} {σs} {σt} h s′ ps cb {Wl} {Wr} wl wr r
      Xs Ys c wf {Tr} hTr =
    antiR₁ d p (ConRb-≤ d (isNoneR m) cb) stepR (stᴬ w Tr) (tagsR w Tr)
      (okBindR w Tr) inner
    where
    Tl = repL Xs c
    α′ = rα m
    R′ = rR m σt
    BsL = substᵗ (extsᵗ (δl δs)) A
    BsR = substᵗ (extsᵗ σs) B
    cR = con (sucₛ s′) (⇑ᵗ R′) BsR

    tgtR : replaceTy (suc α′) (⇑ᵗ R′) BsR ≡ substᵗ (extsᵗ σt) B
    tgtR = tgt-body α′ R′ σs σt (tyR h) B

    stepR = instStep {T = Tr} cR wr refl

    e₁ = extR w Tr
    w₁ = worldR w Tr
    ρL₁ = ρL e₁
    ρR₁ = ρR e₁
    ρS₁ = ρS e₁
    β″ = toRenameᵗ (ιʷ w₁) zero
    Xs₁ = map (renameVar ρL₁) Xs
    Ys₁ = map (renameWrap ρR₁) Ys
    c₁ = renameDesc ρL₁ ρR₁ c
    T₁ = repL Xs₁ c₁
    Lt = sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c))
    m₀ = RMode-↑ ρS₁ m
    m₁ = RMode-pair m₀
    mβ = r-pair {Φ = pair Φ} {X = zero} ↔-here zero

    rc₁≡ : rcR m₁ (＇ zero •ˢ (σt ↑ˢ e₁)) ≡ just (suc α′ , ⇑ᵗ R′)
    rc₁≡ = cong₂ (λ a b → just (a , b))
      (trans (rα-pair m₀) (trans (rα-↑ ρS₁ m) (embed-var Tr α′)))
      (trans (rR-pair m₀ (σt ↑ˢ e₁) (＇ zero))
        (trans (rR-↑ ρS₁ m σt) (shift-ty Tr R′)))

    -- the body's spot
    sα′ : Spot (rα m₁)
    sα′ = subst RSpot (sym rc₁≡) (sucₛ s′)

    ne₀ : zero ≢ rα m₀
    ne₀ eq = new-bind Tr α′ (sym (trans eq (rα-↑ ρS₁ m)))

    inner : ∀ {s} → s ≤′ n → s ≤ N → UpBR d s n → tickR d s ≤ n
      → ℰ d s p w₁ (extPairI Tl (ιT w Tr) Lt δs ↑ᴵ e₁)
          (Wl ⦂∀ BsL [ Tl ])
          ((⇑ᵗᵐ Wr ⦂∀ (bind Tr ▷ᵇ replaceTy (suc α′) (⇑ᵗ R′) BsR)
              [ ＇ zero ])
             ⟨ cR ⟩ ⟨ rev (sealₛ zero) (⇑ᵗ Tr) BsR ⟩)
    inner {s} le_s s≤N up t =
      ℰ-bind₂ d s p p w₁ {δ₁ = δsβ} {δ₂ = δsg}
        nothing (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BsR)))
        (conBind d sl p p w₁ {δ₁ = δtβ} {δ₂ = δsβ}
          nothing (just (cast cR)) clause K₁)
        K₂
      where
      -- the clause is read at the conceal's stage, one up when it has
      -- slack: the right's instantiation step pays for it
      sl = slackOf (isNoneR m) p
      u≤n : upS sl d s ≤ n
      u≤n = ≤-trans (upS≤tick sl d s) t
      le_u : upS sl d s ≤′ n
      le_u = ≤⇒≤′ u≤n
      u≤N : upS sl d s ≤ N
      u≤N = ≤-trans u≤n (ConRb-≤ d (isNoneR m) cb)
      c″ = sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁
      Ls = sem (leafBelowS d le_u c″)
      gLs = leafBelowS-good d le_u c″
      δsβ = extPairI T₁ (ιT w₁ (＇ zero)) Ls (δs ↑ᴵ e₁)
      δtβ = extPairI T₁ (ιT w₁ (＇ zero)) Ls (δt ↑ᴵ e₁)
      δsg = extPairI Tl (ιT w Tr) Lt δs ↑ᴵ e₁
      σsβ = ＇ zero •ˢ (σs ↑ˢ e₁)
      σtβ = ＇ zero •ˢ (σt ↑ˢ e₁)
      σsg = (Tr •ˢ σs) ↑ˢ e₁

      psα : PreS w₁ δsβ δtβ σsβ σtβ B
      psα = PreB-ext B (PreB-↑ (pS ps) e₁) (＇ zero) ,ᵖ
        PreB-ext B (PreB-↑ (pT ps) e₁) (＇ zero)

      hα : RConvI d N w₁ m₁ δsβ δtβ σsβ σtβ
      hα = RConvI-extPair {T = T₁} {l = Ls} gLs ne₀
        (storeConvR {d = d} {N = N} {w = w₁} gLs {γ′ = zero}
          (rR m₀ (σt ↑ˢ e₁)) ne₀)
        (storeFreshR {d = d} {N = N} {w = w₁} gLs {γ′ = zero})
        (RConvI-↑ e₁ h)

      hβ : RConvI d (upS sl d s) w₁ mβ δsβ δsg σsβ σsg
      psβ : PreS w₁ δsβ δsg σsβ σsg B
      psβ = pS psα ,ᵖ PreB-↑ (PreB-ext B (pS ps) Tr) e₁
      hβ = RConvI-newR e₁ (new-bind Tr) {Ls = Ls} {Lt = Lt} {Tr = Tr}
        {Tl = Tl} {T = T₁} (repL-rename ρL₁ ρR₁ Xs c) u≤N (freshSR h) gLs
        (leafBelowS-good d (≤′-refl {n}) (sdesc Xs Ys c))
        (oracleR h (≤′-refl {n}) (ConRb-≤ d (isNoneR m) cb)
          (sdesc Xs Ys c) wf Tr hTr)
        (SealNewR.sealNewR d le_u (≤′-refl {n}) u≤n e₁ Xs Ys c
          {Φ = Φ} {δt = δs} {σt = σs} {T = T₁} zero hTr (upUp sl d up))
        (bind-Σ (ΣR w) Tr)

      clause : ℰ d (upS sl d s) p w₁ δtβ (Wl ⦂∀ BsL [ Tl ])
        (⇑ᵗᵐ Wr ⦂∀ (bind Tr ▷ᵇ replaceTy (suc α′) (⇑ᵗ R′) BsR)
          [ ＇ zero ])
      clause =
        ℰᵍ-≡
          (cong₃′ (renameᵗᵐ-id Wl)
            (substᵗ-cong A (exts-cong (λ Z →
              trans (renameTy-id (δl δt Z)) (sym (tyL h Z)))))
            (trans (repL-rename ρL₁ ρR₁ Xs c) (renameTy-id Tl)))
          (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term Tr Wr)
            (trans (annot Tr σt B)
              (cong (renameᵗ (extᵗ suc)) (sym tgtR))))
          (ℰᵍ-map d (upS sl d s) w₁
            (λ le′ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le′ le_u) le′ p w″)
            (r e₁ le_u c″ (WFDesc-rename ρL₁ ρR₁ c wf) (＇ zero) refl
              (substᵗ (extsᵗ (σt ↑ˢ e₁)) B)
              (PreB-body B (PreB-↑ (pT ps) e₁))))

      eqB : ∀ {w₂} (e₂ : w₂ ⊒ w₁)
        → isNoneR (RMode-↑ (ρS e₂) m₁) ≡ isNoneR m
      eqB e₂ = trans (isNoneR-↑ (ρS e₂) m₁)
        (trans (isNoneR-pair m₀) (isNoneR-↑ ρS₁ m))

      K₁ : ∀ {w₂} (e₂ : w₂ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
        → Value Ql → Value Qr → 𝒱 d (upS sl d k) p w₂ (δtβ ↑ᴵ e₂) Ql Qr
        → ℰ d k p w₂ (δsβ ↑ᴵ e₂) Ql
            (mplug (renameMFrame (ρS e₂) (just (cast cR))) Qr)
      K₁ {w₂} e₂ {k} k≤s {Ql} {Qr} ql qr q =
        ℰᵍ-≡ refl
          (trans (conM-↑ e₂ (rcR-↑ (ρS e₂) m₁ σtβ) sα′ σsβ Qr B)
            (trans (cong (λ F → mplug (renameMFrame (ρS e₂) F) Qr)
                     (conF-≡ rc₁≡ (sucₛ s′)))
              (⟨con⟩-ren (ρS e₂) refl (sucₛ s′) refl (open0 Tr σs B))))
          (conIH (RConvI-↑ e₂ hα) (sR e₂ m₁ σsβ σtβ sα′) (PreS-↑ psα e₂)
            (subst (λ b → ConRb d b k _) (sym (eqB e₂))
              (ConRb-down d (isNoneR m) (≤-trans k≤s (≤′⇒≤ le_s)) cb))
            ql qr
            (subst (λ b → 𝒱 d (upS (slackOf b p) d k) p w₂ (δtβ ↑ᴵ e₂)
                            Ql Qr)
              (sym (eqB e₂)) q))

      K₂ : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
        → Value Ql → Value Qr → 𝒱 d k p w₃ (δsβ ↑ᴵ e₃) Ql Qr
        → ℰ d k p w₃ (δsg ↑ᴵ e₃) Ql
            (mplug (renameMFrame (ρS e₃)
              (just (cast (rev (sealₛ zero) (⇑ᵗ Tr) BsR)))) Qr)
      K₂ e₃ {k} k≤s {Ql} {Qr} ql qr q =
        ℰᵍ-≡ refl
          (trans (revM-↑ e₃ (rcR-↑ (ρS e₃) mβ σsg) (sealₛ zero) σsβ Qr B)
            (⟨rev⟩-ren (ρS e₃) refl (sealₛ zero) (shift-ty Tr Tr)
              (open0 Tr σs B)))
          (revIH (RConvI-↑ e₃ hβ) (sR e₃ mβ σsβ σsg (sealₛ zero))
            (PreS-↑ psβ e₃) (≤-trans k≤s (≤upS sl d s)) ql qr q)

  -- the clauses of converted values
  revV : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (`∀ B) → n ≤ N
    → ∀ {Vl Vr} → Value Vl → Value Vr → allPair d n p w δs Vl Vr
    → allPair d n p w δt Vl (revM (rcR m σt) s′ (substᵗ σs (`∀ B)) Vr)
  revV {n} w {m = m} {δs} {δt} {σs} {σt} h s′ ps le {Vl} {Vr} vl vr r =
    allPair-from d n p w {δ = δt}
      λ {w′} e {n′} le′ (sdesc Xs Ys c) wf T₀ eqT B₀ eqB →
      ℰ-pairI (sym eqT)
        (ℰᵍ-≡ refl
          (cong₂ (λ M C → M ⦂∀ C [ T₀ ])
            (sym (revVR e m σs σt s′ Vr (`∀ B)))
            (pre∀ B (PreB-↑ (pT ps) e) eqB))
          (pairRevR {n′} _ (RConvI-↑ e h) (sR e m σs σt s′) (PreS-↑ ps e)
            (≤-trans le′ le)
            (renameᵗᵐ-preserves-Value (ρL e) vl)
            (renameᵗᵐ-preserves-Value (ρS e) vr)
            (allPair-down d le′ p _ (allPair-mono d n p e r)) Xs Ys c wf
            eqT))

  conV : ∀ {n} w {X} {m : RMode Φ X (storeR w)} {δs δt σs σt}
      (h : RConvI d N w m δs δt σs σt) (s′ : Spot (rα m))
    → PreS w δs δt σs σt (`∀ B) → ConRm d m n N
    → ∀ {Wl Wr} → Value Wl → Value Wr → allPair d n p w δt Wl Wr
    → allPair d n p w δs Wl (conM (rcR m σt) s′ (substᵗ σs (`∀ B)) Wr)
  conV {n} w {m = m} {δs} {δt} {σs} {σt} h s′ ps cb {Wl} {Wr} wl wr r =
    allPair-from d n p w {δ = δs}
      λ {w′} e {n′} le′ (sdesc Xs Ys c) wf T₀ eqT B₀ eqB →
      ℰ-pairI (sym eqT)
        (ℰᵍ-≡ refl
          (cong₂ (λ M C → M ⦂∀ C [ T₀ ])
            (sym (conVR e m σs σt s′ Wr (`∀ B)))
            (pre∀ B (PreB-↑ (pS ps) e) eqB))
          (pairConR {n′} _ (RConvI-↑ e h) (sR e m σs σt s′) (PreS-↑ ps e)
            (ConRm-↑ d (ρS e) m le′ cb)
            (renameᵗᵐ-preserves-Value (ρL e) wl)
            (renameᵗᵐ-preserves-Value (ρS e) wr)
            (allPair-down d le′ p _ (allPair-mono d n p e r)) Xs Ys c wf
            eqT))

------------------------------------------------------------------------
-- The lemma
------------------------------------------------------------------------

mutual
  revR : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → RevR d p
  revR d ★⊑★ = revR★ d ★⊑★
  revR d ι⊑ι = revRι d
  revR d (X⊑Y z) = rev-varR d z
  revR d (⇒⊑⇒ p q) {N} {w} {m = m} {σt = σt} h s′ ps {k} le vl vr r =
    ℰ-value d k (⇒⊑⇒ p q) w vl (revM-fun (rcR m σt) s′ vr)
      (to (𝒱-⇒ d k p q w)
        (fun-rev h s′ ps le vl vr (from (𝒱-⇒ d k p q w) r)))
    where
    open FunConvR d N p q (λ h′ → revR d p h′) (λ h′ → conR d p h′)
      (λ h′ → revR d q h′) (λ h′ → conR d q h′)
  revR d (∀⊑∀ p) {N} {w} {m = m} {σt = σt} h s′ ps {k} le vl vr r =
    ℰ-value d k (∀⊑∀ p) w vl (revM-all (rcR m σt) s′ vr)
      (to (𝒱-∀ d k p w)
        (PairR.revV d N p (λ h′ → revR d p h′) (λ h′ → conR d p h′)
          w h s′ ps le vl vr (from (𝒱-∀ d k p w) r)))
  revR d (⇒⊑★ p q) = revR★ d (⇒⊑★ p q)
  revR d ι⊑★ = revR★ d ι⊑★
  revR d (X⊑★ z) = revR★ d (X⊑★ z)
  revR d (∀⊑ {B = ★} Anv z p) = revR★ d (∀⊑ Anv z p)
  revR d (∀⊑ {B = ＇ Y} Anv z p) h s′ ps le vl vr r = ⊥-elim (nv⊑var p Anv)
  revR d (∀⊑ {B = ‵ ι} Anv z p) h s′ ps le vl vr r = ⊥-elim (⊑ι-closed p z)
  revR d (∀⊑ {B = B₁ ⇒ B₂} Anv z p) {N} {w} {m = m} {σt = σt} h s′ ps {k}
      le vl vr r =
    ℰ-value d k (∀⊑ Anv z p) w vl (revM-fun (rcR m σt) s′ vr)
      (to (𝒱-∀⊑⇒ d k Anv z p w)
        (OnlyVR.revV d N p (λ h′ → revR d p h′)
          (toConR₀ d p (noVar⇒ p) (λ h′ → conR d p h′))
          w h s′ ps le vl vr (from (𝒱-∀⊑⇒ d k Anv z p w) r)))
  revR d (∀⊑ {B = `∀ B₁} Anv z p) {N} {w} {m = m} {σt = σt} h s′ ps {k}
      le vl vr r =
    ℰ-value d k (∀⊑ Anv z p) w vl (revM-all (rcR m σt) s′ vr)
      (to (𝒱-∀⊑∀ d k Anv z p w)
        (OnlyVR.revV d N p (λ h′ → revR d p h′)
          (toConR₀ d p (noVar∀ p) (λ h′ → conR d p h′))
          w h s′ ps le vl vr (from (𝒱-∀⊑∀ d k Anv z p w) r)))
  revR d (∀⊑★ p) = revR★ d (∀⊑★ p)
  revR d bot-elim h s′ ps {k} le vl vr r = ⊥-elim (𝒱-bot d k _ r)
  revR d bot⊑★ = revR★ d bot⊑★

  conR : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B) → ConR d p
  conR d ★⊑★ = conR★ d ★⊑★
  conR d ι⊑ι = conRι d
  conR d (X⊑Y z) = con-varR d z
  conR d (⇒⊑⇒ p q) {N} {w} {m = m} {σt = σt} h s′ ps {k} cb wl wr r =
    ℰ-value d k (⇒⊑⇒ p q) w wl (conM-fun (rcR m σt) s′ wr)
      (to (𝒱-⇒ d k p q w)
        (fun-con h s′ ps cb wl wr (from (𝒱-⇒ d k p q w) r)))
    where
    open FunConvR d N p q (λ h′ → revR d p h′) (λ h′ → conR d p h′)
      (λ h′ → revR d q h′) (λ h′ → conR d q h′)
  conR d (∀⊑∀ p) {N} {w} {m = m} {σt = σt} h s′ ps {k} cb wl wr r =
    ℰ-value d k (∀⊑∀ p) w wl (conM-all (rcR m σt) s′ wr)
      (to (𝒱-∀ d k p w)
        (PairR.conV d N p (λ h′ → revR d p h′) (λ h′ → conR d p h′)
          w h s′ ps cb wl wr (from (𝒱-∀ d k p w) r)))
  conR d (⇒⊑★ p q) = conR★ d (⇒⊑★ p q)
  conR d ι⊑★ = conR★ d ι⊑★
  conR d (X⊑★ z) = conR★ d (X⊑★ z)
  conR d (∀⊑ {B = ★} Anv z p) = conR★ d (∀⊑ Anv z p)
  conR d (∀⊑ {B = ＇ Y} Anv z p) h s′ ps cb wl wr r = ⊥-elim (nv⊑var p Anv)
  conR d (∀⊑ {B = ‵ ι} Anv z p) h s′ ps cb wl wr r =
    ⊥-elim (⊑ι-closed p z)
  conR d (∀⊑ {B = B₁ ⇒ B₂} Anv z p) {N} {w} {m = m} {σt = σt} h s′ ps {k}
      cb wl wr r =
    ℰ-value d k (∀⊑ Anv z p) w wl (conM-fun (rcR m σt) s′ wr)
      (to (𝒱-∀⊑⇒ d k Anv z p w)
        (OnlyVR.conV d N p (λ h′ → revR d p h′)
          (toConR₀ d p (noVar⇒ p) (λ h′ → conR d p h′))
          w h s′ ps cb wl wr (from (𝒱-∀⊑⇒ d k Anv z p w) r)))
  conR d (∀⊑ {B = `∀ B₁} Anv z p) {N} {w} {m = m} {σt = σt} h s′ ps {k}
      cb wl wr r =
    ℰ-value d k (∀⊑ Anv z p) w wl (conM-all (rcR m σt) s′ wr)
      (to (𝒱-∀⊑∀ d k Anv z p w)
        (OnlyVR.conV d N p (λ h′ → revR d p h′)
          (toConR₀ d p (noVar∀ p) (λ h′ → conR d p h′))
          w h s′ ps cb wl wr (from (𝒱-∀⊑∀ d k Anv z p w) r)))
  conR d (∀⊑★ p) = conR★ d (∀⊑★ p)
  conR d bot-elim h s′ ps {k} cb wl wr r = ⊥-elim (𝒱-bot d k _ r)
  conR d bot⊑★ = conR★ d bot⊑★

-- with no converted variable there is no slack (`proof.LR.ConvClose`)
∧false : ∀ b → b ∧ false ≡ false
∧false true = refl
∧false false = refl

conR-none : ∀ d {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ B)
    {N w X α′ R′} {δs δt σs σt}
  → RConvI d N w (r-none {Φ = Φ} {X = X} α′ R′) δs δt σs σt
  → (s′ : Spot α′) → PreS w δs δt σs σt B → ∀ {k} → k ≤ N
  → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d k p w δt Wl Wr
  → ℰ d k p w δs Wl (conM (just (α′ , R′)) s′ (substᵗ σs B) Wr)
conR-none d p h s′ ps {k} le {Wl} {Wr} wl wr r =
  conR d p h s′ ps le wl wr
    (subst (λ sl → 𝒱 d (upS sl d k) p _ _ Wl Wr) (sym (∧false (isVarP p)))
      r)
