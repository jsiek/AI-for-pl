module proof.LR.CaseRTransfer where

-- File Charter:
--   * The right cast alone (`proof.LR.CaseRStatement`) at a right `★`:
--     the left type A below it is not covered by the right cast, and the
--     source (Φs, `δ ⟪ ls ⟫`) and the target (Φt, δ) read it with
--     different correspondences and leaves.  `tr𝒱`: at A ⊑ ★ on both
--     sides, the source's value relation gives the target's, from the
--     base case `VarIR.selfOR` (no cast, a variable left-only on both
--     sides) in every future and both ways (a function's domain is read
--     the other way).
--   * The two derivations have the same shape (a variable below `★` is
--     left-only on both sides; the mixed `∀` shapes contradict the
--     occurrence of the bound variable, `deadZ`), so the lemma is the
--     congruence of `proof.LR.InterpProps`, `𝒱-resp`, with the leaves
--     at the left-only variables mapped by `LeafToF`.
--   * `caseIdStarR`: a right `id ★` alone, its one step and `tr𝒱`.
--     Example: left `ƛ x` (X left-only on both sides, `X → X ⊑ ★`),
--     right `(ƛ y) ⟨★⇒★!⟩ ⟨id ★⟩`; the right steps to `(ƛ y) ⟨★⇒★!⟩`
--     and X's arguments and results move between the two leaves.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Types
open import Consistency using (Env∼; id; renameEnv∼;
  renameEnv∼-preserves)
open import CastTerms using (Term; `_; ƛ_; _·_; Λ_; _⦂∀_[_]; $; _⊕[_]_;
  _⟨_⟩; _↑_; _↓_; blame)
open import Reduction using (β-id)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans)
open import proof.LR.InterpProps using (leafRel-resp; transportLeaf-∘;
  transportLeaf-id; ≈ˡ-sym; ℰᵍ-map)
open import proof.LR.CaseLAll using (deadZ)
open import proof.LR.GroundAgree using (only★)
open import proof.LR.ConvBase using (ℰ-stepR?; step)
open import proof.LR.CaseRStatement

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Leaves that give each other at the variables left-only on both sides
------------------------------------------------------------------------

Leaves : World → TyCtx → Set₁
Leaves w Δ = TyVar Δ → Leaf (ΔL w) (ΔR w)

_⇑ˡ_ : ∀ {w w′} → Leaves w Δ → w′ ⊒ w → Leaves w′ Δ
(ls ⇑ˡ e) X = transportLeaf (ρL e) (ρR e) (ls X)

LeafTo : Dir → Corr Δ Δ′ → Corr Δ Δ′ → (w : World) → Leaves w Δ
  → Leaves w Δ → Set
LeafTo d Φs Φt w ls lt = ∀ {Z} → Φs ∋ Z only → Φt ∋ Z only → ∀ k {Vl Vr}
  → leafRel d k w (ls Z) Vl Vr → leafRel d k w (lt Z) Vl Vr

-- in every future
record LeafToF (d : Dir) (Φs Φt : Corr Δ Δ′) (w : World)
    (ls lt : Leaves w Δ) : Set where
  constructor ltf
  field
    run : ∀ {w′} (e : w′ ⊒ w) → LeafTo d Φs Φt w′ (ls ⇑ˡ e) (lt ⇑ˡ e)

open LeafToF public

now : ∀ {d} {Φs Φt : Corr Δ Δ′} {w} {ls lt : Leaves w Δ}
  → LeafToF d Φs Φt w ls lt → LeafTo d Φs Φt w ls lt
now {d = d} {w = w} {ls} {lt} F {Z} o o′ k r =
  leafRel-resp d k w (transportLeaf-id (lt Z))
    (run F (⊒-refl w) o o′ k
      (leafRel-resp d k w (≈ˡ-sym (transportLeaf-id (ls Z))) r))

LeafToF-↑ : ∀ {d} {Φs Φt : Corr Δ Δ′} {w w′} {ls lt : Leaves w Δ}
  → LeafToF d Φs Φt w ls lt → (e : w′ ⊒ w)
  → LeafToF d Φs Φt w′ (ls ⇑ˡ e) (lt ⇑ˡ e)
LeafToF-↑ {d = d} {ls = ls} {lt} F e = ltf λ {w″} e′ {Z} o o′ k r →
  leafRel-resp d k w″
    (≈ˡ-sym (transportLeaf-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) (lt Z)))
    (run F (⊒-trans e′ e) o o′ k
      (leafRel-resp d k w″
        (transportLeaf-∘ (ρL e′) (ρL e) (ρR e′) (ρR e) (ls Z)) r))

LeafToF-only : ∀ {d} {Φs Φt : Corr Δ Δ′} {w} {ls lt : Leaves w Δ}
  → LeafToF d Φs Φt w ls lt → (l : Leaf (ΔL w) (ΔR w))
  → LeafToF d (only Φs) (only Φt) w (l •ˡ ls) (l •ˡ lt)
LeafToF-only {d = d} {Φs} {Φt} {w} {ls} {lt} F l = ltf go
  where
  go : ∀ {w′} (e : w′ ⊒ w)
    → LeafTo d (only Φs) (only Φt) w′ ((l •ˡ ls) ⇑ˡ e) ((l •ˡ lt) ⇑ˡ e)
  go e only-here only-here k r = r
  go e (only-only o) (only-only o′) k r = run F e o o′ k r

LeafToF-dead : ∀ {d} {Φs Φt : Corr Δ Δ′} {w} {ls lt : Leaves w Δ}
  → LeafToF d Φs Φt w ls lt → (l : Leaf (ΔL w) (ΔR w))
  → LeafToF d (dead Φs) (dead Φt) w (l •ˡ ls) (l •ˡ lt)
LeafToF-dead {d = d} {Φs} {Φt} {w} {ls} {lt} F l = ltf go
  where
  go : ∀ {w′} (e : w′ ⊒ w)
    → LeafTo d (dead Φs) (dead Φt) w′ ((l •ˡ ls) ⇑ˡ e) ((l •ˡ lt) ⇑ˡ e)
  go e (only-dead o) (only-dead o′) k r = run F e o o′ k r

------------------------------------------------------------------------
-- The ground a body predicts depends on the shape only
------------------------------------------------------------------------

injOfTr : ∀ {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★)
  → ∀ {Θ} {V : Term Θ} → injOf p V → injOf r V
injOfTr ★⊑★ ★⊑★ i = i
injOfTr ι⊑★ ι⊑★ i = i
injOfTr (X⊑★ o) (X⊑★ o′) i = i
injOfTr (⇒⊑★ p q) (⇒⊑★ p′ q′) i = i
injOfTr (∀⊑ a z p) (∀⊑ a′ z′ p′) i = injOfTr p p′ i
injOfTr ∀★⊑★ ∀★⊑★ i = i
injOfTr (∀⊑★ ns p) (∀⊑★ ns′ p′) i = i
injOfTr bot⊑★ bot⊑★ i = i
injOfTr (∀⊑ a () p) ∀★⊑★ i
injOfTr (∀⊑ a z p) (∀⊑★ ns p′) i = ⊥-elim (deadZ p′ z)
injOfTr (∀⊑ () z p) bot⊑★ i
injOfTr ∀★⊑★ (∀⊑ a () p′) i
injOfTr ∀★⊑★ (∀⊑★ () p′) i
injOfTr (∀⊑★ ns p) (∀⊑ a z p′) i = ⊥-elim (deadZ p z)
injOfTr (∀⊑★ () p) ∀★⊑★ i
injOfTr (∀⊑★ ns (X⊑★ ())) bot⊑★ i
injOfTr bot⊑★ (∀⊑ () z p′) i
injOfTr bot⊑★ (∀⊑★ ns (X⊑★ ())) i

------------------------------------------------------------------------
-- The transfer
------------------------------------------------------------------------

mutual
  tr𝒱 : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱 d n p w (interp L R ls) Vl Vr
    → 𝒱 d n r w (interp L R lt) Vl Vr
  tr𝒱 ≺ n ★⊑★ ★⊑★ w F B a = a
  tr𝒱 ≻ n ★⊑★ ★⊑★ w F B a = trG n ★⊑★ ★⊑★ w F B a
  tr𝒱 ≺ n ι⊑★ ι⊑★ w F B a = a
  tr𝒱 ≻ n ι⊑★ ι⊑★ w F B a = trG n ι⊑★ ι⊑★ w F B a
  tr𝒱 ≺ n (X⊑★ o) (X⊑★ o′) w F B a = now F o o′ n a
  tr𝒱 ≻ n (X⊑★ o) (X⊑★ o′) w F B a = now F o o′ n a
  tr𝒱 ≺ n (⇒⊑★ p q) (⇒⊑★ p′ q′) w F B a =
    trFunStar ≺ n p q p′ q′ w F B a
  tr𝒱 ≻ n (⇒⊑★ p q) (⇒⊑★ p′ q′) w F B a =
    trG n (⇒⊑★ p q) (⇒⊑★ p′ q′) w F B a
  tr𝒱 ≺ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B (i , a) =
    injOfTr p p′ i , trAllOnly ≺ n p p′ w F B a
  tr𝒱 ≻ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a =
    trG n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a
  tr𝒱 ≺ n ∀★⊑★ ∀★⊑★ w F B a = a
  tr𝒱 ≻ n ∀★⊑★ ∀★⊑★ w F B a = trG n ∀★⊑★ ∀★⊑★ w F B a
  tr𝒱 ≺ n (∀⊑★ ns p) (∀⊑★ ns′ p′) w F B a =
    trAllDeadStar ≺ n p p′ w F B a
  tr𝒱 ≻ n (∀⊑★ ns p) (∀⊑★ ns′ p′) w F B a =
    trG n (∀⊑★ ns p) (∀⊑★ ns′ p′) w F B a
  tr𝒱 ≺ n bot⊑★ r w F B ()
  tr𝒱 ≻ n bot⊑★ r w F B ()
  tr𝒱 d n (∀⊑ a₁ () p) ∀★⊑★ w F B a
  tr𝒱 d n (∀⊑ a₁ z p) (∀⊑★ ns p′) w F B a = ⊥-elim (deadZ p′ z)
  tr𝒱 d n (∀⊑ () z p) bot⊑★ w F B a
  tr𝒱 d n ∀★⊑★ (∀⊑ a₁ () p′) w F B a
  tr𝒱 d n ∀★⊑★ (∀⊑★ () p′) w F B a
  tr𝒱 d n (∀⊑★ ns p) (∀⊑ a₁ z p′) w F B a = ⊥-elim (deadZ p z)
  tr𝒱 d n (∀⊑★ () p) ∀★⊑★ w F B a
  tr𝒱 d n (∀⊑★ ns (X⊑★ ())) bot⊑★ w F B a

  tr𝒱≤ : ∀ d {n′ n} (le : n′ ≤′ n) {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱≤ d le p w (interp L R ls) Vl Vr
    → 𝒱≤ d le r w (interp L R lt) Vl Vr
  tr𝒱≤ d {n′} ≤′-refl p r w F B a = tr𝒱 d n′ p r w F B a
  tr𝒱≤ d (≤′-step le) p r w F B a = tr𝒱≤ d le p r w F B a

  trG : ∀ n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF ≻ Φs Φt w ls lt → LeafToF ≻ Φt Φs w lt ls
    → ∀ {Vl Vr} → G n p w (interp L R ls) Vl Vr
    → G n r w (interp L R lt) Vl Vr
  trG zero p r w F B a = tt
  trG (suc k) ★⊑★ ★⊑★ w F B a = a
  trG (suc k) ι⊑★ ι⊑★ w F B a = a
  trG (suc k) (X⊑★ o) (X⊑★ o′) w F B a = now F o o′ (suc k) a
  trG (suc k) (⇒⊑★ p q) (⇒⊑★ p′ q′) w F B a =
    trFunStar ≻ k p q p′ q′ w F B a
  trG (suc k) (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B (i , a) =
    injOfTr p p′ i , trAllOnlyG ≻ (suc k) p p′ w F B a
  trG (suc k) ∀★⊑★ ∀★⊑★ w F B a = a
  trG (suc k) (∀⊑★ ns p) (∀⊑★ ns′ p′) w F B a =
    trAllDeadStar ≻ k p p′ w F B a
  trG (suc k) bot⊑★ r w F B ()
  trG (suc k) (∀⊑ a₁ () p) ∀★⊑★ w F B a
  trG (suc k) (∀⊑ a₁ z p) (∀⊑★ ns p′) w F B a = ⊥-elim (deadZ p′ z)
  trG (suc k) (∀⊑ () z p) bot⊑★ w F B a
  trG (suc k) ∀★⊑★ (∀⊑ a₁ () p′) w F B a
  trG (suc k) ∀★⊑★ (∀⊑★ () p′) w F B a
  trG (suc k) (∀⊑★ ns p) (∀⊑ a₁ z p′) w F B a = ⊥-elim (deadZ p z)
  trG (suc k) (∀⊑★ () p) ∀★⊑★ w F B a
  trG (suc k) (∀⊑★ ns (X⊑★ ())) bot⊑★ w F B a

  trGᵇ : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → Gᵇ d n p w (interp L R ls) Vl Vr
    → Gᵇ d n r w (interp L R lt) Vl Vr
  trGᵇ d zero p r w F B a = tt
  trGᵇ d (suc k) (⇒⊑★ p q) (⇒⊑★ p′ q′) w F B a =
    trFunStar d k p q p′ q′ w F B a
  trGᵇ d (suc k) (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B (i , a) =
    injOfTr p p′ i , trAllOnlyG d (suc k) p p′ w F B a
  trGᵇ ≺ (suc k) ∀★⊑★ ∀★⊑★ w F B a = a
  trGᵇ ≻ (suc k) ∀★⊑★ ∀★⊑★ w F B a = a
  trGᵇ d (suc k) (∀⊑★ ns p) (∀⊑★ ns′ p′) w F B a =
    trAllDeadStar d k p p′ w F B a
  trGᵇ d (suc k) ★⊑★ ★⊑★ w F B ()
  trGᵇ d (suc k) ι⊑★ ι⊑★ w F B ()
  trGᵇ d (suc k) (X⊑★ o) (X⊑★ o′) w F B ()
  trGᵇ d (suc k) bot⊑★ r w F B ()
  trGᵇ d (suc k) (∀⊑ a₁ () p) ∀★⊑★ w F B a
  trGᵇ d (suc k) (∀⊑ a₁ z p) (∀⊑★ ns p′) w F B a = ⊥-elim (deadZ p′ z)
  trGᵇ d (suc k) (∀⊑ () z p) bot⊑★ w F B a
  trGᵇ d (suc k) ∀★⊑★ (∀⊑ a₁ () p′) w F B a
  trGᵇ d (suc k) ∀★⊑★ (∀⊑★ () p′) w F B a
  trGᵇ d (suc k) (∀⊑★ ns p) (∀⊑ a₁ z p′) w F B a = ⊥-elim (deadZ p z)
  trGᵇ d (suc k) (∀⊑★ () p) ∀★⊑★ w F B a
  trGᵇ d (suc k) (∀⊑★ ns (X⊑★ ())) bot⊑★ w F B a

  trGᵇ≤ : ∀ d {m n} (le : m ≤′ n) {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★) (r : Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → Gᵇ≤ d le p w (interp L R ls) Vl Vr
    → Gᵇ≤ d le r w (interp L R lt) Vl Vr
  trGᵇ≤ d {m} ≤′-refl p r w F B a = trGᵇ d m p r w F B a
  trGᵇ≤ d (≤′-step le) p r w F B a = trGᵇ≤ d le p r w F B a

  trFunRel : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A B}
      (p : Φs ⊢ A ⊑ ★) (q : Φs ⊢ B ⊑ ★) (p′ : Φt ⊢ A ⊑ ★)
      (q′ : Φt ⊢ B ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → funRel d n p q w (interp L R ls) Vl Vr
    → funRel d n p′ q′ w (interp L R lt) Vl Vr
  trFunRel d n p q p′ q′ w F B a e le Wl Wr vl vr arg t =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        tr𝒱≤ d (≤′-trans le′ le) q q′ w″
          (LeafToF-↑ (LeafToF-↑ F e) e′) (LeafToF-↑ (LeafToF-↑ B e) e′))
      (a e le Wl Wr vl vr
        (tr𝒱≤ d le p′ p _ (LeafToF-↑ B e) (LeafToF-↑ F e) arg) t)

  trFunStar : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A B}
      (p : Φs ⊢ A ⊑ ★) (q : Φs ⊢ B ⊑ ★) (p′ : Φt ⊢ A ⊑ ★)
      (q′ : Φt ⊢ B ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → funStar d n p q w (interp L R ls) Vl Vr
    → funStar d n p′ q′ w (interp L R lt) Vl Vr
  trFunStar d n p q p′ q′ w F B {Vr = ` x} ()
  trFunStar d n p q p′ q′ w F B {Vr = ƛ M} ()
  trFunStar d n p q p′ q′ w F B {Vr = L · M} ()
  trFunStar d n p q p′ q′ w F B {Vr = Λ M} ()
  trFunStar d n p q p′ q′ w F B {Vr = L ⦂∀ C [ T ]} ()
  trFunStar d n p q p′ q′ w F B {Vr = $ κ} ()
  trFunStar d n p q p′ q′ w F B {Vr = L ⊕[ op ] M} ()
  trFunStar d n p q p′ q′ w F B {Vr = Wr ⟨ c ⟩} (i , a) =
    i , trFunRel d n p q p′ q′ w F B a
  trFunStar d n p q p′ q′ w F B {Vr = M ↑ c} ()
  trFunStar d n p q p′ q′ w F B {Vr = M ↓ c} ()
  trFunStar d n p q p′ q′ w F B {Vr = blame} ()

  trAllOnly : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : only Φs ⊢ A ⊑ ★) (r : only Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allOnly d n p w (interp L R ls) Vl Vr
    → allOnly d n r w (interp L R lt) Vl Vr
  trAllOnly d n p r w F B a e le c oc =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        tr𝒱≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ B e) _) e′))
      (a e le c oc)

  trAllOnlyG : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : only Φs ⊢ A ⊑ ★) (r : only Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allOnlyG d n p w (interp L R ls) Vl Vr
    → allOnlyG d n r w (interp L R lt) Vl Vr
  trAllOnlyG d zero p r w F B a = tt
  trAllOnlyG d (suc k) p r w F B a e le c oc =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        trGᵇ≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ B e) _) e′))
      (a e le c oc)

  trAllDead : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : dead Φs ⊢ A ⊑ ★) (r : dead Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allDead d n p w (interp L R ls) Vl Vr
    → allDead d n r w (interp L R lt) Vl Vr
  trAllDead d n p r w F B a e le c wf T₀ eqT =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        tr𝒱≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-dead (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-dead (LeafToF-↑ B e) _) e′))
      (a e le c wf T₀ eqT)

  trAllDeadStar : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : dead Φs ⊢ A ⊑ ★) (r : dead Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allDeadStar d n p w (interp L R ls) Vl Vr
    → allDeadStar d n r w (interp L R lt) Vl Vr
  trAllDeadStar d n p r w F B {Vr = ` x} ()
  trAllDeadStar d n p r w F B {Vr = ƛ M} ()
  trAllDeadStar d n p r w F B {Vr = L · M} ()
  trAllDeadStar d n p r w F B {Vr = Λ M} ()
  trAllDeadStar d n p r w F B {Vr = L ⦂∀ C [ T ]} ()
  trAllDeadStar d n p r w F B {Vr = $ κ} ()
  trAllDeadStar d n p r w F B {Vr = L ⊕[ op ] M} ()
  trAllDeadStar d n p r w F B {Vr = Wr ⟨ c ⟩} (i , a) =
    i , trAllDead d n p r w F B a
  trAllDeadStar d n p r w F B {Vr = M ↑ c} ()
  trAllDeadStar d n p r w F B {Vr = M ↓ c} ()
  trAllDeadStar d n p r w F B {Vr = blame} ()

------------------------------------------------------------------------
-- The transfer at the grounds `★ ⇒ ★` and `∀★`
------------------------------------------------------------------------

LeafToF-pair : ∀ {d} {Φs Φt : Corr Δ Δ′} {w} {ls lt : Leaves w Δ}
  → LeafToF d Φs Φt w ls lt → (l : Leaf (ΔL w) (ΔR w))
  → LeafToF d (pair Φs) (pair Φt) w (l •ˡ ls) (l •ˡ lt)
LeafToF-pair {d = d} {Φs} {Φt} {w} {ls} {lt} F l = ltf go
  where
  go : ∀ {w′} (e : w′ ⊒ w)
    → LeafTo d (pair Φs) (pair Φt) w′ ((l •ˡ ls) ⇑ˡ e) ((l •ˡ lt) ⇑ˡ e)
  go e (only-pair o) (only-pair o′) k r = run F e o o′ k r

-- a paired variable does not occur below `★`
pairNot★ : ∀ {Φ : Corr Δ Δ′} {A} → pair Φ ⊢ A ⊑ ★ → zero ∈ᵗ A → ⊥
pairNot★ q z with only★ q z
pairNot★ q z | ()

mutual
  trF : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★ ⇒ ★) (r : Φt ⊢ A ⊑ ★ ⇒ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱 d n p w (interp L R ls) Vl Vr
    → 𝒱 d n r w (interp L R lt) Vl Vr
  trF ≺ n (⇒⊑⇒ p q) (⇒⊑⇒ p′ q′) w F B a = trFunRel ≺ n p q p′ q′ w F B a
  trF ≻ n (⇒⊑⇒ p q) (⇒⊑⇒ p′ q′) w F B a = trFunRel ≻ n p q p′ q′ w F B a
  trF ≺ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a =
    trAllOnlyF ≺ n p p′ w F B a
  trF ≻ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a =
    trAllOnlyF ≻ n p p′ w F B a

  trF≤ : ∀ d {n′ n} (le : n′ ≤′ n) {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ ★ ⇒ ★) (r : Φt ⊢ A ⊑ ★ ⇒ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱≤ d le p w (interp L R ls) Vl Vr
    → 𝒱≤ d le r w (interp L R lt) Vl Vr
  trF≤ d {n′} ≤′-refl p r w F B a = trF d n′ p r w F B a
  trF≤ d (≤′-step le) p r w F B a = trF≤ d le p r w F B a

  trAllOnlyF : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : only Φs ⊢ A ⊑ ★ ⇒ ★) (r : only Φt ⊢ A ⊑ ★ ⇒ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allOnly d n p w (interp L R ls) Vl Vr
    → allOnly d n r w (interp L R lt) Vl Vr
  trAllOnlyF d n p r w F B a e le c oc =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        trF≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ B e) _) e′))
      (a e le c oc)

mutual
  trA : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ `∀ ★) (r : Φt ⊢ A ⊑ `∀ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱 d n p w (interp L R ls) Vl Vr
    → 𝒱 d n r w (interp L R lt) Vl Vr
  trA ≺ n (∀⊑∀ q) (∀⊑∀ q′) w F B a = trAllPair ≺ n q q′ w F B a
  trA ≻ n (∀⊑∀ q) (∀⊑∀ q′) w F B a = trAllPair ≻ n q q′ w F B a
  trA ≺ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a =
    trAllOnlyA ≺ n p p′ w F B a
  trA ≻ n (∀⊑ a₁ z p) (∀⊑ a₁′ z′ p′) w F B a =
    trAllOnlyA ≻ n p p′ w F B a
  trA ≺ n bot-elim bot-elim w F B ()
  trA ≻ n bot-elim bot-elim w F B ()
  trA d n (∀⊑∀ q) (∀⊑ a₁′ z′ p′) w F B a = ⊥-elim (pairNot★ q z′)
  trA d n (∀⊑ a₁ z p) (∀⊑∀ q′) w F B a = ⊥-elim (pairNot★ q′ z)
  trA d n (∀⊑∀ (X⊑★ ())) bot-elim w F B a
  trA d n (∀⊑ () z p) bot-elim w F B a
  trA d n bot-elim (∀⊑∀ (X⊑★ ())) w F B a
  trA d n bot-elim (∀⊑ () z′ p′) w F B a

  trA≤ : ∀ d {n′ n} (le : n′ ≤′ n) {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : Φs ⊢ A ⊑ `∀ ★) (r : Φt ⊢ A ⊑ `∀ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → 𝒱≤ d le p w (interp L R ls) Vl Vr
    → 𝒱≤ d le r w (interp L R lt) Vl Vr
  trA≤ d {n′} ≤′-refl p r w F B a = trA d n′ p r w F B a
  trA≤ d (≤′-step le) p r w F B a = trA≤ d le p r w F B a

  trAllOnlyA : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : only Φs ⊢ A ⊑ `∀ ★) (r : only Φt ⊢ A ⊑ `∀ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allOnly d n p w (interp L R ls) Vl Vr
    → allOnly d n r w (interp L R lt) Vl Vr
  trAllOnlyA d n p r w F B a e le c oc =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        trA≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-only (LeafToF-↑ B e) _) e′))
      (a e le c oc)

  trAllPair : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A}
      (p : pair Φs ⊢ A ⊑ ★) (r : pair Φt ⊢ A ⊑ ★) w
      {L : Δ ⇒ˢ ΔL w} {R : Δ′ ⇒ˢ ΔR w} {ls lt : Leaves w Δ}
    → LeafToF d Φs Φt w ls lt → LeafToF d Φt Φs w lt ls
    → ∀ {Vl Vr} → allPair d n p w (interp L R ls) Vl Vr
    → allPair d n r w (interp L R lt) Vl Vr
  trAllPair d n p r w F B a e le c wf T₀ eqT B₀ eqB =
    ℰᵍ-map d _ _
      (λ le′ w″ e′ V V′ →
        tr𝒱≤ d (≤′-trans le′ le) p r w″
          (LeafToF-↑ (LeafToF-pair (LeafToF-↑ F e) _) e′)
          (LeafToF-↑ (LeafToF-pair (LeafToF-↑ B e) _) e′))
      (a e le c wf T₀ eqT B₀ eqB)

------------------------------------------------------------------------
-- From the hypotheses
------------------------------------------------------------------------

-- the base case `selfOR`, both ways, in every future
fwdF : ∀ d {Δ Δ′} {Φs Φt : Corr Δ Δ′} {w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′} (h : CastHypR Φs Φt d w δ ν′)
  → LeafToF d Φs Φt w (ls h) (leaf δ)
fwdF ≺ h = ltf λ e o o′ k r →
  VarIR.selfOR (varR h e {νR′ = renameEnv∼ (ρS e) (νR h)}
    (renameEnv∼-preserves (ρS e) (νR h))) o o′ k r
fwdF ≻ h = ltf λ e o o′ k r →
  VarIR.selfOR (varR h e {νR′ = renameEnv∼ (ρS e) (νR h)}
    (renameEnv∼-preserves (ρS e) (νR h))) o o′ k r

bwdF : ∀ d {Δ Δ′} {Φs Φt : Corr Δ Δ′} {w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′} (h : CastHypR Φs Φt d w δ ν′)
  → LeafToF d Φt Φs w (leaf δ) (ls h)
bwdF ≺ h = ltf λ e o o′ k r →
  VarIR.selfOR (varRF h e {νR′ = renameEnv∼ (ρS e) (νR h)}
    (renameEnv∼-preserves (ρS e) (νR h))) o o′ k r
bwdF ≻ h = ltf λ e o o′ k r →
  VarIR.selfOR (varRF h e {νR′ = renameEnv∼ (ρS e) (νR h)}
    (renameEnv∼-preserves (ρS e) (νR h))) o o′ k r

-- the source's value relation gives the target's, at A ⊑ ★
trR : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ ★)
    (r : Φt ⊢ A ⊑ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′}
    (h : CastHypR Φs Φt d w δ ν′)
  → ∀ {Vl Vr} → 𝒱 d n p w (srcIR h) Vl Vr → 𝒱 d n r w δ Vl Vr
trR d n p r w h = tr𝒱 d n p r w (fwdF d h) (bwdF d h)

-- the same at A ⊑ ★ ⇒ ★ and at A ⊑ ∀★
trRF : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ ★ ⇒ ★)
    (r : Φt ⊢ A ⊑ ★ ⇒ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′}
    (h : CastHypR Φs Φt d w δ ν′)
  → ∀ {Vl Vr} → 𝒱 d n p w (srcIR h) Vl Vr → 𝒱 d n r w δ Vl Vr
trRF d n p r w h = trF d n p r w (fwdF d h) (bwdF d h)

trRA : ∀ d n {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A} (p : Φs ⊢ A ⊑ `∀ ★)
    (r : Φt ⊢ A ⊑ `∀ ★) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν′}
    (h : CastHypR Φs Φt d w δ ν′)
  → ∀ {Vl Vr} → 𝒱 d n p w (srcIR h) Vl Vr → 𝒱 d n r w δ Vl Vr
trRA d n p r w h = trA d n p r w (fwdF d h) (bwdF d h)

------------------------------------------------------------------------
-- A right `id ★` alone
------------------------------------------------------------------------

caseIdStarR : ∀ {Δ′} {ν′ : Env∼ Δ′} → CastCaseR (id {μ = ν′} ★)
caseIdStarR d n p r w h pC pA vl vr (t , a) =
  ℰ-stepR? d n r w (good h) (step (β-id vr)) vl vr (trR d n p r w h a)
