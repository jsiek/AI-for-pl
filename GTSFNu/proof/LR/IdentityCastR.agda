module proof.LR.IdentityCastR where

-- File Charter:
--   * The right identity-cast lemma (notes/logrel-dgg.md, "Left `∀ᶜ`
--     against right `∀ᶜ`"): a right value cast by `refl∼` of a store
--     preimage T₀ of the right type of the precision at hand stays
--     related to the same left value (`identityCastR`).  The mirror of
--     `proof.LR.IdentityCast`, whose helpers it reuses.
--   * `refl∼ T₀` is an identity step or inert.  The lemma at values
--     (`idVR`) is the inert case: the right proxy is related at the same
--     stage, because the proxy's extra steps are taken only when it is
--     used.  In `≺` they are free; in `≻` each is counted, and the
--     relation is downward closed (`ℰ-stepR≤`), unlike dropping a proxy
--     (`proof.LR.DropId`).
--   * An inert right identity cast needs a function or `∀` right type.
--     So the clauses into `★` (all of `G`), the base types and the
--     left-only variables are vacuous; the left-only clause into a
--     non-`★` type maps its body, the pair clause instantiates the
--     proxy by `β-∀`, and a function proxy applies by `β-⇒`.
--   * Variables: only paired ones matter, through a hypothesis on the
--     interpretation indexed by the correspondence (`IdIR`).  A
--     well-formed descriptor's paired variables have store variables as
--     right types (`WFDesc`), so its entries satisfy it vacuously.  The
--     pair clauses' leaves satisfy it by the lemma below their stage
--     (`leafBelowS-closedR`), because they quantify over well-formed
--     descriptors.
--   * `selfPairW`: the base case at the new paired variable of the cast
--     lemma's `∀ᶜ`/`∀ᶜ` row (`proof.LR.CaseAll`, `SelfPair`), with the
--     clause's descriptor well formed.  Without `WFS cd` the statement
--     is false; see the comment above `SelfPairW`.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s; _≤′_;
  ≤′-refl; _≤?_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤⇒≤′; ≤′⇒≤;
  n≤1+n)
open import Data.Product using (Σ-syntax; _,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; _[_]⇝; ♯-⌈⌉)
open import proof.Coercion using (⌈⌉-[])
open import CastTerms using (Term; Value; _⟨_⟩; _·_; _⦂∀_[_]; renameᵗᵐ;
  Inert; ⊢⟨⟩)
import CastTerms as CT
open import Reduction using (_—→_; β-id; β-⇒; β-∀)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.TypeInTermSubst using (toRename-id-eq;
  renameᵗᵐ-preserves-Value)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; rightTy-rename;
  WFDesc-rename)
open import proof.LR.InterpProps
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extPairI;
  GoodI-extOnlyI; good-envI; leafBelowS-good; onlyLeafS-good; 𝒱<→𝒱;
  𝒱→𝒱<; 𝒱-down; funRel-mono; funRel-down; CohE-ty; 𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂; ℰ-stepR)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step;
  app-core)
open import proof.LR.CastLemma using (CastRel; ℰ-down)
open import proof.LR.IdentityCast using (reflShape; ren-refl; refl-open;
  open-•; toℰ; fromℰ; ≤-split; descV; IdLeaf-transport;
  leafBelowS-closed)

private
  variable
    Δ Δ′ ΘL ΘR : TyCtx

------------------------------------------------------------------------
-- Store preimages of right types
------------------------------------------------------------------------

-- the interpretation's right types, in a future
δr↑ : ∀ {w w′ : World} (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e : w′ ⊒ w)
    (A : Ty Δ′)
  → substᵗ (δr (δ ↑ᴵ e)) A ≡ renameᵗ (toRenameᵗ (ρR e)) (substᵗ (δr δ) A)
δr↑ δ e A = sym (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) A)

-- a store preimage, in a future
pre↑ : ∀ {w w′ : World} (e : w′ ⊒ w) {T : Ty (ΔR w)} (T₀ : Ty (storeR w))
  → T ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → renameᵗ (toRenameᵗ (ρR e)) T
    ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (renameᵗ (toRenameᵗ (ρS e)) T₀)
pre↑ {w} {w′} e T₀ refl =
  CohE-ty {ι = ιʷ w} {ι′ = ιʷ w′} {σS = ρS e} {σR = ρR e} (coh e) T₀

-- both, at a right type of the interpretation
preI↑ : ∀ {w w′ : World} (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (e : w′ ⊒ w)
    (A : Ty Δ′) (T₀ : Ty (storeR w))
  → substᵗ (δr δ) A ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → substᵗ (δr (δ ↑ᴵ e)) A
    ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (renameᵗ (toRenameᵗ (ρS e)) T₀)
preI↑ δ e A T₀ eq = trans (δr↑ δ e A) (pre↑ e T₀ eq)

-- no inert identity cast at a preimage of `★`, a base type or a variable
noInert★ : ∀ {Θ Θ′} {ρ : Θ ⇒ʳ Θ′} {μ : Env∼ Θ} (T : Ty Θ)
  → ★ ≡ renameᵗ ρ T → Inert ⌈ refl∼ {μ = μ} T ⌉ → ⊥
noInert★ (＇ X) eq ()
noInert★ (‵ ι) eq ()
noInert★ ★ eq ()
noInert★ (A ⇒ B) () i
noInert★ (`∀ A) () i

noInertι : ∀ {Θ Θ′} {ρ : Θ ⇒ʳ Θ′} {μ : Env∼ Θ} {ι} (T : Ty Θ)
  → ‵ ι ≡ renameᵗ ρ T → Inert ⌈ refl∼ {μ = μ} T ⌉ → ⊥
noInertι (＇ X) eq ()
noInertι (‵ ι) eq ()
noInertι ★ eq ()
noInertι (A ⇒ B) () i
noInertι (`∀ A) () i

noInertVar : ∀ {Θ Θ′} {ρ : Θ ⇒ʳ Θ′} {μ : Env∼ Θ} {Y} (T : Ty Θ)
  → ＇ Y ≡ renameᵗ ρ T → Inert ⌈ refl∼ {μ = μ} T ⌉ → ⊥
noInertVar (＇ X) eq ()
noInertVar (‵ ι) eq ()
noInertVar ★ eq ()
noInertVar (A ⇒ B) () i
noInertVar (`∀ A) () i

⇒-inj₁ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → A ≡ A′
⇒-inj₁ refl = refl

⇒-inj₂ : ∀ {Θ} {A A′ B B′ : Ty Θ} → A ⇒ B ≡ A′ ⇒ B′ → B ≡ B′
⇒-inj₂ refl = refl

∀-inj : ∀ {Θ} {C C′ : Ty (suc Θ)} → `∀ C ≡ `∀ C′ → C ≡ C′
∀-inj refl = refl

-- a typed right value cast by the identity at its store type
typedCast : ∀ {w : World} {T : Ty (ΔR w)} {W} (μ : Env∼ (storeR w))
    (T₀ : Ty (storeR w))
  → Typedᴿ w T W → T ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → Typedᴿ w T (W ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
typedCast {w} {W = W} μ T₀ (typedᴿ P eqP t) eq =
  typedᴿ T₀ eq
    (⊢⟨⟩ (subst (λ A → CT.⟨ storeR w , ΣR w , [] ⟩ CT.⊢ W ⦂ A)
      (renameᵗ-injective (toRenameᵗ-injective (ιʷ w)) (trans (sym eqP) eq))
      t)
      ⌈ refl∼ T₀ ⌉ (♯-⌈⌉ (refl∼ T₀) refl))

-- the body of a renamed `∀`, opened
ren-open : ∀ {Θ Θ′} (ι : Θ ↪ᵗ Θ′) (B₀ : Ty (suc Θ)) (T : Ty Θ)
  → (renameᵗ (toRenameᵗ (keep ι)) B₀) [ renameᵗ (toRenameᵗ ι) T ]ᵗ
    ≡ renameᵗ (toRenameᵗ ι) (B₀ [ T ]ᵗ)
ren-open ι B₀ T =
  trans (substᵗ-rename (singleSubᵗ (renameᵗ (toRenameᵗ ι) T))
          (toRenameᵗ (keep ι)) B₀)
    (trans (substᵗ-cong B₀ pw)
      (sym (renameᵗ-subst (toRenameᵗ ι) (singleSubᵗ T) B₀)))
  where
  pw : ∀ X → singleSubᵗ (renameᵗ (toRenameᵗ ι) T) (toRenameᵗ (keep ι) X)
    ≡ renameᵗ (toRenameᵗ ι) (singleSubᵗ T X)
  pw zero = refl
  pw (suc X) = refl

keep-ext : ∀ {Θ Θ′} (ι : Θ ↪ᵗ Θ′) X
  → toRenameᵗ (keep ι) X ≡ extᵗ (toRenameᵗ ι) X
keep-ext ι zero = refl
keep-ext ι (suc X) = refl

-- one right step, then any stage up to n
ℰ-stepR≤ : ∀ d n {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Mr Mr′}
  → Mr —→ Mr′ → (∀ {s} → s ≤ n → ℰ d s p w δ Ml Mr′)
  → ℰ d n p w δ Ml Mr
ℰ-stepR≤ ≺ n p w sr k = ℰ-stepR ≺ n p w sr (k ≤-refl)
ℰ-stepR≤ ≻ zero p w sr k = ℰ-zero ≻ p w
ℰ-stepR≤ ≻ (suc n) p w sr k = ℰ-stepR ≻ n p w sr (k (n≤1+n n))

------------------------------------------------------------------------
-- Leaves closed under right identity casts
------------------------------------------------------------------------

-- the right identity cast at a store preimage of T keeps values related
-- by the leaf, when it is inert
IdLeafR : Dir → (w : World) → Leaf (ΔL w) (ΔR w) → Ty (ΔR w) → Set
IdLeafR d w l T = ∀ k {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → T ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → Inert ⌈ refl∼ {μ = μ} T₀ ⌉ → leafRel d k w l Vl Vr
  → leafRel d k w l Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)

-- every paired variable of the interpretation, in every future
IdIR : ∀ {Δ Δ′} → Corr Δ Δ′ → Dir → (w : World)
  → Interp Δ Δ′ (ΔL w) (ΔR w) → Set
IdIR Φ d w δ = ∀ {w′} (e : w′ ⊒ w) {X Y} → Φ ∋ X ↔ Y
  → IdLeafR d w′ (leaf (δ ↑ᴵ e) X) (δr (δ ↑ᴵ e) Y)

-- the same, for a relation read through embeddings
IdΩR : Dir → RelΩ ΘL ΘR → Ty ΘR → Set
IdΩR d R T = ∀ k w τL τR (T₀ : Ty (storeR w))
  → renameᵗ (toRenameᵗ τR) T ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {μ : Env∼ (storeR w)} {V V′} → Value V → Value V′
  → Inert ⌈ refl∼ {μ = μ} T₀ ⌉ → R k w τL τR V V′
  → R k w τL τR V (V′ ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)

IdLeafR-resp : ∀ d {w} {l l′ : Leaf (ΔL w) (ΔR w)} {T T′}
  → T ≡ T′ → l ≈ˡ l′ → IdLeafR d w l T → IdLeafR d w l′ T′
IdLeafR-resp d {w} refl h c k {μ} T₀ eq vl vr i r =
  leafRel-resp d k w h
    (c k {μ = μ} T₀ eq vl vr i (leafRel-resp d k w (≈ˡ-sym h) r))

IdIR-now : ∀ {Φ : Corr Δ Δ′} d {w} (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → IdIR Φ d w δ → ∀ {X Y} → Φ ∋ X ↔ Y
  → IdLeafR d w (leaf δ X) (δr δ Y)
IdIR-now d {w} δ h {X} {Y} x =
  IdLeafR-resp d (δr≡ (↑ᴵ-refl {w = w} δ) Y)
    (leaf≈ (↑ᴵ-refl {w = w} δ) X) (h (⊒-refl w) x)

IdIR-↑ : ∀ {Φ : Corr Δ Δ′} d {w w′} (δ : Interp Δ Δ′ (ΔL w) (ΔR w))
  → IdIR Φ d w δ → (e : w′ ⊒ w) → IdIR Φ d w′ (δ ↑ᴵ e)
IdIR-↑ d δ h e e′ {X} {Y} x =
  IdLeafR-resp d (δr≡ (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) Y)
    (leaf≈ (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) X) (h (⊒-trans e′ e) x)

-- a semantic leaf, moved to a world
IdLeafR-transport : ∀ d {R : RelΩ ΘL ΘR} {T} → IdΩR d R T
  → ∀ w (σL : ΘL ↪ᵗ ΔL w) (σR : ΘR ↪ᵗ ΔR w)
  → IdLeafR d w (transportLeaf σL σR (sem R)) (renameᵗ (toRenameᵗ σR) T)
IdLeafR-transport d {T = T} hR w σL σR k {μ} T₀ eq vl vr i r =
  hR k w (id↪ᵗ ∘↪ σL) (id↪ᵗ ∘↪ σR) T₀
    (trans (renameᵗ-cong T
      (λ X → trans (toRenameᵗ-∘ id↪ᵗ σR X) (toRename-id-eq _))) eq)
    {μ = μ} vl vr i r

IdIR-pair : ∀ {Φ : Corr Δ Δ′} d {w} {T T′} {R : RelΩ (ΔL w) (ΔR w)}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → IdΩR d R T′ → IdIR Φ d w δ → IdIR (pair Φ) d w (extPairI T T′ (sem R) δ)
IdIR-pair d hR h e ↔-here = IdLeafR-transport d hR _ (ρL e) (ρR e)
IdIR-pair d hR h e (↔-pair x) = h e x

IdIR-only : ∀ {Φ : Corr Δ Δ′} d {w} {T} {l : Leaf (ΔL w) (ΔR w)}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → IdIR Φ d w δ → IdIR (only Φ) d w (extOnlyI T l δ)
IdIR-only d h e (↔-only x) = h e x

-- a well-formed descriptor's paired variables are store variables on the
-- right, whose identity casts are not inert
rsealedVar : ∀ {ΘL ΘR} {en : Entry ΘL ΘR} {T : Ty ΘR} → RSealed en T
  → Σ[ Y ∈ TyVar ΘR ] T ≡ ＇ Y
rsealedVar rsealed = _ , refl

IdIR-envI : ∀ {Φ : Corr Δ Δ′} d {w} (env : Vec (Entry (ΔL w) (ΔR w)) Δ)
    (envR : Vec (Ty (ΔR w)) Δ′)
  → (∀ {Z Y′} → Φ ∋ Z ↔ Y′ → RSealed (lookup env Z) (lookup envR Y′))
  → IdIR Φ d w (envI env envR)
IdIR-envI d env envR ws e {X} {Y} x k T₀ eq vl vr i r
    with rsealedVar (ws x)
IdIR-envI d env envR ws e {X} {Y} x k T₀ eq vl vr i r | Y′ , eqY =
  ⊥-elim (noInertVar T₀
    (trans (sym (cong (renameᵗ (toRenameᵗ (ρR e))) eqY)) eq) i)

------------------------------------------------------------------------
-- The statements, at a stage
------------------------------------------------------------------------

-- the inert case, at values
IdVpR : Dir → ℕ → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} → Φ ⊢ A ⊑ A′ → Set₁
IdVpR d n {Δ} {Δ′} {Φ} {A′ = A′} p =
  ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) A′ ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → Inert ⌈ refl∼ {μ = μ} T₀ ⌉
  → 𝒱 d n p w δ Vl Vr
  → 𝒱 d n p w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)

-- the lemma below a stage
BelowR : Dir → ℕ → Set₁
BelowR d N = ∀ {k} → k < N → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  (p : Φ ⊢ A ⊑ A′) → IdVpR d k p

BelowR-≤ : ∀ d {m n} → m ≤ n → BelowR d n → BelowR d m
BelowR-≤ d m≤n b k<m = b (≤-trans k<m m≤n)

-- the expression form, from the inert case
idER : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) → IdVpR d n p
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) A′ ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr
  → ℰ d n p w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
idER d n p iv w δ g h {μ} T₀ eq {Vl} {Vr} vl vr r
    with reflShape {μ = μ} T₀
idER d n p iv w δ g h {μ} T₀ eq {Vl} {Vr} vl vr r | inj₁ (a , eqa) =
  subst (λ c → ℰ d n p w δ Vl (Vr ⟨ c ⟩)) (sym eqa)
    (ℰ-steps? d n p w g stay (step (β-id vr)) vl vr r)
idER d n p iv w δ g h {μ} T₀ eq {Vl} {Vr} vl vr r | inj₂ i =
  ℰ-value d n p w vl (vr CT.《 i 》) (iv w δ g h {μ = μ} T₀ eq vl vr i r)

------------------------------------------------------------------------
-- Function proxies
------------------------------------------------------------------------

funIdR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
  → (∀ {m} → m ≤ n → IdVpR d m p) → (∀ {m} → m ≤ n → IdVpR d m q)
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₁ T₂ : Ty (storeR w))
  → substᵗ (δr δ) A′ ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₁
  → substᵗ (δr δ) B′ ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₂
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → funRel d n p q w δ Vl Vr
  → funRel d n p q w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} (T₁ ⇒ T₂) ⌉ ⟩)
funIdR d n {A′ = A′} {B′ = B′} p q rp rq w δ g h {μ} T₁ T₂ eq₁ eq₂
    {Vl} {Vr} vl vr f {w′} e {n′} le Wl Wr wl wr a t =
  ℰᵍ-≡ refl
    (sym (cong (_· Wr)
      (ren-refl (ρS e) (renameᵗᵐ (ρS e) Vr) (T₁ ⇒ T₂) refl)))
    (fromℰ d le q w′
      (ℰ-stepR≤ d n′ q w′
        (β-⇒ (renameᵗᵐ-preserves-Value (ρS e) vr) wr)
        (λ {s} s≤ →
          app-core d s p q w′ {δ ↑ᴵ e} {δ ↑ᴵ e}
            (renameᵗᵐ-preserves-Value (ρL e) vl)
            (renameᵗᵐ-preserves-Value (ρS e) vr)
            nothing
            (just (cast ⌈ refl∼ {μ = μ′} T₂′ ⌉))
            (typedCast (flipᵐ μ′) T₁′ t eq₁′)
            (idER d s p (rp (≤-trans s≤ (≤′⇒≤ le))) w′ (δ ↑ᴵ e)
              (GoodI-↑ {δ = δ} g e) (IdIR-↑ d δ h e) T₁′ eq₁′ wl wr
              (𝒱-down d s≤ p w′ (GoodI-↑ {δ = δ} g e)
                (𝒱≤-cast d le ≤′-refl p w′ a)))
            (funRel-down d (≤-trans s≤ (≤′⇒≤ le)) p q w′
              (funRel-mono d n p q e f))
            (λ e″ {k} k≤s {Ql} {Qr} ql qr r →
              ℰᵍ-≡ refl
                (sym (ren-refl (ρS e″) Qr T₂′ refl))
                (idER d k q (rq (≤-trans k≤s (≤-trans s≤ (≤′⇒≤ le))))
                  _ ((δ ↑ᴵ e) ↑ᴵ e″)
                  (GoodI-↑ {δ = δ ↑ᴵ e} (GoodI-↑ {δ = δ} g e) e″)
                  (IdIR-↑ d (δ ↑ᴵ e) (IdIR-↑ d δ h e) e″)
                  (renameᵗ (toRenameᵗ (ρS e″)) T₂′)
                  (preI↑ (δ ↑ᴵ e) e″ B′ T₂′ eq₂′) ql qr r)))))
  where
  μ′ = renameEnv∼ (ρS e) μ
  T₁′ = renameᵗ (toRenameᵗ (ρS e)) T₁
  T₂′ = renameᵗ (toRenameᵗ (ρS e)) T₂
  eq₁′ = preI↑ δ e A′ T₁ eq₁
  eq₂′ = preI↑ δ e B′ T₂ eq₂

-- the function case, at any inert preimage
funCase : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′)
  → (∀ {m} → m ≤ n → IdVpR d m p) → (∀ {m} → m ≤ n → IdVpR d m q)
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) (A′ ⇒ B′) ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr → Inert ⌈ refl∼ {μ = μ} T₀ ⌉
  → funRel d n p q w δ Vl Vr
  → funRel d n p q w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
funCase d n p q rp rq w δ g h (＇ X) eq vl vr () f
funCase d n p q rp rq w δ g h (‵ ι) eq vl vr () f
funCase d n p q rp rq w δ g h ★ eq vl vr () f
funCase d n p q rp rq w δ g h {μ} (T₁ ⇒ T₂) eq vl vr i f =
  funIdR d n p q rp rq w δ g h {μ = μ} T₁ T₂ (⇒-inj₁ eq) (⇒-inj₂ eq)
    vl vr f
funCase d n p q rp rq w δ g h (`∀ T) () vl vr i f

------------------------------------------------------------------------
-- The leaves the pair clauses build
------------------------------------------------------------------------

-- the lemma on a well-formed descriptor's derivation
descIdR : ∀ d k {w} (c : Desc (ΔL w) (ΔR w)) → WFDesc c
  → (∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) → IdVpR d k p)
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → rightTy c ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {V V′} → Value V → Value V′
  → Inert ⌈ refl∼ {μ = μ} T₀ ⌉ → descV d k w c V V′
  → descV d k w c V (V′ ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
descIdR d k {w} (desc p env envR) wf iv {μ} T₀ eq vl vr i r =
  iv p w (envI env envR) (good-envI {env = env} {envR = envR})
    (IdIR-envI d env envR (proj₁ wf)) {μ = μ} T₀ eq vl vr i r

-- left seals around a relation that the right cast keeps
peelSL-right : ∀ {Θ} (Xs : List (TyVar ΘL)) (c : Desc ΘL ΘR)
    {P : Term ΘL → Term Θ → Set} {V′ V′₁ : Term Θ}
  → (∀ {V} → Value V → P V V′ → P V V′₁)
  → ∀ {V} → Value V → peelSL Xs c P V V′ → peelSL Xs c P V V′₁
peelSL-right [] c f v r = f v r
peelSL-right (X ∷ Xs) c f (v CT.《 i 》) (is , r) =
  is , peelSL-right Xs c f v r
peelSL-right (X ∷ Xs) c f (CT.ƛ N) ()
peelSL-right (X ∷ Xs) c f (CT.Λ v) ()
peelSL-right (X ∷ Xs) c f (CT.$ k) ()

leafBelow-idR : ∀ d {n′ n} (le : n′ ≤′ n) (c : Desc ΘL ΘR) → WFDesc c
  → BelowR d n′
  → ∀ k w τL τR (T₀ : Ty (storeR w))
  → renameᵗ (toRenameᵗ τR) (rightTy c) ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {μ : Env∼ (storeR w)} {V V′} → Value V → Value V′
  → Inert ⌈ refl∼ {μ = μ} T₀ ⌉ → leafBelow d le c k w τL τR V V′
  → leafBelow d le c k w τL τR V (V′ ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
leafBelow-idR d {n′} le (desc p env envR) wf bv k w τL τR T₀ eq vl vr i r
    with suc k ≤? n′
leafBelow-idR d {n′} le (desc p env envR) wf bv k w τL τR T₀ eq {μ} vl vr
    i r | yes lt =
  𝒱→𝒱< d lt′ p w
    (descIdR d k {w = w} (renameDesc τL τR (desc p env envR))
      (WFDesc-rename τL τR (desc p env envR) wf) (bv lt) {μ = μ} T₀
      (trans (rightTy-rename τL τR (desc p env envR)) eq)
      vl vr i (𝒱<→𝒱 d lt′ p w r))
  where
  lt′ = ≤′-trans (≤⇒≤′ lt) le
leafBelow-idR d {n′} le (desc p env envR) wf bv k w τL τR T₀ eq vl vr i ()
    | no _

-- a right-wrapped value has a store variable or `★` as its type, whose
-- identity cast is not inert
leafBelowS-idR : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR) → WFS c
  → BelowR d n′ → IdΩR d (leafBelowS d le c) (rightTyS c)
leafBelowS-idR d le (sdesc Xs (rseal Y ∷ Ys) c) wf bv k w τL τR T₀ eq vl vr
    i r = ⊥-elim (noInertVar T₀ eq i)
leafBelowS-idR d le (sdesc Xs (rtag Y ∷ Ys) c) wf bv k w τL τR T₀ eq vl vr
    i r = ⊥-elim (noInert★ T₀ eq i)
leafBelowS-idR d le (sdesc Xs [] c) wf bv k w τL τR T₀ eq {μ} vl vr i r =
  peelSL-right (map (renameVar τL) Xs) (renameDesc τL τR c)
    (λ v r′ → leafBelow-idR d le c wf bv k w τL τR T₀ eq {μ = μ} v vr i r′)
    vl r

------------------------------------------------------------------------
-- `∀` proxies
------------------------------------------------------------------------

-- both instantiate: the right's proxy by `β-∀`, then the body's
-- identity cast
allPairIdR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B)
  → (∀ {m} → m ≤ n → IdVpR d m p) → BelowR d n
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) (`∀ B) ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr → Inert ⌈ refl∼ {μ = μ} T₀ ⌉
  → allPair d n p w δ Vl Vr
  → allPair d n p w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
allPairIdR d n p rp bv w δ g h (＇ X) eq vl vr () f
allPairIdR d n p rp bv w δ g h (‵ ι) eq vl vr () f
allPairIdR d n p rp bv w δ g h ★ eq vl vr () f
allPairIdR d n p rp bv w δ g h (T₁ ⇒ T₂) () vl vr i f
allPairIdR d n {A = A} {B = B} p rp bv w δ g h {μ} (`∀ B₁) eq {Vl} {Vr}
    vl vr i f {w′} e {n′} le c wf T₀ eqT B₀ eqB =
  ℰᵍ-≡ refl
    (sym (cong (λ M → M ⦂∀ B₀ [ T₀ ])
      (ren-refl (ρS e) (renameᵗᵐ (ρS e) Vr) (`∀ B₁) body≡)))
    (fromℰ d le p w′
      (ℰ-stepR≤ d n′ p w′
        (β-∀ vr′ (trans (cong ⌈_⌉ (sym (refl-open B₀ T₀)))
          (sym (⌈⌉-[] (refl∼ B₀) T₀))))
        (λ {s} s≤ →
          ℰ-bind₂ d s p p w′ {δ₁ = δ₁} {δ₂ = δ₁} nothing
            (just (cast ⌈ refl∼ {μ = μ′} (B₀ [ T₀ ]ᵗ) ⌉))
            (ℰ-down d s≤ p w′ g₁ (toℰ d le p w′ (f e le c wf T₀ eqT B₀ eqB)))
            (λ e″ {k} k≤s {Ql} {Qr} ql qr r →
              ℰᵍ-≡ refl
                (sym (ren-refl (ρS e″) Qr (B₀ [ T₀ ]ᵗ) refl))
                (idER d k p (rp (≤-trans k≤s (≤-trans s≤ (≤′⇒≤ le))))
                  _ (δ₁ ↑ᴵ e″) (GoodI-↑ {δ = δ₁} g₁ e″)
                  (IdIR-↑ d δ₁ h₁ e″)
                  (renameᵗ (toRenameᵗ (ρS e″)) (B₀ [ T₀ ]ᵗ))
                  (preI↑ δ₁ e″ B (B₀ [ T₀ ]ᵗ) bodyT) ql qr r)))))
  where
  μ′ = renameEnv∼ (ρS e) μ
  ι′ = ιʷ w′
  vr′ = renameᵗᵐ-preserves-Value (ρS e) vr
  δ₁ = extPairI (leftTyS c) (rightTyS c) (sem (leafBelowS d le c))
    (δ ↑ᴵ e)
  g₁ : GoodI δ₁
  g₁ = GoodI-extPairI {T = leftTyS c} {T′ = rightTyS c} {δ = δ ↑ᴵ e}
    (leafBelowS-good d le c) (GoodI-↑ {δ = δ} g e)
  h₁ : IdIR (pair _) d w′ δ₁
  h₁ = IdIR-pair d {T = leftTyS c} {R = leafBelowS d le c} {δ = δ ↑ᴵ e}
    (leafBelowS-idR d le c wf (BelowR-≤ d (≤′⇒≤ le) bv)) (IdIR-↑ d δ h e)
  -- the proxy's body type is the clause's annotation
  body≡ : `∀ B₀ ≡ renameᵗ (toRenameᵗ (ρS e)) (`∀ B₁)
  body≡ =
    renameᵗ-injective (toRenameᵗ-injective ι′)
      (trans (cong `∀
               (trans (renameᵗ-cong B₀ (λ X → sym (keep-ext ι′ X)))
                 (sym eqB)))
        (preI↑ δ e (`∀ B) (`∀ B₁) eq))
  bodyT : substᵗ (δr δ₁) B ≡ renameᵗ (toRenameᵗ ι′) (B₀ [ T₀ ]ᵗ)
  bodyT =
    trans (open-• (δr (δ ↑ᴵ e)) (rightTyS c) B)
      (trans (cong₂ _[_]ᵗ eqB eqT) (ren-open ι′ B₀ T₀))

-- only the left instantiates: the right's proxy waits, and the body's
-- right type is the clause's
allOnlyIdR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : only Φ ⊢ A ⊑ B)
  → (∀ {m} → m ≤ n → IdVpR d m p)
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) B ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → allOnly d n p w δ Vl Vr
  → allOnly d n p w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
allOnlyIdR d n {B = B} p rp w δ g h {μ} T₀ eq {Vl} {Vr} vl vr f
    {w′} e {n′} le c oc =
  ℰᵍ-≡ refl
    (sym (ren-refl (ρS e) (renameᵗᵐ (ρS e) Vr) T₀ refl))
    (fromℰ d le p w′
      (ℰ-bind₂ d n′ p p w′ {δ₁ = δ₁} {δ₂ = δ₁} nothing
        (just (cast ⌈ refl∼ {μ = μ′} T₀′ ⌉))
        (toℰ d le p w′ (f e le c oc))
        (λ e″ {k} k≤ {Ql} {Qr} ql qr r →
          ℰᵍ-≡ refl
            (sym (ren-refl (ρS e″) Qr T₀′ refl))
            (idER d k p (rp (≤-trans k≤ (≤′⇒≤ le))) _ (δ₁ ↑ᴵ e″)
              (GoodI-↑ {δ = δ₁} g₁ e″) (IdIR-↑ d δ₁ h₁ e″)
              (renameᵗ (toRenameᵗ (ρS e″)) T₀′)
              (preI↑ δ₁ e″ B T₀′ (preI↑ δ e B T₀ eq)) ql qr r))))
  where
  μ′ = renameEnv∼ (ρS e) μ
  T₀′ = renameᵗ (toRenameᵗ (ρS e)) T₀
  δ₁ = extOnlyI (leftTyS c) (sem (onlyLeafS d le c)) (δ ↑ᴵ e)
  g₁ : GoodI δ₁
  g₁ = GoodI-extOnlyI {T = leftTyS c} {δ = δ ↑ᴵ e}
    (onlyLeafS-good d le c) (GoodI-↑ {δ = δ} g e)
  h₁ : IdIR (only _) d w′ δ₁
  h₁ = IdIR-only d {T = leftTyS c} {δ = δ ↑ᴵ e} (IdIR-↑ d δ h e)

------------------------------------------------------------------------
-- The lemma, by induction on the derivation within a stage
------------------------------------------------------------------------

idVR : ∀ d n → BelowR d n → ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′}
  (p : Φ ⊢ A ⊑ A′) → IdVpR d n p
idVR d n bv ★⊑★ w δ g h T₀ eq vl vr i r = ⊥-elim (noInert★ T₀ eq i)
idVR d n bv ι⊑ι w δ g h T₀ eq vl vr i r = ⊥-elim (noInertι T₀ eq i)
idVR ≺ n bv (X⊑Y {X = X} x) w δ g h {μ} T₀ eq vl vr i r =
  IdIR-now ≺ δ h x n {μ = μ} T₀ eq vl vr i r
idVR ≻ n bv (X⊑Y {X = X} x) w δ g h {μ} T₀ eq vl vr i r =
  IdIR-now ≻ δ h x n {μ = μ} T₀ eq vl vr i r
idVR ≺ n bv (⇒⊑⇒ p q) w δ g h {μ} T₀ eq vl vr i r =
  funCase ≺ n p q
    (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p)
    (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) q)
    w δ g h {μ = μ} T₀ eq vl vr i r
idVR ≻ n bv (⇒⊑⇒ p q) w δ g h {μ} T₀ eq vl vr i r =
  funCase ≻ n p q
    (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p)
    (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) q)
    w δ g h {μ = μ} T₀ eq vl vr i r
idVR ≺ n bv (∀⊑∀ p) w δ g h {μ} T₀ eq vl vr i r =
  allPairIdR ≺ n p (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p) bv
    w δ g h {μ = μ} T₀ eq vl vr i r
idVR ≻ n bv (∀⊑∀ p) w δ g h {μ} T₀ eq vl vr i r =
  allPairIdR ≻ n p (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p) bv
    w δ g h {μ = μ} T₀ eq vl vr i r
idVR d n bv (⇒⊑★ p q) w δ g h T₀ eq vl vr i r =
  ⊥-elim (noInert★ T₀ eq i)
idVR d n bv ι⊑★ w δ g h T₀ eq vl vr i r = ⊥-elim (noInert★ T₀ eq i)
idVR d n bv (X⊑★ o) w δ g h T₀ eq vl vr i r = ⊥-elim (noInert★ T₀ eq i)
idVR d n bv (∀⊑ {B = ★} Anv z p) w δ g h T₀ eq vl vr i r =
  ⊥-elim (noInert★ T₀ eq i)
idVR ≺ n bv (∀⊑ {B = ＇ Y} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≺ n p (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≺ n bv (∀⊑ {B = ‵ ι} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≺ n p (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≺ n bv (∀⊑ {B = B ⇒ C} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≺ n p (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≺ n bv (∀⊑ {B = `∀ B} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≺ n p (λ m≤ → idVR ≺ _ (BelowR-≤ ≺ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≻ n bv (∀⊑ {B = ＇ Y} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≻ n p (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≻ n bv (∀⊑ {B = ‵ ι} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≻ n p (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≻ n bv (∀⊑ {B = B ⇒ C} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≻ n p (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR ≻ n bv (∀⊑ {B = `∀ B} Anv z p) w δ g h {μ} T₀ eq vl vr i r =
  allOnlyIdR ≻ n p (λ m≤ → idVR ≻ _ (BelowR-≤ ≻ m≤ bv) p)
    w δ g h {μ = μ} T₀ eq vl vr r
idVR d n bv (∀⊑★ p) w δ g h T₀ eq vl vr i r =
  ⊥-elim (noInert★ T₀ eq i)
idVR ≺ n bv bot-elim w δ g h T₀ eq vl vr i ()
idVR ≻ n bv bot-elim w δ g h T₀ eq vl vr i ()
idVR d n bv bot⊑★ w δ g h T₀ eq vl vr i r = ⊥-elim (noInert★ T₀ eq i)

------------------------------------------------------------------------
-- Every stage
------------------------------------------------------------------------

extBR : ∀ d N → BelowR d N
  → (∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) → IdVpR d N p)
  → BelowR d (suc N)
extBR d N bv iv (s≤s k≤N) p with ≤-split k≤N
extBR d N bv iv (s≤s k≤N) p | inj₁ lt = bv lt p
extBR d N bv iv (s≤s k≤N) p | inj₂ refl = iv p

oraR : ∀ d N → BelowR d N
oraR d zero ()
oraR d (suc N) = extBR d N (oraR d N) (idVR d N (oraR d N))

-- The right identity-cast lemma: under an interpretation whose paired
-- leaves are closed under right identity casts, values related at p stay
-- related after the right is cast by `refl∼` of a store preimage of p's
-- right type.
identityCastR : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
  → ∀ w (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δ → IdIR Φ d w δ
  → ∀ {μ : Env∼ (storeR w)} (T₀ : Ty (storeR w))
  → substᵗ (δr δ) A′ ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr
  → ℰ d n p w δ Vl (Vr ⟨ ⌈ refl∼ {μ = μ} T₀ ⌉ ⟩)
identityCastR d n p = idER d n p (idVR d n (oraR d n) p)

-- the leaves of the pair clauses are closed, at every bound
leafBelowS-closedR : ∀ d {n′ n} (le : n′ ≤′ n) (c : SDesc ΘL ΘR) → WFS c
  → IdΩR d (leafBelowS d le c) (rightTyS c)
leafBelowS-closedR d {n′} le c wf = leafBelowS-idR d le c wf (oraR d n′)

------------------------------------------------------------------------
-- The cast lemma's base case at a new paired variable
------------------------------------------------------------------------

-- the value relation at a paired variable is its leaf
XY→leaf : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → 𝒱 d k (X⊑Y x) w δ Vl Vr → leafRel d k w (leaf δ X) Vl Vr
XY→leaf ≺ k x w r = r
XY→leaf ≻ k x w r = r

leaf→XY : ∀ d k {Δ Δ′} {Φ : Corr Δ Δ′} {X Y} (x : Φ ∋ X ↔ Y) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → leafRel d k w (leaf δ X) Vl Vr → 𝒱 d k (X⊑Y x) w δ Vl Vr
leaf→XY ≺ k x w r = r
leaf→XY ≻ k x w r = r

-- `SelfPair` (proof.LR.CaseAll) with the clause's descriptor well
-- formed (`WFS cd`, which `caseAllPair` has as `wf` at both uses).
-- Without it the statement is false.  Example, in `≻` at k = 1 with
-- n′ = 2: cd = sdesc [] [] (desc (X⊑Y ↔-here) [ seals β [] [] c′ ]
-- [ ℕ ⇒ ℕ ]), c′ = desc ι⊑ι [] [], T₀ = ℕ ⇒ ℕ.  The paired variable's
-- entry has no right seal, so cd is not well formed.  The leaf relates
-- Vl = $3 ⟨ β ♯ ℕ ⟩ to Vr = $3 (c′ at stage 0).  The left cast is
-- `id (＇ β)`, an uncounted step to Vl; the right cast is the inert
-- `id ℕ ↦ id ℕ`.  The goal then needs the leaf at stage 1 at
-- (Vl , $3 ⟨ id ℕ ↦ id ℕ ⟩), that is c′ at stage 0, which asks the
-- right to be `$ 3`.  (In `≺` the same fails at k = 2.)
SelfPairW : Set₁
SelfPairW = ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {n′ n} (le : n′ ≤′ n) {w}
    (cd : SDesc (ΔL w) (ΔR w)) (T₀ : Ty (storeR w))
  → rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w)) T₀
  → WFS cd
  → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δs → GoodI δt
  → ∀ {w″} (e″ : w″ ⊒ w) {μ : Env∼ (ΔL w″)} {μ′ : Env∼ (storeR w″)}
  → CastRel d k (X⊑Y (↔-here {Φ = Φs})) (X⊑Y (↔-here {Φ = Φt})) w″
      (extPairI (leftTyS cd) (rightTyS cd) (sem (leafBelowS d le cd)) δs
        ↑ᴵ e″)
      (extPairI (leftTyS cd) (rightTyS cd) (sem (leafBelowS d le cd)) δt
        ↑ᴵ e″)
      (λ V → V ⟨ ⌈ refl∼ {μ = μ}
        (renameᵗ (toRenameᵗ (ρL e″)) (leftTyS cd)) ⌉ ⟩)
      (λ V → V ⟨ ⌈ refl∼ {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀) ⌉ ⟩)

-- the target interpretation is good
goodT : ∀ d {Δ Δ′} {n′ n} (le : n′ ≤′ n) {w} (cd : SDesc (ΔL w) (ΔR w))
    (δt : Interp Δ Δ′ (ΔL w) (ΔR w)) → GoodI δt
  → ∀ {w″} (e″ : w″ ⊒ w)
  → GoodI (extPairI (leftTyS cd) (rightTyS cd) (sem (leafBelowS d le cd))
      δt ↑ᴵ e″)
goodT d le cd δt gt e″ =
  GoodI-↑ {δ = extPairI (leftTyS cd) (rightTyS cd)
      (sem (leafBelowS d le cd)) δt}
    (GoodI-extPairI {T = leftTyS cd} {T′ = rightTyS cd} {δ = δt}
      (leafBelowS-good d le cd) gt) e″

selfPairW : SelfPairW
selfPairW d k le {w} cd T₀ eqT wf δs δt gs gt {w″} e″ {μ} {μ′} {Vl} {Vr}
    vl vr r
    with reflShape {μ = μ} (renameᵗ (toRenameᵗ (ρL e″)) (leftTyS cd))
       | reflShape {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀)
selfPairW d k le {w} cd T₀ eqT wf δs δt gs gt {w″} e″ {μ} {μ′} {Vl} {Vr}
    vl vr r | inj₁ (a , eqa) | inj₁ (b , eqb) =
  subst₂ (λ c c′ → ℰ d k (X⊑Y ↔-here) w″ _ (Vl ⟨ c ⟩) (Vr ⟨ c′ ⟩))
    (sym eqa) (sym eqb)
    (ℰ-steps? d k (X⊑Y ↔-here) w″ (goodT d le cd δt gt e″)
      (step (β-id vl)) (step (β-id vr))
      vl vr (leaf→XY d k ↔-here w″ (XY→leaf d k ↔-here w″ r)))
selfPairW d k le {w} cd T₀ eqT wf δs δt gs gt {w″} e″ {μ} {μ′} {Vl} {Vr}
    vl vr r | inj₂ i | inj₁ (b , eqb) =
  subst (λ c′ → ℰ d k (X⊑Y ↔-here) w″ _ (Vl ⟨ _ ⟩) (Vr ⟨ c′ ⟩))
    (sym eqb)
    (ℰ-steps? d k (X⊑Y ↔-here) w″ (goodT d le cd δt gt e″)
      stay (step (β-id vr)) (vl CT.《 i 》) vr
      (leaf→XY d k ↔-here w″
        (IdLeaf-transport d (leafBelowS-closed d le cd) w″ (ρL e″) (ρR e″)
          k {μ = μ} vl vr i (XY→leaf d k ↔-here w″ r))))
selfPairW d k le {w} cd T₀ eqT wf δs δt gs gt {w″} e″ {μ} {μ′} {Vl} {Vr}
    vl vr r | inj₁ (a , eqa) | inj₂ i′ =
  subst (λ c → ℰ d k (X⊑Y ↔-here) w″ _ (Vl ⟨ c ⟩) (Vr ⟨ _ ⟩))
    (sym eqa)
    (ℰ-steps? d k (X⊑Y ↔-here) w″ (goodT d le cd δt gt e″)
      (step (β-id vl)) stay vl (vr CT.《 i′ 》)
      (leaf→XY d k ↔-here w″
        (IdLeafR-transport d (leafBelowS-closedR d le cd wf) w″ (ρL e″)
          (ρR e″) k {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀)
          (pre↑ e″ T₀ eqT) vl vr i′ (XY→leaf d k ↔-here w″ r))))
selfPairW d k le {w} cd T₀ eqT wf δs δt gs gt {w″} e″ {μ} {μ′} {Vl} {Vr}
    vl vr r | inj₂ i | inj₂ i′ =
  ℰ-value d k (X⊑Y ↔-here) w″ (vl CT.《 i 》) (vr CT.《 i′ 》)
    (leaf→XY d k ↔-here w″
      (IdLeafR-transport d (leafBelowS-closedR d le cd wf) w″ (ρL e″)
        (ρR e″) k {μ = μ′} (renameᵗ (toRenameᵗ (ρS e″)) T₀)
        (pre↑ e″ T₀ eqT) (vl CT.《 i 》) vr i′
        (IdLeaf-transport d (leafBelowS-closed d le cd) w″ (ρL e″)
          (ρR e″) k {μ = μ} vl vr i (XY→leaf d k ↔-here w″ r))))
