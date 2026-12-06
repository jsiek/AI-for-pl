module proof.LR.ConvRT where

-- File Charter:
--   * The conversion lemma of the graduality relation over runtime
--     stores (notes/merged-relation.md, Section 16.2, repair (R2)): a
--     conversion typed in a store Σ, closed by name embeddings ηL, ηR,
--     takes values related at the reflexive precision of its source to
--     terms related at that of its target (`convRT↑`, `convRT↓`), in
--     both directions and at every stage.
--   * Hypotheses (`BoundI`): the interpretation reads each type variable
--     X as the store variables ηL X and ηR X; each name that Σ binds to
--     R has a leaf that, in every future, holds exactly of values sealed
--     at the name whose contents are related at R one stage down
--     (`SealB`); the right store binds the names as Σ does.  Nothing is
--     asked of the names Σ does not bind, such as a `∀` body's variable.
--   * By mutual induction on the conversion's typing: `unseal` reads the
--     name's leaf and takes `conceal-reveal` on both sides; `seal`
--     writes it; `id` is one identity step; `↦` applies by
--     `β-reveal-⇒` / `β-conceal-⇒` and binds the argument's opposite
--     conversion and the result's (`app-core`); `∀` allocates on both
--     sides, uses the value's pair clause at the new names, binds the
--     body's conversion (its new variable is not bound by the body's
--     store), and reveals the new names by the existing reveal at a
--     fresh name (`revC`, as `PairRev` does).
--   * No hypothesis speaks of freshness at the converted name, so the
--     obstruction of notes/merged-relation.md, Section 15, does not
--     arise.

open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n; ≤-refl; ≤-trans; ≤⇒≤′;
  ≤′⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Types
open import TyStore using (TyStore; _∋_⦂_; store-lift; store-bind; S-lift∋;
  S-bind∋)
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; keep)
open import Conversion
open import CastTerms using (Term; Value; _·_; _⦂∀_[_]; _↑_; _↓_;
  renameᵗᵐ; ⇑ᵗᵐ; ⟨_,_,_⟩; _⊢_⦂_; ⊢conceal; ⊢reveal; RevealValue;
  ConcealValue)
open import Reduction using (_—→_; _—→[_]_; bind; applyBody; id-reveal;
  id-conceal; conceal-reveal; β-reveal-⇒; β-conceal-⇒)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  reveal-renameᵗ; conceal-renameᵗ)
open import proof.TermRename using (rename↑-∘; rename↓-∘; ↑-cong; ↓-cong;
  toRenameᵗ-∘′)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective;
  renameᵗ-injective)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone
open import proof.LR.Expression
open import proof.LR.SubstLemma using (_⇔_; to; from; 𝒱-ren; RenI; rleaf;
  RenI-wkPair)
open import proof.LR.PrecisionSubst using (wk-pairᴿ; renᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.ConvSyntax using (↑-pk)
open import proof.LR.ConvLambda using (StoreI; varL; varR; σI; preI;
  FreshI-store)
open import proof.LR.ConvMain using (revC; allPair-from; ℰ-pairI; pre∀)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.Frame using (reveal; conceal; app₂)
open import proof.LR.ConvBase using (sealedL; sealedR; sealedL-inv;
  sealedR-inv; sealedL-map; sealedR-map; value-sealed; ℰ-zero; _—→?_;
  step; ℰ-steps?)
open import proof.LR.ConvLemma using (ιT; worldLR; extLR; stᴬ; tagsLR;
  okBindLR; anti₁₁; revInst; conInst; shift-term; annot; open0; shift-ty;
  new-bind; bind-Σ; embed-var; ConvI-newP; ConvI-↑; PreS-↑; PreB-↑;
  PreB-ext; PreB-body; PreM-just; _,ᵖ_; revRen; rcRen; pk-ren↑; pk-〖〗;
  m-pair; module SealNewP; _↑ˢ_; ConvI; PreS; RK; both)
open import proof.LR.CompatBase using (ιη-↑; 𝒱⇒; ⇒𝒱)

private
  variable
    Δ : TyCtx

------------------------------------------------------------------------
-- The reflexive clauses, at any direction
------------------------------------------------------------------------

𝒱X : ∀ d n {X : TyVar Δ} w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (reflᵖ (＇ X)) w δ V V′ → leafRel d n w (leaf δ X) V V′
𝒱X ≺ n w r = r
𝒱X ≻ n w r = r

X𝒱 : ∀ d n {X : TyVar Δ} w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {V V′}
  → leafRel d n w (leaf δ X) V V′ → 𝒱 d n (reflᵖ (＇ X)) w δ V V′
X𝒱 ≺ n w r = r
X𝒱 ≻ n w r = r

𝒱∀ : ∀ d n {A : Ty (suc Δ)} w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (reflᵖ (`∀ A)) w δ V V′ → allPair d n (reflᵖ A) w δ V V′
𝒱∀ ≺ n w r = r
𝒱∀ ≻ n w r = r

∀𝒱 : ∀ d n {A : Ty (suc Δ)} w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {V V′}
  → allPair d n (reflᵖ A) w δ V V′ → 𝒱 d n (reflᵖ (`∀ A)) w δ V V′
∀𝒱 ≺ n w r = r
∀𝒱 ≻ n w r = r

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

-- the name X, bound to R: its leaf holds exactly of values sealed at
-- the name whose contents are related at R one stage down
record SealB (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (X : TyVar Δ) (R : Ty Δ) : Set₁ where
  field
    readS : ∀ d k {Vl Vr} → leafRel d (suc k) w (leaf δ X) Vl Vr
      → sealedL (toRenameᵗ ηL X) (renameᵗ (toRenameᵗ ηL) R)
          (sealedR (toRenameᵗ ηR X) (renameᵗ (toRenameᵗ ηR) R)
            (𝒱 d k (reflᵖ R) w δ)) Vl Vr
    writeS : ∀ d n {Vl Vr} → Value Vl → Value Vr
      → 𝒱 d n (reflᵖ R) w δ Vl Vr
      → leafRel d n w (leaf δ X)
          (Vl ↓ seal (toRenameᵗ ηL X) (renameᵗ (toRenameᵗ ηL) R))
          (Vr ↓ seal (toRenameᵗ ηR X) (renameᵗ (toRenameᵗ ηR) R))

open SealB public

-- the names of Σ, read by the interpretation δ
record BoundI (Σ : TyStore Δ) (w : World) (ηL : Δ ↪ᵗ ΔL w)
    (ηR : Δ ↪ᵗ storeR w) (δ : Interp Δ Δ (ΔL w) (ΔR w)) : Set₁ where
  field
    goodB : GoodI δ
    lB : ∀ X → δl δ X ≡ ＇ toRenameᵗ ηL X
    rB : ∀ Y → δr δ Y ≡ ιT w (＇ toRenameᵗ ηR Y)
    ΣB : StoreRen ηR Σ (ΣR w)
    sealB : ∀ {X R} → Σ ∋ X ⦂ R → ∀ {w′} (e : w′ ⊒ w)
      → SealB w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) X R

open BoundI public

SealB-resp : ∀ {w} {ηL ηL′ : Δ ↪ᵗ ΔL w} {ηR ηR′ : Δ ↪ᵗ storeR w}
    {δ δ′ : Interp Δ Δ (ΔL w) (ΔR w)} {X R}
  → δ ≈ᴵ δ′ → ηL ≡ ηL′ → ηR ≡ ηR′
  → SealB w ηL ηR δ X R → SealB w ηL′ ηR′ δ′ X R
readS (SealB-resp {w = w} {X = X} {R} h refl refl s) d k r =
  sealedL-map refl refl
    (sealedR-map refl refl (𝒱-resp d k (reflᵖ R) w h))
    (readS s d k (leafRel-resp d (suc k) w (≈ˡ-sym (leaf≈ h X)) r))
writeS (SealB-resp {w = w} {X = X} {R} h refl refl s) d n vl vr r =
  leafRel-resp d n w (leaf≈ h X)
    (writeS s d n vl vr (𝒱-resp d n (reflᵖ R) w (≈ᴵ-sym h) r))

-- the name's seal in the world itself
sealNow : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ
  → ∀ {X R} → Σ ∋ X ⦂ R → SealB w ηL ηR δ X R
sealNow {w = w} {ηL} {ηR} {δ} h x =
  SealB-resp (↑ᴵ-refl {w = w} δ) (∘↪-idˡ ηL) (∘↪-idˡ ηR)
    (sealB h x (⊒-refl w))

BoundI-↑ : ∀ {Σ : TyStore Δ} {w w′ ηL ηR δ} → BoundI Σ w ηL ηR δ
  → (e : w′ ⊒ w) → BoundI Σ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e)
goodB (BoundI-↑ {δ = δ} h e) = GoodI-↑ {δ = δ} (goodB h) e
lB (BoundI-↑ {ηL = ηL} h e) X =
  trans (cong (renameᵗ (toRenameᵗ (ρL e))) (lB h X))
    (cong ＇_ (sym (toRenameᵗ-∘ (ρL e) ηL X)))
rB (BoundI-↑ {ηR = ηR} h e) Y =
  trans (cong (renameᵗ (toRenameᵗ (ρR e))) (rB h Y))
    (cong ＇_ (ιη-↑ e ηR Y))
ΣB (BoundI-↑ h e) = StoreRen-∘ (ΣB h) (ΣR⊒ e)
sealB (BoundI-↑ {ηL = ηL} {ηR} {δ} h e) x e′ =
  SealB-resp (≈ᴵ-sym (↑ᴵ-trans δ e′ e)) (∘↪-assoc (ρL e′) (ρL e) ηL)
    (∘↪-assoc (ρS e′) (ρS e) ηR) (sealB h x (⊒-trans e′ e))

-- a type read through the interpretation
lTy : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ → (A : Ty Δ)
  → substᵗ (δl δ) A ≡ renameᵗ (toRenameᵗ ηL) A
lTy {ηL = ηL} h A =
  trans (substᵗ-cong A (lB h)) (subst-varᵗ (toRenameᵗ ηL) A)

rTy : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ → (A : Ty Δ)
  → substᵗ (δr δ) A ≡ ιT w (renameᵗ (toRenameᵗ ηR) A)
rTy {w = w} {ηR = ηR} h A =
  trans (substᵗ-cong A (rB h))
    (trans (subst-varᵗ (λ Y → toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) A)
      (sym (renameᵗ-comp (toRenameᵗ ηR) (toRenameᵗ (ιʷ w)) A)))

-- the store type of a typed right value
storeTy : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ
  → (A : Ty Δ) → ∀ {V} → Typedᴿ w (substᵗ (δr δ) A) V
  → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V ⦂ renameᵗ (toRenameᵗ ηR) A
storeTy {w = w} {ηR = ηR} h A {V} (typedᴿ T₀ eq t) =
  subst (λ T → ⟨ storeR w , ΣR w , [] ⟩ ⊢ V ⦂ T)
    (renameᵗ-injective (toRenameᵗ-injective (ιʷ w))
      (trans (sym eq) (rTy h A)))
    t

-- the right's conversions keep right values typed
typedCon : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ
  → ∀ {A B} {c : Conv↓ Δ A B} → Σ ⊢↓ c
  → ∀ {V} → Typedᴿ w (substᵗ (δr δ) A) V
  → Typedᴿ w (substᵗ (δr δ) B) (V ↓ rename↓ (toRenameᵗ ηR) c)
typedCon {ηR = ηR} h {A} {B} dc t =
  typedᴿ (renameᵗ (toRenameᵗ ηR) B) (rTy h B)
    (⊢conceal (conceal-renameᵗ (ΣB h) dc) (storeTy h A t))

typedRev : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ
  → ∀ {A B} {c : Conv↑ Δ A B} → Σ ⊢↑ c
  → ∀ {V} → Typedᴿ w (substᵗ (δr δ) A) V
  → Typedᴿ w (substᵗ (δr δ) B) (V ↑ rename↑ (toRenameᵗ ηR) c)
typedRev {ηR = ηR} h {A} {B} dc t =
  typedᴿ (renameᵗ (toRenameᵗ ηR) B) (rTy h B)
    (⊢reveal (reveal-renameᵗ (ΣB h) dc) (storeTy h A t))

------------------------------------------------------------------------
-- Steps
------------------------------------------------------------------------

-- one pure step on each side, both counted
two : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml Ml′ Mr Mr′}
  → Ml —→ Ml′ → Mr —→ Mr′ → ℰ d n p w δ Ml′ Mr′
  → ℰ d (suc n) p w δ Ml Mr
two ≺ n p w sl sr r = ℰ-stepL ≺ n p w sl (ℰ-stepR ≺ n p w sr r)
two ≻ n p w sl sr r = ℰ-stepL ≻ (suc n) p w sl (ℰ-stepR ≻ n p w sr r)

-- a conversion renamed into a future
ren↑ : ∀ {w w′ : World} (e : w′ ⊒ w) (η : Δ ↪ᵗ ΔL w) {A B}
    (c : Conv↑ Δ A B) (M : Term (ΔL w′))
  → M ↑ rename↑ (toRenameᵗ (ρL e ∘↪ η)) c
    ≡ M ↑ rename↑ (toRenameᵗ (ρL e)) (rename↑ (toRenameᵗ η) c)
ren↑ e η c M = ↑-cong refl (sym (rename↑-∘ (toRenameᵗ-∘′ (ρL e) η) c))

ren↓ : ∀ {w w′ : World} (e : w′ ⊒ w) (η : Δ ↪ᵗ ΔL w) {A B}
    (c : Conv↓ Δ A B) (M : Term (ΔL w′))
  → M ↓ rename↓ (toRenameᵗ (ρL e ∘↪ η)) c
    ≡ M ↓ rename↓ (toRenameᵗ (ρL e)) (rename↓ (toRenameᵗ η) c)
ren↓ e η c M = ↓-cong refl (sym (rename↓-∘ (toRenameᵗ-∘′ (ρL e) η) c))

renR↑ : ∀ {w w′ : World} (e : w′ ⊒ w) (η : Δ ↪ᵗ storeR w) {A B}
    (c : Conv↑ Δ A B) (M : Term (storeR w′))
  → M ↑ rename↑ (toRenameᵗ (ρS e ∘↪ η)) c
    ≡ M ↑ rename↑ (toRenameᵗ (ρS e)) (rename↑ (toRenameᵗ η) c)
renR↑ e η c M = ↑-cong refl (sym (rename↑-∘ (toRenameᵗ-∘′ (ρS e) η) c))

renR↓ : ∀ {w w′ : World} (e : w′ ⊒ w) (η : Δ ↪ᵗ storeR w) {A B}
    (c : Conv↓ Δ A B) (M : Term (storeR w′))
  → M ↓ rename↓ (toRenameᵗ (ρS e ∘↪ η)) c
    ≡ M ↓ rename↓ (toRenameᵗ (ρS e)) (rename↓ (toRenameᵗ η) c)
renR↓ e η c M = ↓-cong refl (sym (rename↓-∘ (toRenameᵗ-∘′ (ρS e) η) c))

-- the argument, the application, and the result's frame, which may
-- change the precision (`app-core` keeps it)
appCore : ∀ d s {Δ Δ′} {Φ : Corr Δ Δ′} {A A′ B B′ C C′}
    (p : Φ ⊢ A ⊑ A′) (q : Φ ⊢ B ⊑ B′) (q′ : Φ ⊢ C ⊑ C′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr Ul Ur}
    (vl : Value Vl) (vr : Value Vr)
    (FL : MFrame (ΔL w)) (FR : MFrame (storeR w))
  → Typedᴿ w (substᵗ (δr δ) A′) Ur
  → ℰ d s p w δ Ul Ur
  → funRel d s p q w δ Vl Vr
  → (∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
       → 𝒱 d k q w′ (δ ↑ᴵ e) Ql Qr
       → ℰ d k q′ w′ (δ ↑ᴵ e) (mplug (renameMFrame (ρL e) FL) Ql)
           (mplug (renameMFrame (ρS e) FR) Qr))
  → ℰ d s q′ w δ (mplug FL (Vl · Ul)) (mplug FR (Vr · Ur))
appCore d s {A′ = A′} p q q′ w {δ} vl vr FL FR tU inner f K =
  ℰ-bind₂ d s q q′ w {δ₁ = δ} {δ₂ = δ} FL FR
    (ℰ-bind₂ᵀ d s p q w {δ₁ = δ} {δ₂ = δ}
      (just (app₂ _ vl)) (just (app₂ _ vr)) tU inner K₁)
    K
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Pl Pr} → Value Pl → Value Pr
    → 𝒱 d k p w′ (δ ↑ᴵ e) Pl Pr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A′) Pr → _
  K₁ e {k} k≤s {Pl} {Pr} pl pr r tP =
    ℰᵍ-map d k _
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d (≤′-trans le′ (≤⇒≤′ k≤s)) le′ q w″)
      (f e (≤⇒≤′ k≤s) Pl Pr pl pr (𝒱≤-cast d ≤′-refl (≤⇒≤′ k≤s) p _ r)
        tP)

------------------------------------------------------------------------
-- Reading and writing a name's seal
------------------------------------------------------------------------

unsealℰ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {X R} → Σ ∋ X ⦂ R
  → BoundI Σ w ηL ηR δ → ∀ {Vl Vr} → Value Vl → Value Vr
  → leafRel d n w (leaf δ X) Vl Vr
  → ℰ d n (reflᵖ R) w δ
      (Vl ↑ unseal (toRenameᵗ ηL X) (renameᵗ (toRenameᵗ ηL) R))
      (Vr ↑ unseal (toRenameᵗ ηR X) (renameᵗ (toRenameᵗ ηR) R))
unsealℰ d zero {w = w} {R = R} x h vl vr r = ℰ-zero d (reflᵖ R) w
unsealℰ d (suc k) {w = w} {R = R} x h vl vr r
    with sealedL-inv (readS (sealNow h x) d k r)
unsealℰ d (suc k) {w = w} {R = R} x h vl vr r | Ul , refl , r′
    with sealedR-inv r′
unsealℰ d (suc k) {w = w} {R = R} x h vl vr r | Ul , refl , r′
    | Ur , refl , r″ =
  two d k (reflᵖ R) w (conceal-reveal (value-sealed vl))
    (conceal-reveal (value-sealed vr))
    (ℰ-value d k (reflᵖ R) w (value-sealed vl) (value-sealed vr) r″)

------------------------------------------------------------------------
-- Under a binder: one more name, not bound by the store
------------------------------------------------------------------------

keep-ext : ∀ {Θ} (η : Δ ↪ᵗ Θ) X → toRenameᵗ (keep η) X ≡ extᵗ (toRenameᵗ η) X
keep-ext η zero = refl
keep-ext η (suc X) = refl

-- a type renamed past a binder
tyWk : ∀ {Θ} (R : Ty Δ) {η₁ : Δ ↪ᵗ Θ} {η₂ : suc Δ ↪ᵗ Θ}
  → (∀ Y → toRenameᵗ η₂ (suc Y) ≡ toRenameᵗ η₁ Y)
  → renameᵗ (toRenameᵗ η₁) R ≡ renameᵗ (toRenameᵗ η₂) (⇑ᵗ R)
tyWk R {η₂ = η₂} hη =
  sym (trans (renameᵗ-comp suc (toRenameᵗ η₂) R) (renameᵗ-cong R hη))

-- a name's seal, one binder down
SealB-wk : ∀ {w} {ηL₁ : Δ ↪ᵗ ΔL w} {ηR₁ : Δ ↪ᵗ storeR w}
    {ηL₂ : suc Δ ↪ᵗ ΔL w} {ηR₂ : suc Δ ↪ᵗ storeR w}
    {δ₁ : Interp Δ Δ (ΔL w) (ΔR w)}
    {δ₂ : Interp (suc Δ) (suc Δ) (ΔL w) (ΔR w)} {X R}
  → RenI (wk-pairᴿ {Ψ = diag Δ}) δ₁ δ₂
  → (∀ Y → toRenameᵗ ηL₂ (suc Y) ≡ toRenameᵗ ηL₁ Y)
  → (∀ Y → toRenameᵗ ηR₂ (suc Y) ≡ toRenameᵗ ηR₁ Y)
  → SealB w ηL₁ ηR₁ δ₁ X R → SealB w ηL₂ ηR₂ δ₂ (suc X) (⇑ᵗ R)
readS (SealB-wk {w = w} {ηL₁} {ηR₁} {ηL₂} {ηR₂} {δ₁} {δ₂} {X} {R} h hL hR s)
    d k r =
  sealedL-map (sym (hL X)) (tyWk R hL)
    (sealedR-map (sym (hR X)) (tyWk R hR) wk𝒱)
    (readS s d k (leafRel-resp d (suc k) w (≈ˡ-sym (rleaf h X)) r))
  where
  wk𝒱 : ∀ {V V′} → 𝒱 d k (reflᵖ R) w δ₁ V V′
    → 𝒱 d k (reflᵖ (⇑ᵗ R)) w δ₂ V V′
  wk𝒱 {V} {V′} q =
    subst (λ p → 𝒱 d k p w δ₂ V V′)
      (⊑-unique (renᵖ wk-pairᴿ (reflᵖ R)) (reflᵖ (⇑ᵗ R)))
      (to (𝒱-ren d k wk-pairᴿ (reflᵖ R) w h) q)
writeS (SealB-wk {w = w} {ηL₁} {ηR₁} {ηL₂} {ηR₂} {δ₁} {δ₂} {X} {R} h hL hR s)
    d n {Vl} {Vr} vl vr q =
  leafRel-resp d n w (rleaf h X)
    (subst₂ (λ a b → leafRel d n w (leaf δ₁ X) a b)
      (cong₂ (λ Z T → Vl ↓ seal Z T) (sym (hL X)) (tyWk R hL))
      (cong₂ (λ Z T → Vr ↓ seal Z T) (sym (hR X)) (tyWk R hR))
      (writeS s d n vl vr (from (𝒱-ren d n wk-pairᴿ (reflᵖ R) w h)
        (subst (λ p → 𝒱 d n p w δ₂ Vl Vr)
          (⊑-unique (reflᵖ (⇑ᵗ R)) (renᵖ wk-pairᴿ (reflᵖ R))) q))))

-- the names after a binder: the new variable is the store variables of
-- ηL₂ and ηR₂ at zero, with any good leaf
BoundI-lift : ∀ {Σ : TyStore Δ} {w ηL ηR δ} {ηL₂ : suc Δ ↪ᵗ ΔL w}
    {ηR₂ : suc Δ ↪ᵗ storeR w} {L : Leaf (ΔL w) (ΔR w)}
  → BoundI Σ w ηL ηR δ → GoodLeaf L
  → (∀ X → toRenameᵗ ηL₂ (suc X) ≡ toRenameᵗ ηL X)
  → (∀ Y → toRenameᵗ ηR₂ (suc Y) ≡ toRenameᵗ ηR Y)
  → BoundI (store-lift Σ) w ηL₂ ηR₂
      (extPairI (＇ toRenameᵗ ηL₂ zero) (ιT w (＇ toRenameᵗ ηR₂ zero)) L δ)
goodB (BoundI-lift {w = w} {δ = δ} {ηL₂ = ηL₂} {ηR₂} h gl hL hR) =
  GoodI-extPairI {T = ＇ toRenameᵗ ηL₂ zero}
    {T′ = ιT w (＇ toRenameᵗ ηR₂ zero)} {δ = δ} gl (goodB h)
lB (BoundI-lift h gl hL hR) zero = refl
lB (BoundI-lift h gl hL hR) (suc X) = trans (lB h X) (cong ＇_ (sym (hL X)))
rB (BoundI-lift h gl hL hR) zero = refl
rB (BoundI-lift {w = w} h gl hL hR) (suc Y) =
  trans (rB h Y) (cong (λ U → ＇ toRenameᵗ (ιʷ w) U) (sym (hR Y)))
ΣB (BoundI-lift {w = w} {ηR = ηR} {ηR₂ = ηR₂} h gl hL hR)
    (S-lift∋ {X = X} {A = R} x refl) =
  subst₂ (λ Z T → ΣR w ∋ Z ⦂ T) (sym (hR X))
    (sym (trans (renameᵗ-comp suc (toRenameᵗ ηR₂) R) (renameᵗ-cong R hR)))
    (ΣB h x)
sealB (BoundI-lift {ηL = ηL} {ηR} {δ} {ηL₂} {ηR₂} {L} h gl hL hR)
    (S-lift∋ x refl) e =
  SealB-wk (RenI-wkPair (ρL e) (ρR e) {δ = δ})
    (λ Y → trans (toRenameᵗ-∘ (ρL e) ηL₂ (suc Y))
      (trans (cong (toRenameᵗ (ρL e)) (hL Y))
        (sym (toRenameᵗ-∘ (ρL e) ηL Y))))
    (λ Y → trans (toRenameᵗ-∘ (ρS e) ηR₂ (suc Y))
      (trans (cong (toRenameᵗ (ρS e)) (hR Y))
        (sym (toRenameᵗ-∘ (ρS e) ηR Y))))
    (sealB h x e)

-- the interpretation's types are store variables
storeIB : ∀ {Σ : TyStore Δ} {w ηL ηR δ} → BoundI Σ w ηL ηR δ → StoreI w δ
varL (storeIB {ηL = ηL} h) X = toRenameᵗ ηL X , lB h X
varR (storeIB {ηR = ηR} h) Y = toRenameᵗ ηR Y , rB h Y

-- a body read through store variables
extTy : ∀ {Θ} (η : Δ ↪ᵗ Θ) {σ : Δ ⇒ˢ Θ} → (∀ X → σ X ≡ ＇ toRenameᵗ η X)
  → (A : Ty (suc Δ)) → substᵗ (extsᵗ σ) A ≡ renameᵗ (extᵗ (toRenameᵗ η)) A
extTy η {σ} h A = trans (substᵗ-cong A pw) (subst-varᵗ (extᵗ (toRenameᵗ η)) A)
  where
  pw : ∀ X → extsᵗ σ X ≡ ＇ extᵗ (toRenameᵗ η) X
  pw zero = refl
  pw (suc X) = cong (renameᵗ suc) (h X)

-- a body's conversion, renamed into a future
keep-∘ : ∀ {Θ Θ′} (π : suc Θ ↪ᵗ Θ′) (η : Δ ↪ᵗ Θ) X
  → toRenameᵗ π (extᵗ (toRenameᵗ η) X) ≡ toRenameᵗ (π ∘↪ keep η) X
keep-∘ π η X =
  trans (cong (toRenameᵗ π) (sym (keep-ext η X))) (toRenameᵗ-∘′ π (keep η) X)

renK↑ : ∀ {Θ Θ′} (π : suc Θ ↪ᵗ Θ′) (η : Δ ↪ᵗ Θ) {A B}
    (c : Conv↑ (suc Δ) A B) (M : Term Θ′)
  → M ↑ rename↑ (toRenameᵗ (π ∘↪ keep η)) c
    ≡ M ↑ rename↑ (toRenameᵗ π) (rename↑ (extᵗ (toRenameᵗ η)) c)
renK↑ π η c M = ↑-cong refl (sym (rename↑-∘ (keep-∘ π η) c))

renK↓ : ∀ {Θ Θ′} (π : suc Θ ↪ᵗ Θ′) (η : Δ ↪ᵗ Θ) {A B}
    (c : Conv↓ (suc Δ) A B) (M : Term Θ′)
  → M ↓ rename↓ (toRenameᵗ (π ∘↪ keep η)) c
    ≡ M ↓ rename↓ (toRenameᵗ π) (rename↓ (extᵗ (toRenameᵗ η)) c)
renK↓ π η c M = ↓-cong refl (sym (rename↓-∘ (keep-∘ π η) c))

------------------------------------------------------------------------
-- Instantiating a `∀` proxy at a pair clause
------------------------------------------------------------------------

-- the clause at the sealed descriptor `sdesc Xs Ys c₀` and stage s + 1:
-- both sides allocate (β := Tl, β′ := Tr); the value's clause at the new
-- names (`clause`, the leaf Ls of the descriptor with the new seals in
-- front), then the body's frames, then the reveal of the new names
-- (`revC` at a fresh name, from the leaf Ls to the clause's leaf Lt)
module InstRT (d : Dir) (s : ℕ) {Σ : TyStore Δ} {w : World} {ηL ηR}
    {δ : Interp Δ Δ (ΔL w) (ΔR w)} (h : BoundI Σ w ηL ηR δ)
    {A B : Ty (suc Δ)} {Vl Vr} (vl : Value Vl) (vr : Value Vr)
    (r : allPair d (suc s) (reflᵖ A) w δ Vl Vr)
    (Xs : List (TyVar (ΔL w))) (Ys : List (Wrap (ΔR w)))
    (c₀ : Desc (ΔL w) (ΔR w)) (wf : WFDesc c₀) {Tr : Ty (storeR w)}
    (hTr : repR Ys c₀ ≡ ιT w Tr) where

  sv = storeIB h
  σ = σI sv
  Tl = repL Xs c₀
  e₁ = extLR w Tl Tr
  w₁ = worldLR w Tr
  ρL₁ = ρL e₁
  ρR₁ = ρR e₁
  ρS₁ = ρS e₁
  β″ = toRenameᵗ (ιʷ w₁) zero
  Xs₁ = map (renameVar ρL₁) Xs
  Ys₁ = map (renameWrap ρR₁) Ys
  c₁ = renameDesc ρL₁ ρR₁ c₀
  c″ = sdesc (zero ∷ Xs₁) (rseal β″ ∷ Ys₁) c₁

  le_s : s ≤′ suc s
  le_s = ≤′-step ≤′-refl

  Ls = sem (leafBelowS d le_s c″)
  Lt = sem (leafBelowS d (≤′-refl {suc s}) (sdesc Xs Ys c₀))
  gLs = leafBelowS-good d le_s c″
  δsβ = extPairI (＇ zero) (ιT w₁ (＇ zero)) Ls (δ ↑ᴵ e₁)
  δtg = extPairI Tl (ιT w Tr) Lt δ ↑ᴵ e₁
  σsβ = ＇ zero •ˢ (σ ↑ˢ e₁)
  σtg = (Tr •ˢ σ) ↑ˢ e₁
  BtL = substᵗ (extsᵗ (δl δ)) B
  BtR = substᵗ (extsᵗ σ) B
  AnL = renameᵗ (extᵗ (toRenameᵗ ηL)) A
  AnR = renameᵗ (extᵗ (toRenameᵗ ηR)) A

  -- the body's names
  hβ : BoundI (store-lift Σ) w₁ (keep ηL) (keep ηR) δsβ
  hβ = BoundI-lift (BoundI-↑ h e₁) gLs
    (λ X → sym (trans (toRenameᵗ-∘ ρL₁ ηL X) (embed-var Tl (toRenameᵗ ηL X))))
    (λ Y → sym (trans (toRenameᵗ-∘ ρS₁ ηR Y) (embed-var Tr (toRenameᵗ ηR Y))))

  -- the reveal of the new names, from Ls to Lt
  hR : ConvI d s both w₁ (m-pair {Φ = diag (suc Δ)} ↔-here zero) zero δsβ
    δtg σsβ σtg
  hR = ConvI-newP e₁ (new-bind Tl) {Ls = Ls} {Lt = Lt} {Tl = Tl} {Tr = Tr}
    (new-bind Tr) ≤-refl (FreshI-store d s both (goodB h) sv) gLs
    (leafBelowS-good d (≤′-refl {suc s}) (sdesc Xs Ys c₀))
    (proj₁ (oracle-all d (suc s)) (≤′-refl {suc s}) ≤-refl (sdesc Xs Ys c₀)
      wf Tr hTr)
    (SealNewP.sealNewP d le_s (≤′-refl {suc s}) (n≤1+n s) e₁ Xs Ys c₀ zero
      {Φ = diag Δ} {δt = δ} {σt = σ} zero hTr)
    (bind-Σ (ΣR w) Tr)

  psβ : PreS w₁ δsβ δtg σsβ σtg B
  psβ = PreB-ext B (PreB-↑ (preI sv (`∀ B)) e₁) (＇ zero) ,ᵖ
    PreB-↑ (PreB-ext B (preI sv (`∀ B)) Tr) e₁

  -- the value's clause at the new names
  clause : ℰ d s (reflᵖ A) w₁ δsβ
    (⇑ᵗᵐ Vl ⦂∀ (bind Tl ▷ᵇ AnL) [ ＇ zero ])
    (⇑ᵗᵐ Vr ⦂∀ (bind Tr ▷ᵇ AnR) [ ＇ zero ])
  clause =
    ℰᵍ-≡
      (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term Tl Vl)
        (trans (annot Tl (δl δ) A)
          (cong (renameᵗ (extᵗ suc)) (extTy ηL (lB h) A))))
      (cong₂ (λ M C → M ⦂∀ C [ ＇ zero ]) (shift-term Tr Vr)
        (trans (annot Tr σ A)
          (cong (renameᵗ (extᵗ suc)) (extTy ηR (λ Y → refl) A))))
      (ℰᵍ-map d s w₁
        (λ le′ w″ e″ V V′ → 𝒱≤-cast d (≤′-trans le′ le_s) le′ (reflᵖ A) w″)
        (r e₁ le_s c″ (WFDesc-rename ρL₁ ρR₁ c₀ wf) (＇ zero) refl
          (substᵗ (extsᵗ (σ ↑ˢ e₁)) A)
          (PreB-body A (PreB-↑ (preI sv (`∀ A)) e₁))))

  -- the reveal of the new names, in every future
  K₂ : ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
    → Value Ql → Value Qr → 𝒱 d k (reflᵖ B) w₃ (δsβ ↑ᴵ e₃) Ql Qr
    → ℰ d k (reflᵖ B) w₃ (δtg ↑ᴵ e₃)
        (mplug (renameMFrame (ρL e₃)
          (just (reveal 〖 zero , ⇑ᵗ Tl ↑ BtL 〗))) Ql)
        (mplug (renameMFrame (ρS e₃)
          (just (reveal 〖 zero , ⇑ᵗ Tr ↑ BtR 〗))) Qr)
  K₂ e₃ {k} k≤s {Ql} {Qr} ql qr q =
    ℰᵍ-≡
      (trans (revRen e₃ (m-pair {Φ = diag (suc Δ)} ↔-here zero) zero δsβ δtg
               Ql B)
        (↑-pk (pk-ren↑ (toRenameᵗ (ρL e₃))
          (pk-〖〗 refl (shift-ty Tl Tl) (open0 Tl (δl δ) B)))))
      (trans (rcRen e₃ (m-pair {Φ = diag (suc Δ)} ↔-here zero) σsβ σtg Qr B)
        (↑-pk (pk-ren↑ (toRenameᵗ (ρS e₃))
          (pk-〖〗 refl (shift-ty Tr Tr) (open0 Tr σ B)))))
      (revC d (reflᵖ B) (ConvI-↑ e₃ hR) (PreM-just refl (PreS-↑ psβ e₃))
        k≤s ql qr q)

  -- both allocate; the clause, the body's frames FL, FR (K₁), and the
  -- reveal
  instRT : ∀ {ML MR} (FL : MFrame (suc (ΔL w))) (FR : MFrame (suc (storeR w)))
    → ML —→[ bind Tl ]
        (mplug FL (⇑ᵗᵐ Vl ⦂∀ (bind Tl ▷ᵇ AnL) [ ＇ zero ])
          ↑ 〖 zero , ⇑ᵗ Tl ↑ BtL 〗)
    → MR —→[ bind Tr ]
        (mplug FR (⇑ᵗᵐ Vr ⦂∀ (bind Tr ▷ᵇ AnR) [ ＇ zero ])
          ↑ 〖 zero , ⇑ᵗ Tr ↑ BtR 〗)
    → (∀ {w₂} (e₂ : w₂ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
       → Value Ql → Value Qr → 𝒱 d k (reflᵖ A) w₂ (δsβ ↑ᴵ e₂) Ql Qr
       → ℰ d k (reflᵖ B) w₂ (δsβ ↑ᴵ e₂) (mplug (renameMFrame (ρL e₂) FL) Ql)
           (mplug (renameMFrame (ρS e₂) FR) Qr))
    → ℰ d (suc s) (reflᵖ B) w (extPairI Tl (ιT w Tr) Lt δ) ML MR
  instRT FL FR stepL stepR K₁ =
    anti₁₁ d (reflᵖ B) stepL stepR (stᴬ w Tr) (tagsLR w Tr)
      (okBindLR w Tl Tr)
      (ℰ-bind₂ d s (reflᵖ B) (reflᵖ B) w₁ {δ₁ = δsβ} {δ₂ = δtg}
        (just (reveal 〖 zero , ⇑ᵗ Tl ↑ BtL 〗))
        (just (reveal 〖 zero , ⇑ᵗ Tr ↑ BtR 〗))
        (ℰ-bind₂ d s (reflᵖ A) (reflᵖ B) w₁ {δ₁ = δsβ} {δ₂ = δsβ} FL FR
          clause K₁)
        K₂)

------------------------------------------------------------------------
-- The conversion lemma
------------------------------------------------------------------------

mutual
  convRT↑ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B} {c : Conv↑ Δ A B}
    → Σ ⊢↑ c → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (reflᵖ A) w δ Vl Vr
    → ℰ d n (reflᵖ B) w δ (Vl ↑ rename↑ (toRenameᵗ ηL) c)
        (Vr ↑ rename↑ (toRenameᵗ ηR) c)
  convRT↑ d n {w = w} (⊢↑-unseal x) h vl vr r =
    unsealℰ d n x h vl vr (𝒱X d n w r)
  convRT↑ d n {w = w} {A = A ⇒ B} {A′ ⇒ B′} (⊢↑-⇒ dc dd) h vl vr r =
    ℰ-value d n (reflᵖ (A′ ⇒ B′)) w (vl ↑ RevealValue.fun)
      (vr ↑ RevealValue.fun)
      (⇒𝒱 d n (reflᵖ A′) (reflᵖ B′) w
        (fun↑ d n dc dd h vl vr (𝒱⇒ d n (reflᵖ A) (reflᵖ B) w r)))
  convRT↑ d n {w = w} {B = `∀ B} (⊢↑-∀ dc) h vl vr r =
    ℰ-value d n (reflᵖ (`∀ B)) w (vl ↑ RevealValue.all)
      (vr ↑ RevealValue.all) (∀𝒱 d n w (all↑ d n dc h vl vr (𝒱∀ d n w r)))
  convRT↑ d n {w = w} {A = A} ⊢↑-id h vl vr r =
    ℰ-steps? d n (reflᵖ A) w (goodB h) (step (id-reveal vl))
      (step (id-reveal vr)) vl vr r

  convRT↓ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B} {c : Conv↓ Δ A B}
    → Σ ⊢↓ c → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱 d n (reflᵖ A) w δ Vl Vr
    → ℰ d n (reflᵖ B) w δ (Vl ↓ rename↓ (toRenameᵗ ηL) c)
        (Vr ↓ rename↓ (toRenameᵗ ηR) c)
  convRT↓ d n {w = w} (⊢↓-seal x) h vl vr r =
    ℰ-value d n (reflᵖ (＇ _)) w (vl ↓ ConcealValue.seal)
      (vr ↓ ConcealValue.seal) (X𝒱 d n w (writeS (sealNow h x) d n vl vr r))
  convRT↓ d n {w = w} {A = A ⇒ B} {A′ ⇒ B′} (⊢↓-⇒ dc dd) h vl vr r =
    ℰ-value d n (reflᵖ (A′ ⇒ B′)) w (vl ↓ ConcealValue.fun)
      (vr ↓ ConcealValue.fun)
      (⇒𝒱 d n (reflᵖ A′) (reflᵖ B′) w
        (fun↓ d n dc dd h vl vr (𝒱⇒ d n (reflᵖ A) (reflᵖ B) w r)))
  convRT↓ d n {w = w} {B = `∀ B} (⊢↓-∀ dc) h vl vr r =
    ℰ-value d n (reflᵖ (`∀ B)) w (vl ↓ ConcealValue.all)
      (vr ↓ ConcealValue.all) (∀𝒱 d n w (all↓ d n dc h vl vr (𝒱∀ d n w r)))
  convRT↓ d n {w = w} {A = A} ⊢↓-id h vl vr r =
    ℰ-steps? d n (reflᵖ A) w (goodB h) (step (id-conceal vl))
      (step (id-conceal vr)) vl vr r

  -- a function proxy, applied in the world itself
  app↑ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A A′ B B′}
      {c : Conv↓ Δ A′ A} {dd : Conv↑ Δ B B′}
    → Σ ⊢↓ c → Σ ⊢↑ dd → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → funRel d n (reflᵖ A) (reflᵖ B) w δ Vl Vr
    → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (reflᵖ A′) w δ Wl Wr
    → Typedᴿ w (substᵗ (δr δ) A′) Wr
    → ℰ d n (reflᵖ B′) w δ
        ((Vl ↑ rename↑ (toRenameᵗ ηL) (c ↦↑ dd)) · Wl)
        ((Vr ↑ rename↑ (toRenameᵗ ηR) (c ↦↑ dd)) · Wr)
  app↑ d zero {w = w} {B′ = B′} dc dd h vl vr f wl wr a t =
    ℰ-zero d (reflᵖ B′) w
  app↑ d (suc s) {w = w} {ηL} {ηR} {δ} {A} {A′} {B} {B′} {c} {dd} dc ddt h
      {Vl} {Vr} vl vr f {Wl} {Wr} wl wr a t =
    two d s (reflᵖ B′) w (β-reveal-⇒ vl wl) (β-reveal-⇒ vr wr)
      (appCore d s (reflᵖ A) (reflᵖ B) (reflᵖ B′) w vl vr
        (just (reveal (rename↑ (toRenameᵗ ηL) dd)))
        (just (reveal (rename↑ (toRenameᵗ ηR) dd)))
        (typedCon h dc t)
        (convRT↓ d s dc h wl wr
          (𝒱-down d (n≤1+n s) (reflᵖ A′) w (goodB h) a))
        (funRel-down d (n≤1+n s) (reflᵖ A) (reflᵖ B) w f)
        K)
    where
    K : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
      → 𝒱 d k (reflᵖ B) w′ (δ ↑ᴵ e) Ql Qr
      → ℰ d k (reflᵖ B′) w′ (δ ↑ᴵ e)
          (Ql ↑ rename↑ (toRenameᵗ (ρL e)) (rename↑ (toRenameᵗ ηL) dd))
          (Qr ↑ rename↑ (toRenameᵗ (ρS e)) (rename↑ (toRenameᵗ ηR) dd))
    K e {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ (ren↑ e ηL dd Ql) (renR↑ e ηR dd Qr)
        (convRT↑ d k ddt (BoundI-↑ h e) ql qr q)

  app↓ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A A′ B B′}
      {c : Conv↑ Δ A′ A} {dd : Conv↓ Δ B B′}
    → Σ ⊢↑ c → Σ ⊢↓ dd → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → funRel d n (reflᵖ A) (reflᵖ B) w δ Vl Vr
    → ∀ {Wl Wr} → Value Wl → Value Wr → 𝒱 d n (reflᵖ A′) w δ Wl Wr
    → Typedᴿ w (substᵗ (δr δ) A′) Wr
    → ℰ d n (reflᵖ B′) w δ
        ((Vl ↓ rename↓ (toRenameᵗ ηL) (c ↦↓ dd)) · Wl)
        ((Vr ↓ rename↓ (toRenameᵗ ηR) (c ↦↓ dd)) · Wr)
  app↓ d zero {w = w} {B′ = B′} dc dd h vl vr f wl wr a t =
    ℰ-zero d (reflᵖ B′) w
  app↓ d (suc s) {w = w} {ηL} {ηR} {δ} {A} {A′} {B} {B′} {c} {dd} dc ddt h
      {Vl} {Vr} vl vr f {Wl} {Wr} wl wr a t =
    two d s (reflᵖ B′) w (β-conceal-⇒ vl wl) (β-conceal-⇒ vr wr)
      (appCore d s (reflᵖ A) (reflᵖ B) (reflᵖ B′) w vl vr
        (just (conceal (rename↓ (toRenameᵗ ηL) dd)))
        (just (conceal (rename↓ (toRenameᵗ ηR) dd)))
        (typedRev h dc t)
        (convRT↑ d s dc h wl wr
          (𝒱-down d (n≤1+n s) (reflᵖ A′) w (goodB h) a))
        (funRel-down d (n≤1+n s) (reflᵖ A) (reflᵖ B) w f)
        K)
    where
    K : ∀ {w′} (e : w′ ⊒ w) {k} → k ≤ s → ∀ {Ql Qr} → Value Ql → Value Qr
      → 𝒱 d k (reflᵖ B) w′ (δ ↑ᴵ e) Ql Qr
      → ℰ d k (reflᵖ B′) w′ (δ ↑ᴵ e)
          (Ql ↓ rename↓ (toRenameᵗ (ρL e)) (rename↓ (toRenameᵗ ηL) dd))
          (Qr ↓ rename↓ (toRenameᵗ (ρS e)) (rename↓ (toRenameᵗ ηR) dd))
    K e {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ (ren↓ e ηL dd Ql) (renR↓ e ηR dd Qr)
        (convRT↓ d k ddt (BoundI-↑ h e) ql qr q)

  -- a function proxy is a function
  fun↑ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A A′ B B′}
      {c : Conv↓ Δ A′ A} {dd : Conv↑ Δ B B′}
    → Σ ⊢↓ c → Σ ⊢↑ dd → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → funRel d n (reflᵖ A) (reflᵖ B) w δ Vl Vr
    → funRel d n (reflᵖ A′) (reflᵖ B′) w δ
        (Vl ↑ rename↑ (toRenameᵗ ηL) (c ↦↑ dd))
        (Vr ↑ rename↑ (toRenameᵗ ηR) (c ↦↑ dd))
  fun↑ d n {ηL = ηL} {ηR} {A = A} {A′} {B} {B′} {c} {dd} dc ddt h {Vl} {Vr}
      vl vr f {w′} e {n′} le Wl Wr wl wr a t =
    ℰᵍ-map d n′ w′
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d le′ (≤′-trans le′ le) (reflᵖ B′) w″)
      (ℰᵍ-≡
        (cong (_· Wl) (ren↑ e ηL (c ↦↑ dd) (renameᵗᵐ (ρL e) Vl)))
        (cong (_· Wr) (renR↑ e ηR (c ↦↑ dd) (renameᵗᵐ (ρS e) Vr)))
        (app↑ d n′ dc ddt (BoundI-↑ h e)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (funRel-down d (≤′⇒≤ le) (reflᵖ A) (reflᵖ B) w′
            (funRel-mono d n (reflᵖ A) (reflᵖ B) e f))
          wl wr (𝒱≤-cast d le ≤′-refl (reflᵖ A′) w′ a) t))

  fun↓ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A A′ B B′}
      {c : Conv↑ Δ A′ A} {dd : Conv↓ Δ B B′}
    → Σ ⊢↑ c → Σ ⊢↓ dd → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → funRel d n (reflᵖ A) (reflᵖ B) w δ Vl Vr
    → funRel d n (reflᵖ A′) (reflᵖ B′) w δ
        (Vl ↓ rename↓ (toRenameᵗ ηL) (c ↦↓ dd))
        (Vr ↓ rename↓ (toRenameᵗ ηR) (c ↦↓ dd))
  fun↓ d n {ηL = ηL} {ηR} {A = A} {A′} {B} {B′} {c} {dd} dc ddt h {Vl} {Vr}
      vl vr f {w′} e {n′} le Wl Wr wl wr a t =
    ℰᵍ-map d n′ w′
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d le′ (≤′-trans le′ le) (reflᵖ B′) w″)
      (ℰᵍ-≡
        (cong (_· Wl) (ren↓ e ηL (c ↦↓ dd) (renameᵗᵐ (ρL e) Vl)))
        (cong (_· Wr) (renR↓ e ηR (c ↦↓ dd) (renameᵗᵐ (ρS e) Vr)))
        (app↓ d n′ dc ddt (BoundI-↑ h e)
          (renameᵗᵐ-preserves-Value (ρL e) vl)
          (renameᵗᵐ-preserves-Value (ρS e) vr)
          (funRel-down d (≤′⇒≤ le) (reflᵖ A) (reflᵖ B) w′
            (funRel-mono d n (reflᵖ A) (reflᵖ B) e f))
          wl wr (𝒱≤-cast d le ≤′-refl (reflᵖ A′) w′ a) t))

  all↑ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B : Ty (suc Δ)}
      {c : Conv↑ (suc Δ) A B}
    → store-lift Σ ⊢↑ c → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → allPair d n (reflᵖ A) w δ Vl Vr
    → allPair d n (reflᵖ B) w δ (Vl ↑ rename↑ (toRenameᵗ ηL) (`∀↑ c))
        (Vr ↑ rename↑ (toRenameᵗ ηR) (`∀↑ c))
  all↑ d n {w = w} {ηL} {ηR} {δ} {A} {B} {c} dc h {Vl} {Vr} vl vr r =
    allPair-from d n (reflᵖ B) w {δ = δ}
      (λ {w′} e {n′} le (sdesc Xs Ys c₀) wf T₀ eqT B₀ eqB →
        ℰ-pairI (sym eqT)
          (ℰᵍ-≡
            (cong (λ M → M ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) B [ repL Xs c₀ ])
              (ren↑ e ηL (`∀↑ c) (renameᵗᵐ (ρL e) Vl)))
            (cong₂ (λ M C → M ⦂∀ C [ T₀ ])
              (renR↑ e ηR (`∀↑ c) (renameᵗᵐ (ρS e) Vr))
              (pre∀ B (preI (storeIB (BoundI-↑ h e)) (`∀ B)) eqB))
            (inst↑ d n′ dc (BoundI-↑ h e)
              (renameᵗᵐ-preserves-Value (ρL e) vl)
              (renameᵗᵐ-preserves-Value (ρS e) vr)
              (allPair-down d le (reflᵖ A) w′
                (allPair-mono d n (reflᵖ A) e r))
              Xs Ys c₀ wf eqT)))

  inst↑ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B : Ty (suc Δ)}
      {c : Conv↑ (suc Δ) A B}
    → store-lift Σ ⊢↑ c → (h : BoundI Σ w ηL ηR δ)
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → allPair d n (reflᵖ A) w δ Vl Vr
    → ∀ Xs Ys c₀ → WFDesc c₀ → ∀ {Tr} → repR Ys c₀ ≡ ιT w Tr
    → ℰ d n (reflᵖ B) w (extPairI (repL Xs c₀) (ιT w Tr)
          (sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c₀))) δ)
        ((Vl ↑ rename↑ (toRenameᵗ ηL) (`∀↑ c))
          ⦂∀ substᵗ (extsᵗ (δl δ)) B [ repL Xs c₀ ])
        ((Vr ↑ rename↑ (toRenameᵗ ηR) (`∀↑ c))
          ⦂∀ substᵗ (extsᵗ (σI (storeIB h))) B [ Tr ])
  inst↑ d zero {w = w} {B = B} dc h vl vr r Xs Ys c₀ wf hTr =
    ℰ-zero d (reflᵖ B) w
  inst↑ d (suc s) {ηL = ηL} {ηR} {A = A} {B} {c} dc h {Vl} {Vr} vl vr r
      Xs Ys c₀ wf hTr =
    I.instRT (just (reveal cL)) (just (reveal cR))
      (revInst cL vl (sym (extTy ηL (lB h) B)))
      (revInst cR vr (sym (extTy ηR (λ Y → refl) B)))
      K₁
    where
    module I = InstRT d s h vl vr r Xs Ys c₀ wf hTr
    cL = rename↑ (extᵗ (toRenameᵗ ηL)) c
    cR = rename↑ (extᵗ (toRenameᵗ ηR)) c
    K₁ : ∀ {w₂} (e₂ : w₂ ⊒ I.w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k (reflᵖ A) w₂ (I.δsβ ↑ᴵ e₂) Ql Qr
      → ℰ d k (reflᵖ B) w₂ (I.δsβ ↑ᴵ e₂)
          (Ql ↑ rename↑ (toRenameᵗ (ρL e₂)) cL)
          (Qr ↑ rename↑ (toRenameᵗ (ρS e₂)) cR)
    K₁ e₂ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ (renK↑ (ρL e₂) ηL c Ql) (renK↑ (ρS e₂) ηR c Qr)
        (convRT↑ d k dc (BoundI-↑ I.hβ e₂) ql qr q)

  all↓ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B : Ty (suc Δ)}
      {c : Conv↓ (suc Δ) A B}
    → store-lift Σ ⊢↓ c → BoundI Σ w ηL ηR δ
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → allPair d n (reflᵖ A) w δ Vl Vr
    → allPair d n (reflᵖ B) w δ (Vl ↓ rename↓ (toRenameᵗ ηL) (`∀↓ c))
        (Vr ↓ rename↓ (toRenameᵗ ηR) (`∀↓ c))
  all↓ d n {w = w} {ηL} {ηR} {δ} {A} {B} {c} dc h {Vl} {Vr} vl vr r =
    allPair-from d n (reflᵖ B) w {δ = δ}
      (λ {w′} e {n′} le (sdesc Xs Ys c₀) wf T₀ eqT B₀ eqB →
        ℰ-pairI (sym eqT)
          (ℰᵍ-≡
            (cong (λ M → M ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) B [ repL Xs c₀ ])
              (ren↓ e ηL (`∀↓ c) (renameᵗᵐ (ρL e) Vl)))
            (cong₂ (λ M C → M ⦂∀ C [ T₀ ])
              (renR↓ e ηR (`∀↓ c) (renameᵗᵐ (ρS e) Vr))
              (pre∀ B (preI (storeIB (BoundI-↑ h e)) (`∀ B)) eqB))
            (inst↓ d n′ dc (BoundI-↑ h e)
              (renameᵗᵐ-preserves-Value (ρL e) vl)
              (renameᵗᵐ-preserves-Value (ρS e) vr)
              (allPair-down d le (reflᵖ A) w′
                (allPair-mono d n (reflᵖ A) e r))
              Xs Ys c₀ wf eqT)))

  inst↓ : ∀ d n {Σ : TyStore Δ} {w ηL ηR δ} {A B : Ty (suc Δ)}
      {c : Conv↓ (suc Δ) A B}
    → store-lift Σ ⊢↓ c → (h : BoundI Σ w ηL ηR δ)
    → ∀ {Vl Vr} → Value Vl → Value Vr
    → allPair d n (reflᵖ A) w δ Vl Vr
    → ∀ Xs Ys c₀ → WFDesc c₀ → ∀ {Tr} → repR Ys c₀ ≡ ιT w Tr
    → ℰ d n (reflᵖ B) w (extPairI (repL Xs c₀) (ιT w Tr)
          (sem (leafBelowS d (≤′-refl {n}) (sdesc Xs Ys c₀))) δ)
        ((Vl ↓ rename↓ (toRenameᵗ ηL) (`∀↓ c))
          ⦂∀ substᵗ (extsᵗ (δl δ)) B [ repL Xs c₀ ])
        ((Vr ↓ rename↓ (toRenameᵗ ηR) (`∀↓ c))
          ⦂∀ substᵗ (extsᵗ (σI (storeIB h))) B [ Tr ])
  inst↓ d zero {w = w} {B = B} dc h vl vr r Xs Ys c₀ wf hTr =
    ℰ-zero d (reflᵖ B) w
  inst↓ d (suc s) {ηL = ηL} {ηR} {A = A} {B} {c} dc h {Vl} {Vr} vl vr r
      Xs Ys c₀ wf hTr =
    I.instRT (just (conceal cL)) (just (conceal cR))
      (conInst cL vl (sym (extTy ηL (lB h) B)))
      (conInst cR vr (sym (extTy ηR (λ Y → refl) B)))
      K₁
    where
    module I = InstRT d s h vl vr r Xs Ys c₀ wf hTr
    cL = rename↓ (extᵗ (toRenameᵗ ηL)) c
    cR = rename↓ (extᵗ (toRenameᵗ ηR)) c
    K₁ : ∀ {w₂} (e₂ : w₂ ⊒ I.w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k (reflᵖ A) w₂ (I.δsβ ↑ᴵ e₂) Ql Qr
      → ℰ d k (reflᵖ B) w₂ (I.δsβ ↑ᴵ e₂)
          (Ql ↓ rename↓ (toRenameᵗ (ρL e₂)) cL)
          (Qr ↓ rename↓ (toRenameᵗ (ρS e₂)) cR)
    K₁ e₂ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ (renK↓ (ρL e₂) ηL c Ql) (renK↓ (ρS e₂) ηR c Qr)
        (convRT↓ d k dc (BoundI-↑ I.hβ e₂) ql qr q)
