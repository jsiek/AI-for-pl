module proof.LR.Case7Gen where

-- File Charter:
--   * Case 7 into `∀⊑∀` (`MainG`): a left `∀ᶜ c` against a right
--     `gen c′` (embedded as `νᶜ`), X left-only in the source (`∀⊑`),
--     paired in the target.  Example: left `∀ᶜ (id X ↦ id X)` from
--     `∀X.X→X`, right `gen (？X ↦ X!)` from `★→★` to `∀X.X→X`.
--   * At a clause of the target's pair clause (a future w′, new names α
--     and β): the left takes `β-∀•`, the right `β-ν•`,
--     `(W ⟨ νᶜ c ⟩) • —→ ⇑ᵗᵐ W ⟨ c ⟩` (`genStep`).  The producer takes
--     the source's left-only clause in the world `midW w′ np` (w′ with
--     β's binding, and the right scope of `pairW`) at the new name α
--     whose entry is the target's behind a right tag at β (`tagE`), and
--     returns its tag (fix A+).  That world, with α, differs from
--     `pairW w′ np t` only in the tags, which agree pointwise
--     (`proof.LR.TagSwap`).
--   * The induction hypothesis is at the source `gonly Φs` (the source
--     derivation renamed by `toGonly`) and the target `pair Φt`.  Its
--     hypotheses (`hypGen`): the old variables as in
--     `proof.LR.Case7Pair`; at X the base cases:
--       - `genFromBase` (`VarI.genFrom`, the `gen` body's `？β`): the
--         right value is tagged at β (`untagE`), and `tag-untag` takes
--         the tag off; the left's `id α` steps by `β-id`;
--       - `genToBase` (`VarI.genTo`, flipped, the body's `β!`): the right
--         value is tagged at β, a value (`tagE′`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion using (⌈_⌉ˢ; SealEnv; keepˢ; flipˢ; renameᵐ⇝; Sealed;
  kept; sealed⁺; sealed⁻; projVar; tagVar; _‼ˢ_)
import Coercion as C
open import CastTerms using (Term; Value; _⟨_⟩; _•; renameᵗᵐ; ⇑ᵗᵐ; _《_》;
  all; inj; fun; νᵥ; seal; ƛ_; Λ_; $)
open import Reduction using (_—→_; β-∀•; β-ν•; β-id; tag-untag; bind;
  applyStore)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  toRename-id-eq; renameᵗ-wk-eq; renameᵗ-id; StoreRename-wk-bind)
open import proof.TermRename using (renameᵗᵐ-∘)
open import proof.LR.WorldProps using (⊒-trans; pairW⊒; renameEntry-∘;
  renameTag-∘; ∘↪-idˡ; ∘↪-idʳ; renameTy-id; renameTy-∘; coh-step;
  Step1-grows)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰ-resp; Typedᴿ-≡; entry-≡)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; ℰ-down;
  Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-steps?; stay; step)
open import proof.LR.IdentityCast using (toℰ; fromℰ)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★; RenI; rl≡;
  rr≡; rleaf; RenI-↑; 𝒱-ren; ren-ty)
open import proof.LR.PrecisionSubst using (CRen; ρl; ρr; ren↔; renOnly; renRv;
  renᵖ)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; agree-ren; agree-flip; ren-≅; irr; hrefl; ≅-sym)
open import proof.LR.CastSubst using (ig-gen)
open import proof.LR.CastLemma using (okR; igR; sealok-bind; rvN-pair)
open import proof.LR.CastLemma using (CastCase; CastHyp; sL; sR; σR; eL;
  eR; ls; starFree; starFreeR; var; varF; srcI; castˢ; EnvAt; envAt;
  evE; evC; keepE; keepC; sealE; atE; VarI; CastRel; CastRel-map;
  ★⊑★-at; toW; fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ; CastHyp-↑; ren≡★; _⟪_⟫;
  only≢★; ℰ-conv; 𝒱-at)
open import proof.LR.CastCases2 using (castRen; ℰ-both)
open import proof.LR.Case7Body using (wkAt; extEnvAt; extAgree; 𝒱→only;
  pair→𝒱; Typedᴿ-only)
open import proof.LR.Case7Pair using (δBP; δTP; δBP≈; PreB-pair)
open import proof.LR.TagSwap using (swapW; ℰ-swap)

------------------------------------------------------------------------
-- The new name's source entry: the target's behind a right tag
------------------------------------------------------------------------

tagE : ∀ {ΘL ΘR} → Entry ΘL ΘR → TyVar ΘR → Entry ΘL ΘR
tagE (seals X Xs Ys c) β = seals X Xs (rtag β ∷ Ys) c

-- its right values have type `★`
onlyTag : ∀ {ΘL ΘR} {β : TyVar ΘR} {R} {E : Entry (suc ΘL) ΘR}
  → PairEntry β R E → OnlyEntry (tagE E β)
onlyTag (pair-entry wf eq) = only-entry wf tt

------------------------------------------------------------------------
-- Tagged right values
------------------------------------------------------------------------

-- the right's untag, at any variable whose store name reads as β
Untag : (w : World) → TyVar (ΔR w) → Term (storeR w) → Term (storeR w)
  → Set
Untag w β Vr W = ∀ {ν : Env∼ (storeR w)} {X} (s : ν ⊢★∼ ＇ X)
  → toRenameᵗ (ιʷ w) X ≡ β
  → Vr ⟨ C.？_ ⦃ ＇ X ⦄ ⦃ s ⦄ (C.id (＇ X)) ⦃ nonstar-X ⦄ ⟩ —→ W

untagStep : ∀ {Θ} {μ ν : Env∼ Θ} {Y X} {W : Term Θ} (g : μ ⊢ ＇ Y ∼★)
    (s : ν ⊢★∼ ＇ X) → Y ≡ X → Value W
  → W ⟨ C._! ⦃ ＇ Y ⦄ ⦃ g ⦄ (C.id (＇ Y)) ⦃ nonstar-X ⦄ ⟩
      ⟨ C.？_ ⦃ ＇ X ⦄ ⦃ s ⦄ (C.id (＇ X)) ⦃ nonstar-X ⦄ ⟩ —→ W
untagStep g s refl vW = tag-untag ⦃ ＇ _ ⦄ ⦃ g ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ vW

-- a right value peeled at a tag
untagW : ∀ (w : World) {β : TyVar (ΔR w)} {R}
    {P : Term (storeR w) → Set₁} {Vr}
  → Value Vr → peelW (ιʷ w) (rtag β) R P Vr
  → Σ[ W ∈ Term (storeR w) ] (Value W × Untag w β Vr W × P W)
untagW w (ƛ N) ()
untagW w (Λ v) ()
untagW w ($ κ) ()
untagW w (_《_》 {V = W} vW
    (inj ⦃ Gᵍ = ＇ Y ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r) =
  W , vW ,
  (λ s eX → untagStep g s
    (toRenameᵗ-injective (ιʷ w) (trans eY (sym eX))) vW) ,
  r
untagW w (vW 《 inj ⦃ Gᵍ = ‵ ι ⦄ 》) (() , r)
untagW w (vW 《 inj ⦃ Gᵍ = ★⇒★ ⦄ 》) (() , r)
untagW w (vW 《 inj ⦃ Gᵍ = ∀★ ⦄ 》) (() , r)
untagW w (vW 《 fun 》) (() , r)
untagW w (vW 《 all 》) (() , r)
untagW w (vW 《 νᵥ ne gs 》) (() , r)
untagW w (vW 《 seal 》) (() , r)

-- under the left seals
untagL : ∀ d n (w : World) g (Xs : List (TyVar (ΔL w)))
    {β : TyVar (ΔR w)} {Ys c} {V : Term (ΔL w)} {Vr}
  → Value V → Value Vr → peelL d n w g Xs (rtag β ∷ Ys) c V Vr
  → Σ[ W ∈ Term (storeR w) ]
      (Value W × Untag w β Vr W × peelL d n w g Xs Ys c V W)
untagL d n w g [] v vr r = untagW w vr r
untagL d n w g (X ∷ Xs) (ƛ N) vr ()
untagL d n w g (X ∷ Xs) (Λ v) vr ()
untagL d n w g (X ∷ Xs) ($ κ) vr ()
untagL d n w g (X ∷ Xs) (v 《 i 》) vr (is , r) =
  proj₁ u , proj₁ (proj₂ u) , proj₁ (proj₂ (proj₂ u)) ,
  (is , proj₂ (proj₂ (proj₂ u)))
  where
  u = untagL d n w g Xs v vr r

-- an entry with a tag outside a right wrapper, untagged
untagE : ∀ d n (w : World) {X Xs β W₁ Ys c} {Vl : Term (ΔL w)} {Vr}
  → Value Vl → Value Vr
  → entry d n w (seals X Xs (rtag β ∷ W₁ ∷ Ys) c) Vl Vr
  → Σ[ W ∈ Term (storeR w) ]
      (Value W × Untag w β Vr W
       × entry d n w (seals X Xs (W₁ ∷ Ys) c) Vl W)
untagE d n w (ƛ N) vr ()
untagE d n w (Λ v) vr ()
untagE d n w ($ κ) vr ()
untagE ≺ n w {Xs = Xs} (v 《 i 》) vr (is , r) =
  proj₁ u , proj₁ (proj₂ u) , proj₁ (proj₂ (proj₂ u)) ,
  (is , proj₂ (proj₂ (proj₂ u)))
  where
  u = untagL ≺ n w later Xs v vr r
untagE ≻ n w {Xs = Xs} (v 《 i 》) vr (is , r) =
  proj₁ u , proj₁ (proj₂ u) , proj₁ (proj₂ (proj₂ u)) ,
  (is , proj₂ (proj₂ (proj₂ u)))
  where
  u = untagL ≻ n w later Xs v vr r

-- the tag added under the left seals
tagL : ∀ d n (w : World) g (Xs : List (TyVar (ΔL w)))
    {β : TyVar (ΔR w)} {Ys c} {μ : Env∼ (storeR w)} {Y}
    (g′ : μ ⊢ ＇ Y ∼★) → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {V : Term (ΔL w)} {Vr}
  → Value V → peelL d n w g Xs Ys c V Vr
  → peelL d n w g Xs (rtag β ∷ Ys) c V
      (Vr ⟨ C._! ⦃ ＇ Y ⦄ ⦃ g′ ⦄ (C.id (＇ Y)) ⦃ nonstar-X ⦄ ⟩)
tagL d n w g [] g′ eY v r = eY , r
tagL d n w g (X ∷ Xs) g′ eY (ƛ N) ()
tagL d n w g (X ∷ Xs) g′ eY (Λ v) ()
tagL d n w g (X ∷ Xs) g′ eY ($ κ) ()
tagL d n w g (X ∷ Xs) g′ eY (v 《 i 》) (is , r) =
  is , tagL d n w g Xs g′ eY v r

tagE′ : ∀ d n (w : World) {X Xs β W₁ Ys c} {μ : Env∼ (storeR w)} {Y}
    (g′ : μ ⊢ ＇ Y ∼★) → toRenameᵗ (ιʷ w) Y ≡ β
  → ∀ {Vl : Term (ΔL w)} {Vr}
  → Value Vl → entry d n w (seals X Xs (W₁ ∷ Ys) c) Vl Vr
  → entry d n w (seals X Xs (rtag β ∷ W₁ ∷ Ys) c) Vl
      (Vr ⟨ C._! ⦃ ＇ Y ⦄ ⦃ g′ ⦄ (C.id (＇ Y)) ⦃ nonstar-X ⦄ ⟩)
tagE′ d n w g′ eY (ƛ N) ()
tagE′ d n w g′ eY (Λ v) ()
tagE′ d n w g′ eY ($ κ) ()
tagE′ ≺ n w {Xs = Xs} g′ eY (v 《 i 》) (is , r) =
  is , tagL ≺ n w later Xs g′ eY v r
tagE′ ≻ n w {Xs = Xs} g′ eY (v 《 i 》) (is , r) =
  is , tagL ≻ n w later Xs g′ eY v r

------------------------------------------------------------------------
-- The base cases at the `gen` variable
------------------------------------------------------------------------

-- `？β` against the left's `id α`: the right's `tag-untag`
genFromBase : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} (w : World)
    {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ΘL ΘR}
    {σL : suc ΘL ↪ᵗ ΔL w} {σR : ΘR ↪ᵗ ΔR w} {E : Entry (suc ΘL) ΘR}
    {β : TyVar ΘR} {R} → PairEntry β R E
  → leaf δs zero ≡ renameEntry σL σR (tagE E β)
  → leaf δt zero ≡ renameEntry σL σR E
  → ∀ {μ : Env∼ (ΔL w)} {Y} {νE νC : Env∼ (storeR w)} (s : SealEnv νE νC)
      {X u v} (x : Sealed u v) (eq : u ≡ ★∼X) (νX : νC ‼ X ≡ v)
  → v ≡ ★∼X → toRenameᵗ (ιʷ w) X ≡ toRenameᵗ σR β
  → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
      (X⊑Y (↔-here {Φ = Φt})) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ projVar s x eq νX (id (＇ X)) nonstar-X ⟩)
genFromBase d k w (pair-entry wf eR) ls≡ lt≡ s kept eq νX vX eα vl vr a =
  ℰ-steps? d k (X⊑Y ↔-here) w (step (β-id vl))
    (step (proj₁ (proj₂ (proj₂ u)) (★∼Xᵍ (trans νX eq)) eα)) vl
    (proj₁ (proj₂ u))
    (to (𝒱-XY d k ↔-here w)
      (entry-≡ d k w (sym lt≡) (proj₂ (proj₂ (proj₂ u)))))
  where
  u = untagE d k w vl vr
    (entry-≡ d k w ls≡ (from (𝒱-X★ d k only-gonly-here w) a))
genFromBase d k w pe ls≡ lt≡ s sealed⁻ eq νX () eα
genFromBase d k w pe ls≡ lt≡ s sealed⁺ () νX vX eα

-- `β!` against the left's `id α`: the right is a value tagged at β
genToBase : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} (w : World)
    {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ΘL ΘR}
    {σL : suc ΘL ↪ᵗ ΔL w} {σR : ΘR ↪ᵗ ΔR w} {E : Entry (suc ΘL) ΘR}
    {β : TyVar ΘR} {R} → PairEntry β R E
  → leaf δs zero ≡ renameEntry σL σR E
  → leaf δt zero ≡ renameEntry σL σR (tagE E β)
  → ∀ {μ : Env∼ (ΔL w)} {Y} {νE νC : Env∼ (storeR w)} (s : SealEnv νE νC)
      {X u v} (x : Sealed u v) (eq : u ≡ X∼★) (νX : νC ‼ X ≡ v)
  → v ≡ X∼★ → toRenameᵗ (ιʷ w) X ≡ toRenameᵗ σR β
  → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
      (X⊑★ (only-gonly-here {Φ = Φt})) w δs δt
      (λ V → V ⟨ C.id {μ = μ} (＇ Y) ⟩)
      (λ V → V ⟨ tagVar s x eq νX (id (＇ X)) nonstar-X ⟩)
genToBase d k w (pair-entry wf eR) ls≡ lt≡ s {X = X} kept eq νX vX eα vl vr
    a =
  ℰ-steps? d k (X⊑★ only-gonly-here) w (step (β-id vl)) stay vl
    (vr 《 inj ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (trans νX eq) ⦄ ⦃ nonstar-X ⦄ 》)
    (to (𝒱-X★ d k only-gonly-here w)
      (entry-≡ d k w (sym lt≡)
        (tagE′ d k w (X∼★ᵍ (trans νX eq)) eα vl
          (entry-≡ d k w ls≡ (from (𝒱-XY d k ↔-here w) a)))))
genToBase d k w pe ls≡ lt≡ s sealed⁺ eq νX () eα
genToBase d k w pe ls≡ lt≡ s sealed⁻ () νX vX eα

------------------------------------------------------------------------
-- VarI under the `gen` variable
------------------------------------------------------------------------

-- the casts of the old variables, along an environment that agrees with
-- its extension
module Side {Δ Θ} {μ₁ : Env∼ Δ} {μ₂ : Env∼ (suc Δ)} {ν₁ ν₂ νC : Env∼ Θ}
    {σ₁ : Δ ⇒ˢ Θ} {σ₂ : suc Δ ⇒ˢ Θ} {s₁ : SubstEnv∼ μ₁ ν₁ σ₁}
    {s₂ : SubstEnv∼ μ₂ ν₂ σ₂} (e₁ : SealEnv ν₁ νC) (e₂ : SealEnv ν₂ νC)
    (a : Agree suc s₁ s₂) where

  self≡ : ∀ Z V → castˢ e₁ (SubstEnv∼.self s₁ Z) V
    ≡ castˢ e₂ (SubstEnv∼.self s₂ (suc Z)) V
  self≡ Z V = ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (aself a Z))

  to≡ : ∀ Z {u} (eq₂ : μ₂ ‼ suc Z ≡ u) (eq₁ : μ₁ ‼ Z ≡ u) t V
    → castˢ e₁ (toW s₁ Z eq₁ t) V ≡ castˢ e₂ (toW s₂ (suc Z) eq₂ t) V
  to≡ Z eq₂ eq₁ t V = ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (toW-≅ a Z eq₂ eq₁ t))

  from≡ : ∀ Z {u} (eq₂ : μ₂ ‼ suc Z ≡ u) (eq₁ : μ₁ ‼ Z ≡ u) t V
    → castˢ e₁ (fromW s₁ Z eq₁ t) V ≡ castˢ e₂ (fromW s₂ (suc Z) eq₂ t) V
  from≡ Z eq₂ eq₁ t V =
    ≅ᶜ-⟨⟩ˢ V e₁ e₂ refl (≅-sym (fromW-≅ a Z eq₂ eq₁ t))

-- the old variables' relations, between an interpretation and its
-- extension by one variable on both sides
module Old (d : Dir) (w : World) {Δ Δ′}
    {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂ : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)}
    (lv : ∀ Z → leaf δ₁ Z ≡ leaf δ₂ (suc Z)) where

  dnP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m V V′}
    → 𝒱 d m (X⊑Y x₂) w δ₂ V V′ → 𝒱 d m (X⊑Y x₁) w δ₁ V V′
  dnP x₁ x₂ a = to (𝒱-XY d _ x₁ w)
    (entry-≡ d _ w (sym (lv _)) (from (𝒱-XY d _ x₂ w) a))

  dnO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m V V′}
    → 𝒱 d m (X⊑★ o₂) w δ₂ V V′ → 𝒱 d m (X⊑★ o₁) w δ₁ V V′
  dnO o₁ o₂ a = to (𝒱-X★ d _ o₁ w)
    (entry-≡ d _ w (sym (lv _)) (from (𝒱-X★ d _ o₂ w) a))

  upP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑Y x₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑Y x₂) w′ (δ₂ ↑ᴵ e) V V′
  upP x₁ x₂ w′ e a = to (𝒱-XY d _ x₂ w′)
    (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lv _))
      (from (𝒱-XY d _ x₁ w′) a))

  upO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑★ o₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑★ o₂) w′ (δ₂ ↑ᴵ e) V V′
  upO o₁ o₂ w′ e a = to (𝒱-X★ d _ o₂ w′)
    (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lv _))
      (from (𝒱-X★ d _ o₁ w′) a))

-- X left-only in the source (`gonly`), paired in the target; the right
-- binder is `gen`'s (mode `★∼X`)
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (genᵐ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = Old d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = Old d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    module L = Side eL₁ eL₂ aL
    module R = Side eR₁ eR₂ aR

  VarI-extG : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
         (X⊑Y (↔-here {Φ = Φt})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (fromW sR₂ zero refl from★-dynamic)))
    → VarI (gonly Φs) (pair Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (↔-pair x′)
      k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (L.self≡ Z) (R.self≡ Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extG v new) (↔-gonly {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (L.self≡ Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extG v new) (only-gonly {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upO o′ (only-pair o′))
      (L.self≡ Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (λ w′ e a → ★⊑★-at d _ w′ a)
      (L.to≡ Z eq eq t) (R.to≡ Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extG v new) only-gonly-here refl ()
  VarI.toO (VarI-extG v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (λ w′ e a → ★⊑★-at d _ w′ a)
      (L.to≡ Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extG v new) ↔-here refl ()
  VarI.fromP (VarI-extG v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (T.upP x (↔-pair x))
      (L.from≡ Z eq eq t) (R.from≡ Y′ eq′ eq′ t′)
      (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extG v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (T.upO o (only-pair o))
      (L.from≡ Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upO o (only-pair o))
      (L.self≡ Z) (R.to≡ Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extG v new) only-gonly-here ↔-here refl from★-dynamic
      k =
    new k
  VarI.genFrom (VarI-extG v new) (only-gonly {X = Z} o) (↔-pair {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upP x (↔-pair x))
      (L.self≡ Z) (R.from≡ Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

-- the same flipped: X paired in the source, left-only (`gonly`) in the
-- target; the right binder has the flipped mode `X∼★`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (instᵐ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = Old d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = Old d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    module L = Side eL₁ eL₂ aL
    module R = Side eR₁ eR₂ aR

  VarI-extGF : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
         (X⊑★ (only-gonly-here {Φ = Φt})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
         (castˢ eR₂ (toW sR₂ zero refl to★-dynamic)))
    → VarI (pair Φs) (gonly Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (↔-gonly x′)
      k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-gonly x′))
      (L.self≡ Z) (R.self≡ Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extGF v new) (↔-pair {X = Z} x) (↔-gonly x′) k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upP x′ (↔-gonly x′))
      (L.self≡ Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extGF v new) (only-pair {X = Z} o) (only-gonly o′) k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upO o′ (only-gonly o′))
      (L.self≡ Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extGF v new) ↔-here refl ()
  VarI.toP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (λ w′ e a → ★⊑★-at d _ w′ a)
      (L.to≡ Z eq eq t) (R.to≡ Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extGF v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-pair o)) (λ w′ e a → ★⊑★-at d _ w′ a)
      (L.to≡ Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extGF v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (T.upP x (↔-gonly x))
      (L.from≡ Z eq eq t) (R.from≡ Y′ eq′ eq′ t′)
      (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extGF v new) only-gonly-here refl ()
  VarI.fromO (VarI-extGF v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (T.upO o (only-gonly o))
      (L.from≡ Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extGF v new) ↔-here only-gonly-here refl to★-dynamic
      k =
    new k
  VarI.genTo (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (only-gonly o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-pair x)) (T.upO o (only-gonly o))
      (L.self≡ Z) (R.to≡ Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extGF v new) (only-pair {X = Z} o)
      (↔-gonly {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-pair o)) (T.upP x (↔-gonly x))
      (L.self≡ Z) (R.from≡ Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- Environments under `gen`, read in a future
------------------------------------------------------------------------

-- the `gen` extension has the environment's casts, shifted
agree-gen : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = genᵐ νE} suc (λ Y → refl) s)
      (gen-SubstEnv∼ s)
aself (agree-gen s) X = hrefl
ato (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-gen s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

module _ {Θ Θ′} {νE νC : Env∼ Θ} {ρ : suc Θ ↪ᵗ Θ′} (π : Θ ↪ᵗ Θ′)
    (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (genᵐ νE) (genᵐ νC)) where

  genEnvAt : EnvAt π νE νC
  genEnvAt = envAt
    (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
    (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
    (sealE k)

  genAgree : ∀ {Δ} {μ : Env∼ Δ} {σ} (s : SubstEnv∼ μ νE σ)
    → Agree suc (atE genEnvAt s) (atE k (gen-SubstEnv∼ s))
  genAgree s = agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ)
    (toRenameᵗ π) (λ Y → refl) (keepE k) (keepE genEnvAt) refl hπ
    (agree-gen s)

------------------------------------------------------------------------
-- The hypotheses under `gen`
------------------------------------------------------------------------

module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d} {w : World}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w)
    (t : Tag (suc (ΔL w)) (ΔRᴺ np)) where

  private
    W₀ : World
    W₀ = pairW w np t

    eP : W₀ ⊒ w
    eP = pairW⊒ w np t

  -- the source's entries: the new name's is the target's behind a tag
  lsG : TyVar (suc Δ) → Entry (suc (ΔL w)) (ΔRᴺ np)
  lsG zero = tagE (entryᴺ np) (βᴺ np)
  lsG (suc Z) = renameEntry wk↪ᵗ (ρᴺ np) (ls h Z)

  hypGen : CastHyp (gonly Φs) (pair Φt) d W₀ (δBP h np t) (extᵐ ν)
    (genᵐ ν′)
  hypGen = record
    { sL = ext-SubstEnv∼ (sL h)
    ; eL = keepˢ (eL h)
    ; σR = extsᵗ (σR h)
    ; sR = gen-SubstEnv∼ (sR h)
    ; eR = keepˢ (eR h)
    ; ls = lsG
    ; starFree = λ
        { zero ne eq → ne refl
        ; (suc Z) ne eq → starFree h Z ne (ren≡★ suc eq) }
    ; starFreeR = λ
        { zero ne ()
        ; (suc Y) ne eq → starFreeR h Y ne (ren≡★ suc eq) }
    ; okR = sealok-bind (okR h)
    ; igR = ig-gen (igR h)
    ; rvN = λ { (inj₁ (rv-gonly y)) → rvN-pair h np t ★∼X (inj₁ y)
              ; (inj₂ (rv-pair y)) → rvN-pair h np t ★∼X (inj₂ y) }
    ; var = λ e‴ kL kR → V.var₂ e‴ kL kR
    ; varF = λ e‴ kL kR → V.varF₂ e‴ kL kR
    }
    where
    module V {w‴} (e‴ : w‴ ⊒ W₀)
        (kL : EnvAt (ρL e‴) (extᵐ (CastHyp.νL h)) (extᵐ (CastHyp.νCL h)))
        (kR : EnvAt (ρS e‴) (genᵐ (CastHyp.νR h)) (genᵐ (CastHyp.νCR h)))
      where

      E : w‴ ⊒ w
      E = ⊒-trans e‴ eP

      kL₁ = extEnvAt (ρL E) (wkAt (ρL e‴)) kL
      kR₁ = genEnvAt (ρS E) (wkAt (ρS e‴)) kR
      aL = extAgree (ρL E) (wkAt (ρL e‴)) kL (sL h)
      aR = genAgree (ρS E) (wkAt (ρS e‴)) kR (sR h)

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E) Z
        ≡ leaf ((δBP h np t ⟪ lsG ⟫) ↑ᴵ e‴) (suc Z)
      lvs Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (ls h Z))

      lvt : ∀ Z → leaf (δ ↑ᴵ E) Z ≡ leaf (δBP h np t ↑ᴵ e‴) (suc Z)
      lvt Z = sym (renameEntry-∘ (ρL e‴) wk↪ᵗ (ρR e‴) (ρᴺ np) (leaf δ Z))

      -- β's store name, read in w‴
      π0 = toRenameᵗ (ρS e‴) zero

      eα : toRenameᵗ (ιʷ w‴) π0 ≡ toRenameᵗ (ρR e‴) (βᴺ np)
      eα = sym (coh e‴ zero)

      fT : flipᵐ (evC kR) ‼ π0 ≡ X∼★
      fT = trans (flipᵐ-‼ (evC kR) π0) (cong flipVar∼ (keepC kR zero))

      var₂ = VarI-extG d w‴ lvs lvt aL aR (var h E kL₁ kR₁)
        (λ k → genFromBase d k w‴ (entry-ok np) refl refl (sealE kR)
          (sealE kR ‼ˢ π0) _ refl (keepC kR zero) eα)

      varF₂ = VarI-extGF d w‴ lvt lvs (agree-flip aL) (agree-flip aR)
        (varF h E kL₁ kR₁)
        (λ k → genToBase d k w‴ (entry-ok np) refl refl
          (flipˢ (sealE kR)) (flipˢ (sealE kR) ‼ˢ π0) _ refl fT eα)

------------------------------------------------------------------------
-- The right's step, preimages, typing, worlds
------------------------------------------------------------------------

private
  ⌈left⌉ : ∀ {Θ} {μ ν : Env∼ Θ} {A A′ B} (E : A ≡ A′) (c : μ ⊢ A ∼ B)
      (s : SealEnv μ ν) (Q : Term Θ)
    → Q ⟨ ⌈ subst-left-∼ E c ⌉ˢ s ⟩ ≡ Q ⟨ ⌈ c ⌉ˢ s ⟩
  ⌈left⌉ refl c s Q = refl

  —→-≡ : ∀ {Θ} {M N N′ : Term Θ} → M —→ N → N ≡ N′ → M —→ N′
  —→-≡ st refl = st

-- `β-ν•` at a right `gen` cast at a value
genStep : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} {D : Ty (suc Δ′)}
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) {Φs : Corr Δ Δ′} {A}
    (Anv : NonVar A) (p₁ : only Φs ⊢ A ⊑ C′) {Θ} {νR νC : Env∼ Θ}
    {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ) (e : SealEnv νR νC)
    {V : Term Θ}
  → Value V
  → castˢ e (subst∼ s ((gen c′) C≢★)) V •
    —→ castˢ (keepˢ e) (subst∼ (gen-SubstEnv∼ s) c′) (⇑ᵗᵐ V)
genStep {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e v
    with substᵗ σ C′ ≟Ty ★
genStep {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s e v | yes eq =
  ⊥-elim (only≢★ σ p₁ Anv C≢★ eq)
genStep {C′ = C′} ⦃ Dnv ⦄ ⦃ zD ⦄ c′ C≢★ Anv p₁ {σ = σ} s e {V} v
    | no ne =
  —→-≡
    (β-ν• ⦃ Bnv = substNonVar (extsᵗ σ) Dnv ⦄
      ⦃ z∈B = subst-∈ᵗ zD var-∈ ⦄ v ne)
    (⌈left⌉ (substᵗ-shift σ C′) (subst∼ (gen-SubstEnv∼ s) c′) (keepˢ e)
      (⇑ᵗᵐ V))

-- a preimage under a binder that the type does not use
PreB-∀⇑ : ∀ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ : Δ′ ⇒ˢ storeR w} {C}
  → PreB w ρ σ C → PreB w ρ σ (`∀ (⇑ᵗ C))
pre≡ (PreB-∀⇑ {w = w} {ρ} {σ} {C} pb) =
  cong `∀ (trans (substᵗ-shift ρ C)
    (trans (cong ⇑ᵗ (pre≡ pb))
      (trans (sym (renameᵗ-shift (toRenameᵗ (ιʷ w)) (substᵗ σ C)))
        (cong (renameᵗ (extᵗ (toRenameᵗ (ιʷ w))))
          (sym (substᵗ-shift σ C))))))

-- typing does not read the tags
Typedᴿ-swap : ∀ (w : World) {tg T M} → Typedᴿ w T M
  → Typedᴿ (swapW w tg) T M
Typedᴿ-swap w (typedᴿ T₀ eq tM) = typedᴿ T₀ eq tM

-- w with the right name β only: the scopes and stores of `pairW w np`
midW : (w : World) → NewPair w → World
midW w np = mkWorld (ΔL w) (ΔRᴺ np)
  (λ X → renameTag id↪ᵗ (ρᴺ np) (tag w X)) (suc (storeR w)) (preᴺ np)
  (applyStore (bind (Ar np)) (ΣR w))

midW⊒ : ∀ (w : World) (np : NewPair w) → midW w np ⊒ w
midW⊒ w np =
  ext id↪ᵗ (ρᴺ np) wk↪ᵗ (coh-step (stepᴺ np)) (Step1-grows (stepᴺ np))
    (λ X → cong (λ Y → renameTag id↪ᵗ (ρᴺ np) (tag w Y))
      (toRename-id-eq X))
    StoreRename-wk-bind

-- the source's left-only variable, read as `gen`'s orphan
toGonly : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → CRen (only Φ) (gonly Φ)
ρl toGonly X = X
ρr toGonly Y = suc Y
ren↔ toGonly (↔-only x) = ↔-gonly x
renOnly toGonly only-here = only-gonly-here
renOnly toGonly (only-only o) = only-gonly o
renRv toGonly (rv-only y) = rv-gonly y

------------------------------------------------------------------------
-- Case 7 into `∀⊑∀`
------------------------------------------------------------------------

module MainG {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
  where

  Ll : Term (ΔL w)
  Ll = castˢ (eL h) (subst∼ (sL h) (∀ᶜ c)) Vl

  Rr : Term (storeR w)
  Rr = castˢ (eR h) (subst∼ (sR h) ((gen c′) C≢★)) Vr

  -- the source derivation, X left-only and the right's Y an orphan
  pg : gonly Φs ⊢ A ⊑ ⇑ᵗ C′
  pg = subst (λ A₀ → gonly Φs ⊢ A₀ ⊑ ⇑ᵗ C′) (renameᵗ-id A)
    (renᵖ toGonly p₁)

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n) (np : NewPair w′)
    where

    h′ = CastHyp-↑ h e
    Vl′ = renameᵗᵐ (ρL e) Vl
    Vr′ = renameᵗᵐ (ρS e) Vr
    vr′ = renameᵗᵐ-preserves-Value (ρS e) vr

    -- the hypothesis's clause: in w′ with β, at the new name α whose
    -- entry is the target's behind a tag at β
    w₁ = midW w′ np

    e₁ : w₁ ⊒ w
    e₁ = ⊒-trans (midW⊒ w′ np) e

    noH : NewOnly w₁
    noH = newOnly (tagE (entryᴺ np) (βᴺ np)) (onlyTag (entry-ok np))

    tr = 𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp) e₁ le noH

    t : Tag (suc (ΔL w′)) (ΔRᴺ np)
    t = proj₁ tr

    W₀ = pairW w′ np t
    h₂ = hypGen h′ np t

    δH : Interp (suc Δ) Δ′ (suc (ΔL w′)) (ΔRᴺ np)
    δH = extOnlyI (＇ zero) (entryᴼ noH) ((srcI h ↑ᴵ e₁) ↑ᴼ noH)

    -- the two worlds' tags agree
    tagEq : ∀ X → tag (onlyW w₁ noH t) X ≡ newTags w′ (ρᴺ np) t X
    tagEq zero = refl
    tagEq (suc X) =
      trans (renameTag-∘ wk↪ᵗ id↪ᵗ id↪ᵗ (ρᴺ np) (tag w′ X))
        (cong₂ (λ πL πR → renameTag πL πR (tag w′ X)) (∘↪-idʳ wk↪ᵗ)
          (∘↪-idˡ (ρᴺ np)))

    -- the hypothesis's interpretation is the source's, along `toGonly`
    RI : RenI (toGonly {Φ = Φs}) δH (srcI h₂)
    rl≡ RI zero = refl
    rl≡ RI (suc X) =
      trans (renameᵗ-wk-eq _)
        (cong (λ π → ⇑ᵗ (renameᵗ (toRenameᵗ π) (δl δ X))) (∘↪-idˡ (ρL e)))
    rr≡ RI Y =
      trans (renameTy-id _) (sym (renameTy-∘ (ρᴺ np) (ρR e) (δr δ Y)))
    rleaf RI zero = refl
    rleaf RI (suc X) =
      trans (renameEntry-∘ wk↪ᵗ (id↪ᵗ ∘↪ ρL e) id↪ᵗ (ρᴺ np ∘↪ ρR e) (ls h X))
        (trans (cong₂ (λ πL πR → renameEntry πL πR (ls h X))
            (cong (wk↪ᵗ ∘↪_) (∘↪-idˡ (ρL e))) (∘↪-idˡ (ρᴺ np ∘↪ ρR e)))
          (sym (renameEntry-∘ wk↪ᵗ (ρL e) (ρᴺ np) (ρR e) (ls h X))))

    eqL : renameᵗᵐ (ρL e₁) Vl • ≡ Vl′ •
    eqL = cong (λ π → renameᵗᵐ π Vl •) (∘↪-idˡ (ρL e))

    eqR : renameᵗᵐ (ρS e₁) Vr ≡ ⇑ᵗᵐ Vr′
    eqR = sym (renameᵗᵐ-∘ wk↪ᵗ (ρS e) Vr)

    typedH : Typedᴿ W₀ (substᵗ (δr (srcI h₂)) (⇑ᵗ C′)) (⇑ᵗᵐ Vr′)
    typedH =
      subst (Typedᴿ W₀ (substᵗ (δr (srcI h₂)) (⇑ᵗ C′))) eqR
        (Typedᴿ-swap (onlyW w₁ noH t)
          (Typedᴿ-≡ (sym (ren-ty (toGonly {Φ = Φs}) C′ RI))
            (Typedᴿ-only (CastHyp-↑ h e₁) noH t {B = C′}
              (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e₁)) (δr δ) C′)
                (Typedᴿ-mono e₁ (proj₁ hyp))))))

    conv : ∀ {m} w″ (e″ : w″ ⊒ W₀) {V V′}
      → 𝒱 d m p₁ w″ (δH ↑ᴵ e″) V V′ → 𝒱 d m pg w″ (srcI h₂ ↑ᴵ e″) V V′
    conv w″ e″ a =
      𝒱-at d _ (renameᵗ-id A) refl (renᵖ toGonly p₁) pg w″
        (to (𝒱-ren d _ toGonly p₁ w″ (RenI-↑ RI e″)) a)

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s pg W₀ (srcI h₂) (Vl′ •) (⇑ᵗᵐ Vr′)
    clauseH {s} s≤ =
      ℰᵍ-≡ eqL eqR
        (ℰ-conv d s p₁ pg W₀ conv
          (ℰ-down d s≤ p₁ W₀
            (ℰ-swap d n′ p₁ (onlyW w₁ noH t) tagEq
              (toℰ d le p₁ (onlyW w₁ noH t) (proj₂ tr)))))

    preC₂ : PreB W₀ (δr (δBP h′ np t)) (extsᵗ (σR h′)) (⇑ᵗ C′)
    preC₂ = PreB-pair h′ np t (PreB-∀⇑ (PreB-↑ preC e))

    preA₂ : PreB W₀ (δr (δBP h′ np t)) (extsᵗ (σR h′)) D
    preA₂ = PreB-pair h′ np t (PreB-↑ preA e)

    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ W₀) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k pg w″ (srcI h₂ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (srcI h₂ ↑ᴵ e″)) (⇑ᵗ C′)) Qr
      → ℰ d k r₁ w″ (δBP h′ np t ↑ᴵ e″)
          (Ql ⟨ renameᵐ⇝ (ρL e″) (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂)) ⟩)
          (Qr ⟨ renameᵐ⇝ (ρS e″) (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂)) ⟩)
    K s≤ {w″} e″ {k} k≤ {Ql} {Qr} ql qr q tq =
      ℰᵍ-≡ (sym (castRen (ρL e″) (sL h₂) (eL h₂) c Ql))
        (sym (castRen (ρS e″) (sR h₂) (eR h₂) c′ Qr))
        (ih d k pg r₁ w″ (CastHyp-↑ h₂ e″) (PreB-↑ preC₂ e″)
          (PreB-↑ preA₂ e″) ql qr (tq , q))

    core : ∀ {s} → s ≤ n′
      → ℰ d s r₁ W₀ (δBP h′ np t)
          ((Vl′ •) ⟨ ⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂) ⟩)
          ((⇑ᵗᵐ Vr′) ⟨ ⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂) ⟩)
    core {s} s≤ =
      ℰ-bind₂ᵀ d s pg r₁ W₀ {δ₁ = srcI h₂} {δ₂ = δBP h′ np t}
        (just (cast (⌈ subst∼ (sL h₂) c ⌉ˢ (eL h₂))))
        (just (cast (⌈ subst∼ (sR h₂) c′ ⌉ˢ (eR h₂))))
        typedH (clauseH s≤) (λ e″ k≤ → K s≤ e″ k≤)

    body : ℰ d n′ r₁ W₀ (δTP h′ np t)
      (castˢ (eL h′) (subst∼ (sL h′) (∀ᶜ c)) Vl′ •)
      (castˢ (eR h′) (subst∼ (sR h′) ((gen c′) C≢★)) Vr′ •)
    body =
      ℰ-both d n′ r₁ W₀ (β-∀• (renameᵗᵐ-preserves-Value (ρL e) vl))
        (genStep c′ C≢★ Anv p₁ (sR h′) (eR h′) vr′)
        (λ s< → ℰ-resp d _ r₁ W₀ (δBP≈ h′ np t) (core (<⇒≤ s<)))

    out : Σ[ t′ ∈ Tag (suc (ΔL w′)) (ΔRᴺ np) ] ℰᵍ d n′ (pairW w′ np t′)
        (λ le′ w″ e′ → 𝒱≤ d (≤′-trans le′ le) r₁ w″
          (extPairI (＇ zero) (＇ βᴺ np) (entryᴺ np) ((δ ↑ᴵ e) ↑ᴾ np)
            ↑ᴵ e′))
        (renameᵗᵐ (ρL e) Ll •) (renameᵗᵐ (ρS e) Rr •)
    out = t , ℰᵍ-≡
      (sym (cong _• (castRen (ρL e) (sL h) (eL h) (∀ᶜ c) Vl′)))
      (sym (cong _• (castRen (ρS e) (sR h) (eR h) ((gen c′) C≢★) Vr′)))
      (fromℰ d le r₁ W₀ body)

  -- when the right's cast term is a value
  goal : Value Rr → ℰ d n (∀⊑∀ r₁) w δ Ll Rr
  goal vR =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) vR
      (pair→𝒱 d n r₁ w (λ e le np → Clause.out e le np))
