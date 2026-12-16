module proof.LR.Case7 where

-- File Charter:
--   * Case 7 of the cast lemma (notes/logrel-dgg.md, "Case 7: done"):
--     left `∀ᶜ`, right `gen`, from `∀⊑` (X left-only) to `∀⊑∀` (X
--     paired), proved from the induction hypothesis at the bodies
--     (`case7`).  Example: left `∀ᶜ (id X ↦ id X)`, right
--     `gen ((Y!) ↦ (？Y))`, values `Λ ƛ x` and `ƛ y`.
--   * At a clause of the target's pair value (`Main.Clause`): the left's
--     `β-∀` and the right's `β-gen` (`twoSteps`); a bind around the
--     right's reveal of its new variable α′ (`revR` with `RConvI-newR`,
--     as `PairR.pairRevR`); inside, the hypothesis's left-only clause at
--     the goal's descriptor behind a right tag and seal at α′, then a
--     bind with the casts and the induction hypothesis (`K`).
--   * The induction hypothesis is at the source correspondence
--     `gonly Φs` (X left-only, α′'s Y paired with nothing; p₁ moved by
--     the substitution lemma at `gonlyˢ`) and the target `pair Φt`.  Its
--     hypotheses (`IH.hyp₂`): the left environment as in case 6
--     (`CastL`), the right the `gen` body's (`castR₂`); `VarI` by
--     `VarI-extG`, `VarI-extGF` (old variables as `VarI-ext` of
--     `proof.LR.CastLemma`), at X by the base cases:
--       - `genFromBase` (`VarI.genFrom`, the codomain's `？α′`): the
--         source leaf is the target's behind a right tag at α′
--         (`clauseIsTag`); the right's `tag-untag` and the left's
--         identity cast (`leafBelowS-closed`);
--       - `genToBase` (`VarI.genTo`, flipped, the domain's `α′!`): the
--         right is a value; the tag is added, one stage down in `≻`.
--   * `case7o`: the same casts from `∀⊑` to `∀⊑` (X left-only in the
--     target too).  Only the left instantiates; the hypothesis's clause
--     at the goal's descriptor (the same leaf on both sides), then the
--     induction hypothesis at the left's body against the whole `gen`,
--     whose right is a value (`MainO`, as case 6 without the replay;
--     generic in the right value cast, also used for a right `∀ᶜ` by
--     `proof.LR.CaseAll`).

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n; _≤′_;
  ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; ≤⇒≤′)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (just; nothing)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; Inert; inj; all;
  _⦂∀_[_]; ⇑ᵗᵐ; renameᵗᵐ; GenSafe)
import CastTerms as CT
open import Coercion using (_⊢_⇝_; gen_; ⌈_⌉; 〖_,_↑_〗♯; _[_]⇝; rename⇝;
  renameᵐ⇝; subst-left-⇝)
open import proof.Coercion using (⌈⌉-rename; ⌈⌉-renameᵐ; ⌈⌉-[];
  ⌈⌉-subst-left)
open import Reduction using (_—→_; _—→[_]_; β-id; β-∀; β-gen; bind;
  tag-untag)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.LR.InterpProps using (_≈ˡ_; ≈ˡ-sym; leafRel-resp;
  transportLeaf-resp)
open import proof.LR.Monotone using (GoodI; leafBelowS-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-stepR)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.CastSubst using (Agree; aself; ato; afrom; acto; _≅ᶜ_;
  acfrom; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; ren-after; rq-gen; ren-≅; sl-≅; ren-sl;
  ren-ren; irr; renAfter; agree-ren; agree-flip; module CastL; sym-≅;
  ⟨⟩-inj; sym-refl)
open import proof.LR.CastLemma using (VarI; CastRel; CastRel-map; toW;
  fromW; toW-≅; fromW-≅; CastCase; CastHyp; sL; sR; σR; νL; νR; srcI;
  good; goodS; freshP; freshO; freshR; freshPS; freshOS; freshRS;
  starFree; starFreeR; var; varF; ℰ-down; ren≡★; renSE; _⟪_⟫; only≢★;
  only→𝒱; VarI-ext; CastRel-resp; agree-refl; ls)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-ext; PreS; PreS-↑; _,ᵖ_; ιT; new-bind; bind-Σ; shift-term;
  shift-ty; open0; OnlyCl; stᴬ; revM-↑; ⟨rev⟩-ren; embed-var; FreshP;
  FreshO; both; FreshP-↑; FreshO-↑)
open import proof.LR.ConvRight using (antiR₁; worldR; extR; tagsR;
  okBindR; FreshIR; FreshR; FreshR-↑; storeFreshR; RConvI; RConvI-↑;
  RConvI-newR; r-pair; revR; rcR-↑; module SealNewR)
import proof.LR.ConvRight as CR
open import proof.LR.ConvClose using (oracle-all; oracleR-all)
open import proof.LR.ConvSyntax using (sealₛ)
open import proof.LR.ConvMain using (allPair-from; OnlyCl-mono; pre∀;
  ℰ-pairI)
open import proof.LR.Case6 using (upRefl; PreB-σ; FreshP-resp; FreshO-resp;
  FreshR-resp; to-∘∘; here→)
open import proof.LR.SubstLemma using (SubI; sl≡; sr≡; sonly; spair;
  SubI-↑; 𝒱-subst)
open import proof.LR.WorldProps using (renameTy-id; repL-rename; ⊒-trans;
  WFDesc-rename;
  ∘↪-idˡ)
open import proof.LR.InterpProps using (exts-cong; ℰᵍ-≡; ℰᵍ-map;
  Typedᴿ-≡; 𝒱-resp; _≈ᴵ_; ≈ᴵ-refl; ≈ᴵ-sym; ≈ᴵ-trans; ↑ᴵ-trans; ↑ᴵ-resp;
  δl≡;
  leaf≈; ≈ˡ-trans)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; MFrame; mplug;
  renameMFrame; Typedᴿ-mono)
open import proof.LR.Monotone using (GoodI-↑; GoodI-extOnlyI; GoodI-extPairI;
  onlyLeafS-good; leafBelowS-good; 𝒱≤-cast)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.Consistency using (gen-safe; renameGenSafe;
  subst-left-gen-safe)
open import proof.LR.Frame using (cast)
open import proof.LR.CastLemma using (𝒱-at)
open import proof.LR.ConvMain using (𝒱-∀⊑⇒; 𝒱-∀⊑∀; nv⊑var; ⊑ι-closed)
open import proof.LR.PrecisionSubst using (PSub; σl; σr; σ↔; σo; substᵖ)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.IdentityCast using (reflShape; leafBelowS-closed;
  refl-rename; selfO-only)
open import proof.LR.Monotone using (peelW-R; peelSL-W→; peelSL-W←)
open import proof.LR.SubstLemma using (_⇔_; iff)

------------------------------------------------------------------------
-- A left-only leaf behind a right tag
------------------------------------------------------------------------

-- The source leaf of the planned statement at a gen-bound variable:
-- the target's leaf behind a right tag at α′, one stage down in `≻`
-- (R1; the right's counted `tag-untag` pays for it).
tagLeaf : Dir → ∀ {ΘL ΘR} → TyVar ΘR → RelΩ ΘL ΘR → RelΩ ΘL ΘR
tagLeaf ≺ α R k w τL τR V =
  peelW (ιʷ w) (rtag (renameVar τR α)) ★ (R k w τL τR V)
tagLeaf ≻ α R zero w τL τR V V′ = ⊤
tagLeaf ≻ α R (suc k) w τL τR V =
  peelW (ιʷ w) (rtag (renameVar τR α)) ★ (R k w τL τR V)

-- the hypothesis's clause leaf at the goal's descriptor behind the tag
-- and seal at α′ is that source leaf around the target's pair leaf, at
-- positive stages, in both directions (D-1 makes the `≻` stages agree)
clauseIsTag : ∀ d {n′ N} (le : n′ ≤′ N) {ΘL ΘR} (Xs : List (TyVar ΘL))
    (α : TyVar ΘR) (Ys : List (Wrap ΘR)) (c : Desc ΘL ΘR) k w τL τR
    {V V′}
  → onlyLeafS d le (sdesc Xs (rtag α ∷ rseal α ∷ Ys) c) (suc k) w τL τR
      V V′
    ⇔ tagLeaf d α (leafBelowS d le (sdesc Xs (rseal α ∷ Ys) c)) (suc k)
        w τL τR V V′
clauseIsTag ≺ le Xs α Ys c k w τL τR =
  iff (λ r → peelW-R (ιʷ w) (renameVar τR α)
               (peelSL-W→ (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′ r))
      (λ r → peelSL-W← (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′
               (peelW-R (ιʷ w) (renameVar τR α) r))
  where
  c′ = renameDesc τL τR c
  Xs′ = map (renameVar τL) Xs
  R₀ = repR (map (renameWrap τR) (rseal α ∷ Ys)) c′
clauseIsTag ≻ le Xs α Ys c k w τL τR =
  iff (λ r → peelW-R (ιʷ w) (renameVar τR α)
               (peelSL-W→ (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′ r))
      (λ r → peelSL-W← (ιʷ w) (rtag (renameVar τR α)) R₀ Xs′ c′
               (peelW-R (ιʷ w) (renameVar τR α) r))
  where
  c′ = renameDesc τL τR c
  Xs′ = map (renameVar τL) Xs
  R₀ = repR (map (renameWrap τR) (rseal α ∷ Ys)) c′

------------------------------------------------------------------------
-- The base cases at the `gen` variable
------------------------------------------------------------------------

-- the relations at a `gen` variable X, read in a world w through τL, τR:
-- the target's pair leaf at the descriptor behind a right seal at α
-- (`RT`), the source's left-only leaf behind a right tag and that seal
-- (`RH`)
module GenLeaves {n′ N} (le : n′ ≤′ N) {ΘL ΘR}
    (Xs : List (TyVar ΘL)) (α : TyVar ΘR) (Ys : List (Wrap ΘR))
    (c₀ : Desc ΘL ΘR) {w : World} (τL : ΘL ↪ᵗ ΔL w) (τR : ΘR ↪ᵗ ΔR w)
    where

  cT : SDesc ΘL ΘR
  cT = sdesc Xs (rseal α ∷ Ys) c₀

  cH : SDesc ΘL ΘR
  cH = sdesc Xs (rtag α ∷ rseal α ∷ Ys) c₀

  RT : Dir → ℕ → Term (ΔL w) → Term (storeR w) → Set
  RT d k = leafBelowS d le cT k w τL τR

  RH : Dir → ℕ → Term (ΔL w) → Term (storeR w) → Set
  RH d k = onlyLeafS d le cH k w τL τR

  -- the left's identity cast at an inert type keeps the target leaf
  idT : ∀ d k {μ : Env∼ (ΔL w)} {T}
    → T ≡ renameᵗ (toRenameᵗ τL) (repL Xs c₀)
    → ∀ {V V′} → Value V → Value V′ → Inert ⌈ refl∼ {μ = μ} T ⌉
    → RT d k V V′ → RT d k (V ⟨ ⌈ refl∼ {μ = μ} T ⌉ ⟩) V′
  idT d k eT vl vr i r =
    leafBelowS-closed d le cT k w τL τR eT vl vr i r

  -- the right's value tagged at α′, untagged in one step
  untagR : ∀ {μ′ : Env∼ (storeR w)} {αs} (s : μ′ ⊢★∼ ＇ αs)
    → toRenameᵗ (ιʷ w) αs ≡ renameVar τR α
    → ∀ {Vr} → Value Vr → ∀ {P : Term (storeR w) → Set}
    → peelW (ιʷ w) (rtag (renameVar τR α)) ★ P Vr
    → Σ[ W ∈ Term (storeR w) ] (Value W × P W
        × (Vr ⟨ ⌈ ？_ ⦃ ＇ αs ⦄ ⦃ s ⦄ (id (＇ αs)) ⦃ nonstar-X ⦄ ⌉ ⟩ —→ W))
  untagR s eα (_《_》 {V = W} vW
      (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
      with toRenameᵗ-injective (ιʷ w) (trans eY (sym eα))
  untagR s eα (_《_》 {V = W} vW
      (inj ⦃ Gᵍ = ＇ Y′ ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄)) (eY , r)
      | refl = W , vW , r , tag-untag ⦃ G∼★ = g ⦄ ⦃ ★∼G = s ⦄ vW

  module _ {Δ Δ′} {Φs : Corr Δ Δ′} {Φt : Corr Δ Δ′}
      {δs δt : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} where

    -- `？α′` against the left's identity: the right's `tag-untag`
    genFromBase : ∀ d → GoodI δt
      → (∀ {m V V′} → leafRel d m w (leaf δs zero) V V′ → RH d m V V′)
      → (∀ {m V V′} → RT d m V V′ → leafRel d m w (leaf δt zero) V V′)
      → ∀ {μ : Env∼ (ΔL w)} {T}
      → T ≡ renameᵗ (toRenameᵗ τL) (repL Xs c₀)
      → ∀ {μ′ : Env∼ (storeR w)} {αs} (s : μ′ ⊢★∼ ＇ αs)
      → toRenameᵗ (ιʷ w) αs ≡ renameVar τR α
      → ∀ k → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
          (X⊑Y (↔-here {Φ = Φt})) w δs δt
          (λ V → V ⟨ ⌈ refl∼ {μ = μ} T ⌉ ⟩)
          (λ V → V ⟨ ⌈ ？_ ⦃ ＇ αs ⦄ ⦃ s ⦄ (id (＇ αs)) ⦃ nonstar-X ⦄ ⌉ ⟩)
    genFromBase ≺ g hs ht eT s eα zero vl vr a =
      ℰ-zero ≺ (X⊑Y ↔-here) w
    genFromBase ≻ g hs ht eT s eα zero vl vr a =
      ℰ-zero ≻ (X⊑Y ↔-here) w
    genFromBase ≺ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        with untagR s eα vr
               (to (clauseIsTag ≺ le Xs α Ys c₀ j w τL τR) (hs a))
    genFromBase ≺ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut with reflShape {μ = μ} T
    genFromBase ≺ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut | inj₁ (at , eqc) =
      subst (λ c → ℰ ≺ (suc j) (X⊑Y ↔-here) w δt (Vl ⟨ c ⟩) _) (sym eqc)
        (ℰ-steps? ≺ (suc j) (X⊑Y ↔-here) w g (step (β-id vl)) (step ut)
          vl vW (ht r))
    genFromBase ≺ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut | inj₂ i =
      ℰ-steps? ≺ (suc j) (X⊑Y ↔-here) w g stay (step ut) (vl 《 i 》) vW
        (ht (idT ≺ (suc j) eT vl vW i r))
    genFromBase ≻ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        with untagR s eα vr
               (to (clauseIsTag ≻ le Xs α Ys c₀ j w τL τR) (hs a))
    genFromBase ≻ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut with reflShape {μ = μ} T
    genFromBase ≻ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut | inj₁ (at , eqc) =
      subst (λ c → ℰ ≻ (suc j) (X⊑Y ↔-here) w δt (Vl ⟨ c ⟩) _) (sym eqc)
        (ℰ-stepL ≻ (suc j) (X⊑Y ↔-here) w (β-id vl)
          (ℰ-stepR ≻ j (X⊑Y ↔-here) w ut
            (ℰ-value ≻ j (X⊑Y ↔-here) w vl vW (ht r))))
    genFromBase ≻ g hs ht {μ} {T} eT s eα (suc j) {Vl} vl vr a
        | W , vW , r , ut | inj₂ i =
      ℰ-stepR ≻ j (X⊑Y ↔-here) w ut
        (ℰ-value ≻ j (X⊑Y ↔-here) w (vl 《 i 》) vW
          (ht (idT ≻ j eT vl vW i r)))

    -- `α′!` against the left's identity: the right is a value
    genToBase : ∀ d → GoodI δs
      → (∀ {m V V′} → leafRel d m w (leaf δt zero) V V′ → RT d m V V′)
      → (∀ {m V V′} → RH d m V V′ → leafRel d m w (leaf δs zero) V V′)
      → ∀ {μ : Env∼ (ΔL w)} {T}
      → T ≡ renameᵗ (toRenameᵗ τL) (repL Xs c₀)
      → ∀ {μ′ : Env∼ (storeR w)} {αs} (s : μ′ ⊢ ＇ αs ∼★)
      → toRenameᵗ (ιʷ w) αs ≡ renameVar τR α
      → ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
          (X⊑★ (only-gonly-here {Φ = Φs})) w δt δs
          (λ V → V ⟨ ⌈ refl∼ {μ = μ} T ⌉ ⟩)
          (λ V → V ⟨ ⌈ _! ⦃ ＇ αs ⦄ ⦃ s ⦄ (id (＇ αs)) ⦃ nonstar-X ⦄ ⌉ ⟩)
    genToBase ≺ g ht hs eT s eα zero vl vr a =
      ℰ-zero ≺ (X⊑★ only-gonly-here) w
    genToBase ≻ g ht hs eT s eα zero vl vr a =
      ℰ-zero ≻ (X⊑★ only-gonly-here) w
    genToBase ≺ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        with reflShape {μ = μ} T
    genToBase ≺ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        | inj₁ (at , eqc) =
      subst (λ c → ℰ ≺ (suc j) (X⊑★ only-gonly-here) w δs (Vl ⟨ c ⟩) _)
        (sym eqc)
        (ℰ-steps? ≺ (suc j) (X⊑★ only-gonly-here) w g (step (β-id vl))
          stay vl (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
          (hs (from (clauseIsTag ≺ le Xs α Ys c₀ j w τL τR) (eα , ht a))))
    genToBase ≺ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        | inj₂ i =
      ℰ-steps? ≺ (suc j) (X⊑★ only-gonly-here) w g stay stay (vl 《 i 》)
        (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
        (hs (from (clauseIsTag ≺ le Xs α Ys c₀ j w τL τR)
          (eα , idT ≺ (suc j) eT vl vr i (ht a))))
    genToBase ≻ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        with reflShape {μ = μ} T
    genToBase ≻ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        | inj₁ (at , eqc) =
      subst (λ c → ℰ ≻ (suc j) (X⊑★ only-gonly-here) w δs (Vl ⟨ c ⟩) _)
        (sym eqc)
        (ℰ-steps? ≻ (suc j) (X⊑★ only-gonly-here) w g (step (β-id vl))
          stay vl (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
          (hs (from (clauseIsTag ≻ le Xs α Ys c₀ j w τL τR)
            (eα , leafBelowS-down ≻ le cT (n≤1+n j) w τL τR (ht a)))))
    genToBase ≻ g ht hs {μ} {T} eT {αs = αs} s eα (suc j) {Vl} vl vr a
        | inj₂ i =
      ℰ-steps? ≻ (suc j) (X⊑★ only-gonly-here) w g stay stay (vl 《 i 》)
        (vr 《 inj ⦃ ＇ αs ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》)
        (hs (from (clauseIsTag ≻ le Xs α Ys c₀ j w τL τR)
          (eα , idT ≻ j eT vl vr i
            (leafBelowS-down ≻ le cT (n≤1+n j) w τL τR (ht a)))))

------------------------------------------------------------------------
-- VarI under the `gen` variable
------------------------------------------------------------------------

private
  -- `★⊑★` does not read the interpretation
  ★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
      {Φ₂ : Corr Δ₂ Δ₂′} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
    → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ → 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
  ★-at ≺ k w r = r
  ★-at ≻ zero w r = r
  ★-at ≻ (suc k) w r = r

-- the old variables' relations, moved between an interpretation and
-- its extension by one variable on both sides
module OldVars (d : Dir) (w : World) {Δ Δ′}
    {δ₁ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂ : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)}
    (lv : ∀ Z → leaf δ₁ Z ≈ˡ leaf δ₂ (suc Z)) where

  -- at w, from the extension
  dnP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m V V′}
    → 𝒱 d m (X⊑Y x₂) w δ₂ V V′ → 𝒱 d m (X⊑Y x₁) w δ₁ V V′
  dnP x₁ x₂ a =
    to (𝒱-XY d _ x₁ w)
      (leafRel-resp d _ w (≈ˡ-sym (lv _)) (from (𝒱-XY d _ x₂ w) a))

  dnO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m V V′}
    → 𝒱 d m (X⊑★ o₂) w δ₂ V V′ → 𝒱 d m (X⊑★ o₁) w δ₁ V V′
  dnO o₁ o₂ a =
    to (𝒱-X★ d _ o₁ w)
      (leafRel-resp d _ w (≈ˡ-sym (lv _)) (from (𝒱-X★ d _ o₂ w) a))

  -- in a future, into the extension
  upP : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z Y Y₂}
      (x₁ : Ψ₁ ∋ Z ↔ Y) (x₂ : Ψ₂ ∋ suc Z ↔ Y₂) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑Y x₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑Y x₂) w′ (δ₂ ↑ᴵ e) V V′
  upP x₁ x₂ w′ e a =
    to (𝒱-XY d _ x₂ w′)
      (leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lv _))
        (from (𝒱-XY d _ x₁ w′) a))

  upO : ∀ {Ψ₁ : Corr Δ Δ′} {Ψ₂ : Corr (suc Δ) (suc Δ′)} {Z}
      (o₁ : Ψ₁ ∋ Z only) (o₂ : Ψ₂ ∋ suc Z only) {m} w′ (e : w′ ⊒ w)
      {V V′}
    → 𝒱 d m (X⊑★ o₁) w′ (δ₁ ↑ᴵ e) V V′
    → 𝒱 d m (X⊑★ o₂) w′ (δ₂ ↑ᴵ e) V V′
  upO o₁ o₂ w′ e a =
    to (𝒱-X★ d _ o₂ w′)
      (leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lv _))
        (from (𝒱-X★ d _ o₁ w′) a))

-- The world casts of the old variables agree, along `suc`, with the
-- extended environments'; the right's may give the new variable any
-- mode (the `gen` body's `★∼X`).
module ExtEnvs {Θ Θ′ Δ Δ′}
    {μL₁ : Env∼ Δ} {μL₂ : Env∼ (suc Δ)} {μR₁ : Env∼ Δ′}
    {μR₂ : Env∼ (suc Δ′)} {νL₁ νL₂ : Env∼ Θ} {νR₁ νR₂ : Env∼ Θ′}
    {σL₁ : Δ ⇒ˢ Θ} {σL₂ : suc Δ ⇒ˢ Θ} {σR₁ : Δ′ ⇒ˢ Θ′}
    {σR₂ : suc Δ′ ⇒ˢ Θ′}
    {sL₁ : SubstEnv∼ μL₁ νL₁ σL₁} {sR₁ : SubstEnv∼ μR₁ νR₁ σR₁}
    {sL₂ : SubstEnv∼ μL₂ νL₂ σL₂} {sR₂ : SubstEnv∼ μR₂ νR₂ σR₂}
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂) where

  selfL : ∀ Z V → V ⟨ ⌈ SubstEnv∼.self sL₁ Z ⌉ ⟩
    ≡ V ⟨ ⌈ SubstEnv∼.self sL₂ (suc Z) ⌉ ⟩
  selfL Z V = ≅ᶜ-⟨⟩ V (≅-sym (aself aL Z))

  selfR : ∀ Y V → V ⟨ ⌈ SubstEnv∼.self sR₁ Y ⌉ ⟩
    ≡ V ⟨ ⌈ SubstEnv∼.self sR₂ (suc Y) ⌉ ⟩
  selfR Y V = ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y))

  toL : ∀ Z {v} (eq₂ : μL₂ ‼ suc Z ≡ v) (eq₁ : μL₁ ‼ Z ≡ v) t V
    → V ⟨ ⌈ toW sL₁ Z eq₁ t ⌉ ⟩ ≡ V ⟨ ⌈ toW sL₂ (suc Z) eq₂ t ⌉ ⟩
  toL Z eq₂ eq₁ t V = ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aL Z eq₂ eq₁ t))

  toR : ∀ Y {v} (eq₂ : μR₂ ‼ suc Y ≡ v) (eq₁ : μR₁ ‼ Y ≡ v) t V
    → V ⟨ ⌈ toW sR₁ Y eq₁ t ⌉ ⟩ ≡ V ⟨ ⌈ toW sR₂ (suc Y) eq₂ t ⌉ ⟩
  toR Y eq₂ eq₁ t V = ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y eq₂ eq₁ t))

  fromL : ∀ Z {v} (eq₂ : μL₂ ‼ suc Z ≡ v) (eq₁ : μL₁ ‼ Z ≡ v) t V
    → V ⟨ ⌈ fromW sL₁ Z eq₁ t ⌉ ⟩ ≡ V ⟨ ⌈ fromW sL₂ (suc Z) eq₂ t ⌉ ⟩
  fromL Z eq₂ eq₁ t V = ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aL Z eq₂ eq₁ t))

  fromR : ∀ Y {v} (eq₂ : μR₂ ‼ suc Y ≡ v) (eq₁ : μR₁ ‼ Y ≡ v) t V
    → V ⟨ ⌈ fromW sR₁ Y eq₁ t ⌉ ⟩ ≡ V ⟨ ⌈ fromW sR₂ (suc Y) eq₂ t ⌉ ⟩
  fromR Y eq₂ eq₁ t V = ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y eq₂ eq₁ t))

-- VarI with X left-only in the source (`gonly`) and paired in the
-- target: at the old variables from VarI before X, at X `genFrom`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ : Env∼ (ΔL w)} {νR₁ νR₂ : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ (genᵐ ν′) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = OldVars d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = OldVars d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    open ExtEnvs aL aR

  VarI-extG : VarI Φs Φt d w δ₁s δ₁t sL₁ sR₁
    → (∀ k {v′} (eq′ : genᵐ ν′ ‼ zero ≡ v′) (t′ : ★ToVar v′)
         → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
             (X⊑Y (↔-here {Φ = Φt})) w δ₂s δ₂t
             (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩)
             (λ V → V ⟨ ⌈ fromW sR₂ zero eq′ t′ ⌉ ⟩))
    → VarI (gonly Φs) (pair Φt) d w δ₂s δ₂t sL₂ sR₂
  VarI.selfP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extG v new) (↔-gonly {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upP x′ (↔-pair x′))
      (selfL Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extG v new) (only-gonly {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upO o′ (only-pair o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (toR Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extG v new) only-gonly-here refl ()
  VarI.toO (VarI-extG v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extG v new) ↔-here refl ()
  VarI.fromP (VarI-extG v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upP x (↔-pair x))
      (fromL Z eq eq t) (fromR Y′ eq′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extG v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★-at d k w a) (T.upO o (only-pair o))
      (fromL Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extG v new) (↔-gonly {X = Z} {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (S.dnP x (↔-gonly x)) (T.upO o (only-pair o))
      (selfL Z) (toR Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extG v new) only-gonly-here ↔-here eq′ t′ k =
    new k eq′ t′
  VarI.genFrom (VarI-extG v new) (only-gonly {X = Z} o) (↔-pair {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (S.dnO o (only-gonly o)) (T.upP x (↔-pair x))
      (selfL Z) (fromR Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

-- the same flipped: X paired in the source, left-only (`gonly`) in the
-- target; at X `genTo`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ : Env∼ (ΔL w)} {νR₁ νR₂ : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ (flipᵐ ν) νL₁ σL₁}
    {sR₁ : SubstEnv∼ (flipᵐ ν′) νR₁ σR₁}
    {sL₂ : SubstEnv∼ (flipᵐ (extᵐ ν)) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (flipᵐ (genᵐ ν′)) νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    module S = OldVars d w {δ₁ = δ₁s} {δ₂ = δ₂s} lvs
    module T = OldVars d w {δ₁ = δ₁t} {δ₂ = δ₂t} lvt
    open ExtEnvs aL aR

  VarI-extGF : VarI Φt Φs d w δ₁t δ₁s sL₁ sR₁
    → (∀ k {v′} (eq′ : flipᵐ (genᵐ ν′) ‼ zero ≡ v′) (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
             (X⊑★ (only-gonly-here {Φ = Φs})) w δ₂t δ₂s
             (λ V → V ⟨ ⌈ SubstEnv∼.self sL₂ zero ⌉ ⟩)
             (λ V → V ⟨ ⌈ toW sR₂ zero eq′ t′ ⌉ ⟩))
    → VarI (pair Φt) (gonly Φs) d w δ₂t δ₂s sL₂ sR₂
  VarI.selfP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (↔-gonly x′) k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (S.upP x′ (↔-gonly x′))
      (selfL Z) (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extGF v new) (↔-pair {X = Z} x) (↔-gonly x′) k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (S.upP x′ (↔-gonly x′))
      (selfL Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extGF v new) (only-pair {X = Z} o) (only-gonly o′) k =
    CastRel-map d k w (T.dnO o (only-pair o)) (S.upO o′ (only-gonly o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-extGF v new) ↔-here refl ()
  VarI.toP (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (toR Y′ eq′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extGF v new) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (T.dnO o (only-pair o)) (λ w′ e a → ★-at d _ w′ a)
      (toL Z eq eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-extGF v new) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★-at d k w a) (S.upP x (↔-gonly x))
      (fromL Z eq eq t) (fromR Y′ eq′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extGF v new) only-gonly-here refl ()
  VarI.fromO (VarI-extGF v new) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★-at d k w a) (S.upO o (only-gonly o))
      (fromL Z eq eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extGF v new) ↔-here only-gonly-here eq′ t′ k =
    new k eq′ t′
  VarI.genTo (VarI-extGF v new) (↔-pair {X = Z} {Y = Y′} x) (only-gonly o)
      eq′ t′ k =
    CastRel-map d k w (T.dnP x (↔-pair x)) (S.upO o (only-gonly o))
      (selfL Z) (toR Y′ eq′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extGF v new) (only-pair {X = Z} o) (↔-gonly {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (T.dnO o (only-pair o)) (S.upP x (↔-gonly x))
      (selfL Z) (fromR Y′ eq′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- Case 7
------------------------------------------------------------------------

-- a left-only `∀`'s clause, at a right type that is not `★`
𝒱→only : ∀ d m {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (Anv : NonVar A)
    (z : zero ∈ᵗ A) (q : only Φ ⊢ A ⊑ B) → B ≢ ★ → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d m (∀⊑ Anv z q) w δ V V′ → allOnly d m q w δ V V′
𝒱→only d m {B = ★} Anv z q ne w a = ⊥-elim (ne refl)
𝒱→only d m {B = ＇ Y} Anv z q ne w a = ⊥-elim (nv⊑var q Anv)
𝒱→only d m {B = ‵ ι} Anv z q ne w a = ⊥-elim (⊑ι-closed q z)
𝒱→only d m {B = B₁ ⇒ B₂} Anv z q ne w a = from (𝒱-∀⊑⇒ d m Anv z q w) a
𝒱→only d m {B = `∀ B₁} Anv z q ne w a = from (𝒱-∀⊑∀ d m Anv z q w) a

-- reading the right's `gen` variable as the source's orphan: the right
-- variables shifted past it
gonlyˢ : ∀ {Δ Δ′} {Ψ : Corr Δ Δ′} → PSub (only Ψ) (gonly Ψ)
σl gonlyˢ X = ＇ X
σr gonlyˢ Y = ＇ suc Y
σ↔ gonlyˢ (↔-only x) = X⊑Y (↔-gonly x)
σo gonlyˢ only-here = X⊑★ only-gonly-here
σo gonlyˢ (only-only x) = X⊑★ (only-gonly x)

gonlyᵖ : ∀ {Δ Δ′} {Ψ : Corr Δ Δ′} {A B}
  → only Ψ ⊢ A ⊑ B → gonly Ψ ⊢ A ⊑ ⇑ᵗ B
gonlyᵖ {A = A} {B} p =
  subst₂ (λ C C′ → _ ⊢ C ⊑ C′) (substᵗ-id A) (subst-varᵗ suc B)
    (substᵖ gonlyˢ p)

-- a store preimage, under one more variable that the type does not use
PreB-⇑ : ∀ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ : Δ′ ⇒ˢ storeR w} {C}
    {T T′} → PreB w ρ σ C → PreB w (T •ˢ ρ) (T′ •ˢ σ) (⇑ᵗ C)
pre≡ (PreB-⇑ {w = w} {ρ} {σ} {C} {T} {T′} h) =
  trans (substᵗ-rename (T •ˢ ρ) suc C)
    (trans (pre≡ h)
      (cong (renameᵗ (toRenameᵗ (ιʷ w)))
        (sym (substᵗ-rename (T′ •ˢ σ) suc C))))

-- the `∀⊑∀` value relation is its clause
pair→𝒱 : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → allPair d n p w δ V V′ → 𝒱 d n (∀⊑∀ p) w δ V V′
pair→𝒱 ≺ n p w r = r
pair→𝒱 ≻ n p w r = r

-- `β-gen`, its side conditions read off the cast
β-gen′ : ∀ {Θ} {V : Term Θ} {μ : Env∼ Θ} {A C : Ty Θ} {B : Ty (suc Θ)}
    {c : genᵐ μ ⊢ ⇑ᵗ A ⇝ B} {Bnv : NonVar B} {z : zero ∈ᵗ B}
    {A≢★ : A ≢ ★}
  → Value V → GenSafe c
  → (V ⟨ (gen_ ⦃ Bnv ⦄ ⦃ z ⦄ c) A≢★ ⟩) ⦂∀ B [ C ] —→[ bind C ]
      ⇑ᵗᵐ V ⟨ c ⟩ ⟨ 〖 zero , ⇑ᵗ C ↑ B 〗♯ ⟩
β-gen′ {Bnv = Bnv} {z} {A≢★} v safe =
  β-gen ⦃ Bnv = Bnv ⦄ ⦃ z∈B = z ⦄ v A≢★ safe

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
  → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

-- the left's pure step and the right's allocation, each counted in its
-- direction
twoSteps : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w′ : World} {δ : Interp Δ Δ′ (ΔL w′) (ΔR w′)} {Ml Ml₁ : Term (ΔL w′)}
    {Mr : Term (storeR w′)} {T₀ : Ty (storeR w′)}
    {Mr₁ : Term (suc (storeR w′))}
  → Ml —→ Ml₁ → Mr —→[ bind T₀ ] Mr₁
  → (∀ {s} → s ≤ n′ → ℰ d s p (worldR w′ T₀) (δ ↑ᴵ extR w′ T₀) Ml₁ Mr₁)
  → ℰ d n′ p w′ δ Ml Mr
twoSteps ≺ {zero} p sl sr k = ℰ-zero ≺ p _
twoSteps ≺ {suc m} p {w′} {T₀ = T₀} sl sr k =
  ℰ-stepL ≺ m p w′ sl
    (antiR₁ ≺ p ≤-refl sr (stᴬ w′ T₀) (tagsR w′ T₀) (okBindR w′ T₀)
      (λ les s≤N up t → k (≤-trans s≤N (n≤1+n m))))
twoSteps ≻ {n′} p {w′} {T₀ = T₀} sl sr k =
  antiR₁ ≻ p ≤-refl sr (stᴬ w′ T₀) (tagsR w′ T₀) (okBindR w′ T₀)
    (λ {s} les s≤N up t → ℰ-stepL ≻ s p _ sl (k s≤N))

module Main {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
    (ih : CastCase c c′)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (r₁ : pair Φt ⊢ B ⊑ D) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) (`∀ D))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
    (ne : substᵗ (σR h) C′ ≢ ★)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  -- the left's body cast at w
  cl₁ : extᵐ (νL h)
    ⊢ substᵗ (extsᵗ (δl δ)) A ∼ substᵗ (extsᵗ (δl δ)) B
  cl₁ = subst∼ (ext-SubstEnv∼ (sL h)) c

  clρ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νL h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)
      ∼ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) B)
  clρ ρ = rename∼ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h))) cl₁

  -- the right's body cast at w, and its `gen`
  cb₀ : genᵐ (νR h) ⊢ ⇑ᵗ (substᵗ σ₀ C′) ∼ substᵗ (extsᵗ σ₀) D
  cb₀ = subst-left-∼ (substᵗ-shift σ₀ C′) (subst∼ (gen-SubstEnv∼ (sR h)) c′)

  Dnv₀ : NonVar (substᵗ (extsᵗ σ₀) D)
  Dnv₀ = substNonVar (extsᵗ σ₀) Dnv

  zD₀ : zero ∈ᵗ substᵗ (extsᵗ σ₀) D
  zD₀ = subst-∈ᵗ zD var-∈

  crW : νR h ⊢ substᵗ σ₀ C′ ∼ `∀ (substᵗ (extsᵗ σ₀) D)
  crW = (gen_ ⦃ Dnv₀ ⦄ ⦃ zD₀ ⦄ cb₀) ne

  goal : ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) (Vr ⟨ ⌈ crW ⌉ ⟩)

  safe₀ : GenSafe ⌈ cb₀ ⌉
  safe₀ = gen-safe cb₀ ne Dnv₀ zD₀

  -- the casts' bodies, at a clause of the target's `∀⊑∀` value
  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (wf : WFS cd) (T₀ : Ty (storeR w′))
      (eqT : rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀)
      (B₀ : Ty (suc (storeR w′)))
      (eqB : substᵗ (extsᵗ (δr (δ ↑ᴵ e))) D
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀)
    where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    Xs = SDesc.sealsL cd
    Ys = SDesc.sealsR cd
    cc = SDesc.core cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    σe : Δ′ ⇒ˢ storeR w′
    σe = σ₀ ↑ˢ e

    le′ : n′ ≤′ n
    le′ = ≤⇒≤′ le

    -- the right's annotation is the renamed `gen`'s target
    Bt : Ty (suc (storeR w′))
    Bt = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) D)

    eBg : substᵗ (extsᵗ σe) D ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ D)))

    eBt : Bt ≡ B₀
    eBt = trans (sym eBg) (pre∀ D (PreB-↑ preA e) eqB)

    -- the left's type application
    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    AL : Ty (suc (ΔL w′))
    AL = renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)

    Ml₁ : Term (ΔL w′)
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ ⌈ clρ ρ [ T ]ᶜ ⌉ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl)
          (trans (sym (⌈⌉-[] (clρ ρ) T))
            (cong (_[ T ]⇝)
              (sym (⌈⌉-rename _ (extᵗ (toRenameᵗ ρ))
                (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h)))
                cl₁)))))

    -- the right's type application: `β-gen` allocates α′ := T₀
    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    eSh : renameᵗ (extᵗ (toRenameᵗ ρs)) (⇑ᵗ (substᵗ σ₀ C′))
      ≡ ⇑ᵗ (renameᵗ (toRenameᵗ ρs) (substᵗ σ₀ C′))
    eSh = renameᵗ-shift (toRenameᵗ ρs) (substᵗ σ₀ C′)

    eg : ∀ X → genᵐ (renameEnv∼ ρs (νR h)) ‼ extᵗ (toRenameᵗ ρs) X
      ≡ genᵐ (νR h) ‼ X
    eg = genᵐ-rename (toRenameᵗ ρs) (renameEnv∼-preserves ρs (νR h))

    cbe : genᵐ (renameEnv∼ ρs (νR h))
      ⊢ ⇑ᵗ (renameᵗ (toRenameᵗ ρs) (substᵗ σ₀ C′)) ∼ Bt
    cbe = subst-left-∼ eSh (rename∼ (extᵗ (toRenameᵗ ρs)) eg cb₀)

    -- the renamed `gen`'s body is `⌈ cbe ⌉`
    cbe≡ : subst-left-⇝ eSh (rename⇝ (extᵗ (toRenameᵗ ρs)) eg ⌈ cb₀ ⌉)
      ≡ ⌈ cbe ⌉
    cbe≡ = trans (cong (subst-left-⇝ eSh) (⌈⌉-rename _ _ eg cb₀))
      (sym (⌈⌉-subst-left eSh (rename∼ (extᵗ (toRenameᵗ ρs)) eg cb₀)))

    stepR : renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ Bt [ T₀ ]
      —→[ bind T₀ ] ⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗♯ ⟩
    stepR =
      subst (λ c → renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ Bt [ T₀ ]
                     —→[ bind T₀ ] ⇑ᵗᵐ Vr′ ⟨ c ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗♯ ⟩)
        cbe≡
        (β-gen′ (renameᵗᵐ-preserves-Value ρs vr)
          (subst-left-gen-safe eSh
            (renameGenSafe (extᵗ (toRenameᵗ ρs)) eg safe₀)))

    -- the world after the right's allocation
    w₁ : World
    w₁ = worldR w′ T₀

    e₁ : w₁ ⊒ w′
    e₁ = extR w′ T₀

    β″ : TyVar (ΔR w₁)
    β″ = toRenameᵗ (ιʷ w₁) zero

    Xs₁ = map (renameVar (ρL e₁)) Xs
    Ys₁ = map (renameWrap (ρR e₁)) Ys
    c₁ = renameDesc (ρL e₁) (ρR e₁) cc

    -- X's leaves: the target's behind a seal at α′, the source's behind
    -- a tag and that seal, the goal's
    cT₁ : SDesc (ΔL w₁) (ΔR w₁)
    cT₁ = sdesc Xs₁ (rseal β″ ∷ Ys₁) c₁

    cH₁ : SDesc (ΔL w₁) (ΔR w₁)
    cH₁ = sdesc Xs₁ (rtag β″ ∷ rseal β″ ∷ Ys₁) c₁

    ocH : OnlyS cH₁
    ocH = WFDesc-rename (ρL e₁) (ρR e₁) cc wf , tt

    Ls Lh : Leaf (ΔL w₁) (ΔR w₁)
    Ls = sem (leafBelowS d le′ cT₁)
    Lh = sem (onlyLeafS d le′ cH₁)

    Lt : Leaf (ΔL w′) (ΔR w′)
    Lt = sem (leafBelowS d (≤′-refl {n′}) cd)

    δ₁ δ₁s : Interp Δ Δ′ (ΔL w₁) (ΔR w₁)
    δ₁ = δe ↑ᴵ e₁
    δ₁s = (srcI h ↑ᴵ e) ↑ᴵ e₁

    -- the body's target (X paired at α′), source (X left-only behind
    -- α′'s tag), the goal's after α′'s reveal, and the hypothesis's
    -- clause
    δtβ δS : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δtβ = extPairI T (ιT w₁ (＇ zero)) Ls δ₁
    δS = extPairI T (ιT w₁ (＇ zero)) Lh δ₁s

    δtg : Interp (suc Δ) (suc Δ′) (ΔL w₁) (ΔR w₁)
    δtg = extPairI T (ιT w′ T₀) Lt δe ↑ᴵ e₁

    δH : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
    δH = extOnlyI (repL Xs₁ c₁) Lh δ₁s

    ------------------------------------------------------------------
    -- The hypothesis's clause at the source descriptor
    ------------------------------------------------------------------

    eqRep : repL Xs₁ c₁ ≡ T
    eqRep = trans (repL-rename (ρL e₁) (ρR e₁) Xs cc) (renameTy-id T)

    gH : GoodI δH
    gH = GoodI-extOnlyI {T = repL Xs₁ c₁} {δ = δ₁s} (onlyLeafS-good d le′ cH₁)
      (GoodI-↑ {δ = srcI h ↑ᴵ e} (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)

    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w₁ δH (Vl′ ⦂∀ AL [ T ]) (⇑ᵗᵐ Vr′)
    clauseH s≤ =
      ℰ-down d s≤ p₁ w₁ gH
        (ℰᵍ-≡ eqL (shift-term T₀ Vr′)
          (ℰᵍ-map d n′ w₁
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le′) l p₁ w″ a)
            (OnlyCl-mono d 0 n p₁ e
              (𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp)) e₁ le′ cH₁ ocH)))
      where
      eqδ : ∀ X → δl δ₁s X ≡ renameᵗ (toRenameᵗ ρ) (δl δ X)
      eqδ X = renameTy-id _

      eqL : renameᵗᵐ (ρL e₁) Vl′ ⦂∀ substᵗ (extsᵗ (δl δ₁s)) A
              [ repL Xs₁ c₁ ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong₃ (λ M C U → M ⦂∀ C [ U ]) (renameᵗᵐ-id Vl′)
        (trans (substᵗ-cong A (exts-cong eqδ))
          (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A)))))
        eqRep

    -- the right's value is typed
    typedH : Typedᴿ w₁ (substᵗ (δr δH) C′) (⇑ᵗᵐ Vr′)
    typedH =
      subst (Typedᴿ w₁ _) (shift-term T₀ Vr′)
        (Typedᴿ-≡ eqTy (Typedᴿ-mono e₁ (Typedᴿ-mono e (proj₁ hyp))))
      where
      eqTy : renameᵗ (toRenameᵗ (ρR e₁))
               (renameᵗ (toRenameᵗ (ρR e)) (substᵗ (δr (srcI h)) C′))
        ≡ substᵗ (δr δH) C′
      eqTy = trans (cong (renameᵗ (toRenameᵗ (ρR e₁)))
                     (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′))
        (renameᵗ-subst (toRenameᵗ (ρR e₁)) _ C′)

    ------------------------------------------------------------------
    -- The induction hypothesis's hypotheses, in every future of w₁
    ------------------------------------------------------------------

    module IH {w″} (e″ : w″ ⊒ w₁) where

      E₁ : w₁ ⊒ w
      E₁ = ⊒-trans e₁ e

      E : ∀ {w₃} → w₃ ⊒ w₁ → w₃ ⊒ w
      E e₃ = ⊒-trans e₃ E₁

      -- the old variables at w₁, the target's and the source's
      Dt : ∀ {w₃} (e₃ : w₃ ⊒ w₁) → δ₁ ↑ᴵ e₃ ≈ᴵ δ ↑ᴵ E e₃
      Dt e₃ = ≈ᴵ-trans (↑ᴵ-resp (↑ᴵ-trans δ e₁ e) e₃) (↑ᴵ-trans δ e₃ E₁)

      Ds : ∀ {w₃} (e₃ : w₃ ⊒ w₁) → δ₁s ↑ᴵ e₃ ≈ᴵ srcI h ↑ᴵ E e₃
      Ds e₃ =
        ≈ᴵ-trans (↑ᴵ-resp (↑ᴵ-trans (srcI h) e₁ e) e₃)
          (↑ᴵ-trans (srcI h) e₃ E₁)

      ρE₁ : ρL E₁ ≡ ρ
      ρE₁ = ∘↪-idˡ ρ

      -- the right's old store variables, renamed into w₃
      ρSE : ∀ {w₃} (e₃ : w₃ ⊒ w₁) X
        → toRenameᵗ (ρS (E e₃)) X ≡ toRenameᵗ (ρS e₃) (suc (toRenameᵗ ρs X))
      ρSE e₃ X =
        trans (toRenameᵗ-∘ (ρS e₃) (ρS e₁ ∘↪ ρs) X)
          (cong (toRenameᵗ (ρS e₃))
            (trans (toRenameᵗ-∘ (ρS e₁) ρs X)
              (embed-var T₀ (toRenameᵗ ρs X))))

      -- the left's environment (as in case 6) and the right's: the
      -- `gen` body's, renamed into w″
      hL : ∀ X → CastL.σC (sL h) ρ T (ρL e″) X ≡ δl (δtβ ↑ᴵ e″) X
      hL zero = refl
      hL (suc X) =
        trans (CastL.σC-suc (sL h) ρ T (ρL e″) X)
          (trans (sym (renameᵗ-comp (toRenameᵗ ρ) (toRenameᵗ (ρL e″))
                         (δl δ X)))
            (cong (renameᵗ (toRenameᵗ (ρL e″))) (sym (renameTy-id _))))

      sL₂ : SubstEnv∼ (extᵐ ν) (renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)))
        (δl (δtβ ↑ᴵ e″))
      sL₂ = CastL.envL (sL h) ρ T (ρL e″) hL

      νe : Env∼ (storeR w′)
      νe = renameEnv∼ ρs (νR h)

      Gs : SubstEnv∼ (genᵐ ν′) (genᵐ νe) (extsᵗ σe)
      Gs = gen-SubstEnv∼ (renSE ρs (sR h))

      νR₂ : Env∼ (storeR w″)
      νR₂ = renameEnv∼ (ρS e″) (genᵐ νe)

      σ₂ : suc Δ′ ⇒ˢ storeR w″
      σ₂ Y = renameᵗ (toRenameᵗ (ρS e″)) (extsᵗ σe Y)

      sR₂ : SubstEnv∼ (genᵐ ν′) νR₂ σ₂
      sR₂ = renSE (ρS e″) Gs

      σeq : ∀ Y → renameᵗ (toRenameᵗ (ρS (E e″))) (σR h Y) ≡ σ₂ (suc Y)
      σeq Y =
        trans (renameᵗ-cong (σR h Y) (ρSE e″))
          (sym (trans (cong (renameᵗ (toRenameᵗ (ρS e″)))
                         (renameᵗ-comp (toRenameᵗ ρs) suc (σR h Y)))
            (renameᵗ-comp (λ X → suc (toRenameᵗ ρs X))
              (toRenameᵗ (ρS e″)) (σR h Y))))

      -- the closure of the old leaves, moved to w″
      module FreshAt (δX : Interp Δ Δ′ (ΔL w) (ΔR w))
          (DX : ∀ {w₃} (e₃ : w₃ ⊒ w₁)
            → ((δX ↑ᴵ e) ↑ᴵ e₁) ↑ᴵ e₃ ≈ᴵ δX ↑ᴵ E e₃)
          {Ψ : Corr Δ Δ′}
          (hP : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
            → FreshP d both w (leaf δX Z) (δl δ Z) (σR h Y′))
          (hO : ∀ {Z} → Ψ ∋ Z only → FreshO d w (leaf δX Z) (δl δ Z))
          (hR : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′ → FreshR d w (leaf δX Z) (σR h Y′))
        where

        δ₁X = (δX ↑ᴵ e) ↑ᴵ e₁

        fP : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
          → FreshP d both w″ (leaf (δ₁X ↑ᴵ e″) Z) (δl (δ₁ ↑ᴵ e″) Z)
              (σ₂ (suc Y′))
        fP {Z} {Y′} x =
          subst₂ (FreshP d both _ (leaf (δ₁X ↑ᴵ e″) Z))
            (sym (δl≡ (Dt e″) Z)) (σeq Y′)
            (FreshP-resp {rk = both} (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshP-↑ {d = d} (E e″) {L = leaf δX Z} {rk = both} (hP x)))

        fO : ∀ {Z} → Ψ ∋ Z only
          → FreshO d w″ (leaf (δ₁X ↑ᴵ e″) Z) (δl (δ₁ ↑ᴵ e″) Z)
        fO {Z} o =
          subst (FreshO d _ (leaf (δ₁X ↑ᴵ e″) Z)) (sym (δl≡ (Dt e″) Z))
            (FreshO-resp (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshO-↑ {d = d} (E e″) {L = leaf δX Z} (hO o)))

        fR : ∀ {Z Y′} → Ψ ∋ Z ↔ Y′
          → FreshR d w″ (leaf (δ₁X ↑ᴵ e″) Z) (σ₂ (suc Y′))
        fR {Z} {Y′} x =
          subst (FreshR d _ (leaf (δ₁X ↑ᴵ e″) Z)) (σeq Y′)
            (FreshR-resp (≈ˡ-sym (leaf≈ (DX e″) Z))
              (FreshR-↑ {d = d} (E e″) {L = leaf δX Z} (hR x)))

      module Tg = FreshAt δ Dt (freshP h) (freshO h) (freshR h)
      module Sc = FreshAt (srcI h) Ds (freshPS h) (freshOS h) (freshRS h)

      gLs = leafBelowS-good d le′ cT₁

      -- X's own leaves: the clause leaves' closure (the oracle), and a
      -- store variable on the right
      fPX : FreshP d both w₁ Ls T (＇ zero)
      fPX = subst (λ U → FreshP d both w₁ Ls U (＇ zero)) eqRep
        (proj₁ (oracle-all d n′) le′ ≤-refl cT₁
          (WFDesc-rename (ρL e₁) (ρR e₁) cc wf) (＇ zero) refl)

      fOX : FreshO d w₁ Lh T
      fOX = subst (FreshO d w₁ Lh) eqRep
        (proj₂ (oracle-all d n′) le′ ≤-refl cH₁)

      gtβ : GoodI δtβ
      gtβ = GoodI-extPairI {T = T} {T′ = ιT w₁ (＇ zero)} {δ = δ₁} gLs
        (GoodI-↑ {δ = δe} (GoodI-↑ {δ = δ} (good h) e) e₁)

      gS : GoodI δS
      gS = GoodI-extPairI {T = T} {T′ = ιT w₁ (＇ zero)} {δ = δ₁s}
        (onlyLeafS-good d le′ cH₁)
        (GoodI-↑ {δ = srcI h ↑ᴵ e} (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)

      hyp₂ : CastHyp (gonly Φs) (pair Φt) d w″ (δtβ ↑ᴵ e″) (extᵐ ν)
        (genᵐ ν′)
      hyp₂ = record
        { sL = sL₂
        ; σR = σ₂
        ; sR = sR₂
        ; ls = leaf (δS ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δtβ} gtβ e″
        ; goodS = GoodI-↑ {δ = δS} gS e″
        ; freshP = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = Ls} {rk = both} fPX
            ; (↔-pair x) → Tg.fP x }
        ; freshO = λ { (only-pair o) → Tg.fO o }
        ; freshR = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = Ls}
                (storeFreshR {d = d} {N = n′} {w = w₁} {L = Ls} gLs
                  {γ′ = zero})
            ; (↔-pair x) → Tg.fR x }
        ; freshPS = λ { (↔-gonly x) → Sc.fP x }
        ; freshOS = λ
            { only-gonly-here → FreshO-↑ {d = d} e″ {L = Lh} fOX
            ; (only-gonly o) → Sc.fO o }
        ; freshRS = λ { (↔-gonly x) → Sc.fR x }
        ; starFree = λ
            { zero ne′ eq → ne′ refl
            ; (suc Z) ne′ eq → starFree h Z ne′
                (ren≡★ (toRenameᵗ (ρL (E e″)))
                  (trans (sym (δl≡ (Dt e″) Z)) eq)) }
        ; starFreeR = λ
            { zero ne′ ()
            ; (suc Y) ne′ eq → starFreeR h Y ne′
                (ren≡★ (toRenameᵗ (ρS (E e″))) (trans (σeq Y) eq)) }
        ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
        ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
        }
        where
        module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
            (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
              ≡ renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)) ‼ X)
            {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ νR₂ ‼ Y) where

          e₃ : w‴ ⊒ w₁
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = E e₃

          δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
          δ₂t = (δtβ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δtβ ↑ᴵ e″) ⟪ leaf (δS ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δ₁ e‴ e″) Z)
            (leaf≈ (Dt e₃) Z))

          lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δ₁s e‴ e″) Z)
            (leaf≈ (Ds e₃) Z))

          ρLeq : ∀ X → toRenameᵗ (ρL e‴) (CastL.πL (sL h) ρ T (ρL e″) X)
            ≡ toRenameᵗ (ρL E′) X
          ρLeq X = trans (to-∘∘ (ρL e‴) (ρL e″) ρ X)
            (cong (λ r → toRenameᵗ ((ρL e‴ ∘↪ ρL e″) ∘↪ r) X) (sym ρE₁))

          -- the old variables keep their modes in νL′
          eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
          eνL′ X = trans (cong (νL′ ‼_) (sym (ρLeq X)))
            (trans (eνL (CastL.πL (sL h) ρ T (ρL e″) X))
              (CastL.eπL (sL h) ρ T (ρL e″) X))

          sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

          aL : Agree suc
            (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
          aL = agree-ren {ν₂ = νL′} {νL′} (CastL.πL (sL h) ρ T (ρL e″))
            (toRenameᵗ (ρL e‴)) (toRenameᵗ (ρL E′))
            (CastL.eπL (sL h) ρ T (ρL e″)) eνL eνL′ refl ρLeq
            (CastL.envL-old (sL h) ρ T (ρL e″) hL)

          -- the right's old variables: the `gen` body's environment
          -- has the store's casts, shifted past α′
          π₁ : storeR w ⇒ʳ suc (storeR w′)
          π₁ X = suc (toRenameᵗ ρs X)

          e₁′ : ∀ X → genᵐ νe ‼ π₁ X ≡ νR h ‼ X
          e₁′ = renameEnv∼-preserves ρs (νR h)

          prs = renameEnv∼-preserves ρs (νR h)

          sh : ∀ {A′ B′} (c₀ : νR h ⊢ A′ ∼ B′)
            → rename∼ {μ = νe} {genᵐ νe} suc (λ Y → refl)
                (rename∼ {μ = νR h} {νe} (toRenameᵗ ρs) prs c₀)
              ≅ᶜ rename∼ {μ = νR h} {genᵐ νe} π₁ e₁′ c₀
          sh c₀ = ren-ren prs (λ Y → refl) e₁′ (λ X → refl) c₀

          a₀ : Agree suc (renAfter {ν′ = genᵐ νe} π₁ e₁′ (sR h)) Gs
          aself a₀ X = sh (SubstEnv∼.self (sR h) X)
          ato a₀ X q q′ = sh (SubstEnv∼.to-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.to-★ (sR h) X) q q′)
          afrom a₀ X q q′ = sh (SubstEnv∼.from-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.from-★ (sR h) X) q q′)
          acto a₀ X q q′ = sh (SubstEnv∼.cross-to-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-to-★ (sR h) X) q q′)
          acfrom a₀ X q q′ = sh (SubstEnv∼.cross-from-★ (sR h) X q)
            ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-from-★ (sR h) X) q q′)

          π₃ : storeR w ⇒ʳ storeR w″
          π₃ X = toRenameᵗ (ρS e″) (π₁ X)

          e₃′ : ∀ X → νR₂ ‼ π₃ X ≡ νR h ‼ X
          e₃′ X = trans (renameEnv∼-preserves (ρS e″) (genᵐ νe) (π₁ X))
            (e₁′ X)

          a₁ : Agree suc (renAfter {ν′ = νR₂} π₃ e₃′ (sR h)) sR₂
          a₁ = agree-ren {ν₂ = νR₂} {νR₂} π₁ (toRenameᵗ (ρS e″)) π₃ e₁′
            (renameEnv∼-preserves (ρS e″) (genᵐ νe)) e₃′ refl (λ X → refl)
            a₀

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
          pw₂ X = sym (trans (ρSE e₃ X) (toRenameᵗ-∘ (ρS e‴) (ρS e″) _))

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (π₃ Y)) (e₃′ Y))

          aR : Agree suc (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

          -- the new variable: its world casts are `refl∼` on the left,
          -- `？α′` and `α′!` on the right

          selfZ : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZ Wl =
            trans (cong (λ cc → Wl ⟨ ⌈ rename∼ (toRenameᵗ (ρL e‴)) h‴ cc ⌉ ⟩)
                    (refl-rename (toRenameᵗ (ρL e″)) h″ T))
              (trans (cong (λ cc → Wl ⟨ ⌈ cc ⌉ ⟩)
                       (refl-rename (toRenameᵗ (ρL e‴)) h‴
                         (renameᵗ (toRenameᵗ (ρL e″)) T)))
                (cong (λ A₀ → Wl ⟨ ⌈ refl∼ {μ = νL′} A₀ ⌉ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρL e″))
                            (toRenameᵗ (ρL e‴)) T)
                    (renameᵗ-cong T
                      (λ X → sym (toRenameᵗ-∘ (ρL e‴) (ρL e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρL e″) (renameEnv∼ ρ (νL h))
            h‴ = eνL

          selfZF : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = flipᵐ νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZF Wl = ≅ᶜ-⟨⟩ Wl (sym-≅ (⟨⟩-inj (selfZ Wl)) ⟫ sym-refl _)

          τL : ΔL w₁ ↪ᵗ ΔL w‴
          τL = (id↪ᵗ ∘↪ ρL e‴) ∘↪ ρL e″

          τR : ΔR w₁ ↪ᵗ ΔR w‴
          τR = (id↪ᵗ ∘↪ ρR e‴) ∘↪ ρR e″

          eT : renameᵗ (toRenameᵗ (ρL e₃)) T
            ≡ renameᵗ (toRenameᵗ τL) (repL Xs₁ c₁)
          eT = trans (cong (λ r → renameᵗ (toRenameᵗ (r ∘↪ ρL e″)) T)
                       (sym (∘↪-idˡ (ρL e‴))))
            (cong (renameᵗ (toRenameᵗ τL)) (sym eqRep))

          eα : toRenameᵗ (ιʷ w‴) (toRenameᵗ (ρS e‴) (toRenameᵗ (ρS e″) zero))
            ≡ renameVar τR β″
          eα = sym (trans (toRenameᵗ-∘ (id↪ᵗ ∘↪ ρR e‴) (ρR e″) β″)
            (trans (cong (λ r → toRenameᵗ r (toRenameᵗ (ρR e″) β″))
                     (∘↪-idˡ (ρR e‴)))
              (trans (cong (toRenameᵗ (ρR e‴)) (coh e″ zero))
                (coh e‴ (toRenameᵗ (ρS e″) zero)))))

          g₂t : GoodI δ₂t
          g₂t = GoodI-↑ {δ = δtβ ↑ᴵ e″} (GoodI-↑ {δ = δtβ} gtβ e″) e‴

          g₂s : GoodI δ₂s
          g₂s = GoodI-↑ {δ = δS ↑ᴵ e″} (GoodI-↑ {δ = δS} gS e″) e‴

          new : ∀ k {v′} (eq′ : genᵐ ν′ ‼ zero ≡ v′) (t′ : ★ToVar v′)
            → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
                (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t
                (λ V → V ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩)
                (λ V → V ⟨ ⌈ fromW (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν
                                    sR₂) zero eq′ t′ ⌉ ⟩)
          new k refl from★-dynamic =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZ V)) (λ V → refl)
              (GenLeaves.genFromBase le′ Xs₁ β″ Ys₁ c₁ τL τR d g₂t
                (λ r → r) (λ r → r) eT _ eα k)

          newF : ∀ k {v′} (eq′ : flipᵐ (genᵐ ν′) ‼ zero ≡ v′)
              (t′ : VarTo★ v′)
            → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
                (X⊑★ (only-gonly-here {Φ = Φs})) w‴ δ₂t δ₂s
                (λ V → V ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩)
                (λ V → V ⟨ ⌈ toW (flip-SubstEnv∼
                                  (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴))
                                    eν sR₂)) zero eq′ t′ ⌉ ⟩)
          newF k refl to★-dynamic =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZF V)) (λ V → refl)
              (GenLeaves.genToBase le′ Xs₁ β″ Ys₁ c₁ τL τR d g₂s
                (λ r → r) (λ r → r) eT _ eα k)

          var₂ : VarI (gonly Φs) (pair Φt) d w‴ δ₂s δ₂t
            sL‴
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarI-extG d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′) new

          varF₂ : VarI (pair Φt) (gonly Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sL‴)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarI-extGF d w‴ lvs lv (agree-flip aL) (agree-flip aR)
            (CastHyp.varF h E′ eνL′ eν′) newF

      srcEq : (δS ↑ᴵ e″) ≈ᴵ srcI hyp₂
      srcEq = ≈ᴵ-refl

      eqσ : ∀ Y → ((＇ zero •ˢ (σe ↑ˢ e₁)) ↑ˢ e″) Y ≡ σ₂ Y
      eqσ zero = refl
      eqσ (suc Y) = cong (renameᵗ (toRenameᵗ (ρS e″))) (shift-ty T₀ (σe Y))

      preC₂ : PreB w″ (δr (δtβ ↑ᴵ e″)) (σR hyp₂) (⇑ᵗ C′)
      preC₂ =
        PreB-σ eqσ
          (PreB-↑ (PreB-⇑ {T = ιT w₁ (＇ zero)} {T′ = ＇ zero}
            (PreB-↑ (PreB-↑ preC e) e₁)) e″)

      preA₂ : PreB w″ (δr (δtβ ↑ᴵ e″)) (σR hyp₂) D
      preA₂ = PreB-σ eqσ
        (PreB-↑ (PreB-ext D (PreB-↑ (PreB-↑ preA e) e₁) (＇ zero)) e″)

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩
          ≡ Q ⟨ ⌈ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⌉ ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ ⌈ subst∼ (sR hyp₂) c′ ⌉ ⟩ ≡ Q ⟨ ⌈ renameᵐᶜ (ρS e″) cbe ⌉ ⟩
      castR₂ Q =
        ≅ᶜ-⟨⟩ Q
          (≅-sym (rns ρ″ e₂ (ren-after ρ″ e₂ Gs) c′)
          ⟫ ren-≅ e₂ e₂
              (≅-sym (rns (extᵗ ρsv) eg
                (rq-gen (ren-after ρsv (renameEnv∼-preserves ρs (νR h))
                  (sR h)))
                c′))
          ⟫ ≅-sym (ren-≅ e₂ e₂
              (sl-≅ (renameᵗ-shift ρsv (substᵗ σ₀ C′)) _
              ⟫ ren-sl (extᵗ ρsv) eg (substᵗ-shift σ₀ C′)
                  (subst∼ (gen-SubstEnv∼ (sR h)) c′))))
        where
        ρ″ = toRenameᵗ (ρS e″)
        ρsv = toRenameᵗ ρs
        e₂ = renameEnv∼-preserves (ρS e″) (genᵐ νe)

    -- the hypothesis's clause read at the orphan source
    subI : ∀ {N} → SubI (gonlyˢ {Ψ = Φs}) d N w₁ δH δS
    sl≡ (subI) zero = eqRep
    sl≡ (subI) (suc X) = refl
    sr≡ (subI) Y = refl
    sonly (subI) only-here e″ {k} pos lt = 𝒱-X★ d k only-gonly-here _
    sonly (subI) (only-only x) e″ {k} pos lt = 𝒱-X★ d k (only-gonly x) _
    spair (subI) (↔-only x) e″ {k} lt = 𝒱-XY d k (↔-gonly x) _

    -- the casts, by the induction hypothesis
    K : ∀ {s} → s ≤ n′ → ∀ {w″} (e″ : w″ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δH ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δH ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δtβ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉))) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast ⌈ cbe ⌉))) Qr)
    K s≤ e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K {s} s≤ e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡
        (trans (IH.castL₂ e″ Ql)
          (cong (λ c′ → Ql ⟨ c′ ⟩)
            (sym (⌈⌉-renameᵐ (ρL e″) (clρ ρ [ T ]ᶜ)))))
        (trans (IH.castR₂ e″ Qr)
          (cong (λ c′ → Qr ⟨ c′ ⟩) (sym (⌈⌉-renameᵐ (ρS e″) cbe))))
        (ih d (suc j) (gonlyᵖ p₁) r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″)
          (IH.preA₂ e″) ql qr
          (Typedᴿ-≡ (sym (substᵗ-rename (δr (δtβ ↑ᴵ e″)) suc C′)) t ,
           𝒱-resp d (suc j) (gonlyᵖ p₁) _ (IH.srcEq e″)
             (𝒱-at d (suc j) (substᵗ-id A) (subst-varᵗ suc C′)
               (substᵖ gonlyˢ p₁) (gonlyᵖ p₁) _
               (to (𝒱-subst d (suc j) gonlyˢ p₁ _
                     (SubI-↑ (subI {N = suc s}) e″) (s≤s z≤n) (s≤s k≤))
                 q))))

    -- inside the right's reveal: the hypothesis's clause, then the casts
    coreE : ∀ {s} → s ≤ n′
      → ℰ d s r₁ w₁ δtβ Ml₁ (⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩)
    coreE {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w₁ {δ₁ = δH} {δ₂ = δtβ}
        (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉)) (just (cast ⌈ cbe ⌉)) typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K s≤ e″ k≤ ql qr q t)

    ------------------------------------------------------------------
    -- The right's reveal of α′ as T₀ (the right-only lemma)
    ------------------------------------------------------------------

    σtβ σtg : suc Δ′ ⇒ˢ storeR w₁
    σtβ = ＇ zero •ˢ (σe ↑ˢ e₁)
    σtg = (T₀ •ˢ σe) ↑ˢ e₁

    fIR : FreshIR Φt d n′ w′ δe σe
    fIR = record
      { fgoodR = GoodI-↑ {δ = δ} (good h) e
      ; fR = λ {Z} z → FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h z)
      ; forcR = oracleR-all d n′
      }

    hβ : RConvI d n′ w₁ (r-pair {Φ = pair Φt} {X = zero} ↔-here zero)
      δtβ δtg σtβ σtg
    hβ = RConvI-newR e₁ (new-bind T₀) {Ls = Ls} {Lt = Lt} {Tr = T₀} {Tl = T}
      {T = T} (sym (renameTy-id T)) ≤-refl fIR (leafBelowS-good d le′ cT₁)
      (leafBelowS-good d (≤′-refl {n′}) cd)
      (oracleR-all d n′ (≤′-refl {n′}) ≤-refl cd wf T₀ eqT)
      (SealNewR.sealNewR d le′ (≤′-refl {n′}) ≤-refl e₁ Xs Ys cc {Φ = Φt}
        {δt = δe} {σt = σe} {T = T} zero eqT (upRefl d n′))
      (bind-Σ (ΣR w′) T₀)

    pA′ : PreB w′ (δr δe) σe (`∀ D)
    pA′ = PreB-↑ preA e

    psβ : PreS w₁ δtβ δtg σtβ σtg D
    psβ = PreB-ext D (PreB-↑ pA′ e₁) (＇ zero) ,ᵖ
      PreB-↑ (PreB-ext D pA′ T₀) e₁

    revα : MFrame (storeR w₁)
    revα = just (cast 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗♯)

    mβ = r-pair {Φ = pair Φt} {X = zero} ↔-here zero

    K₂ : ∀ {s} → s ≤ n′ → ∀ {w₃} (e₃ : w₃ ⊒ w₁) {k} → k ≤ s → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k r₁ w₃ (δtβ ↑ᴵ e₃) Ql Qr
      → ℰ d k r₁ w₃ (δtg ↑ᴵ e₃) Ql (mplug (renameMFrame (ρS e₃) revα) Qr)
    K₂ s≤ e₃ {k} k≤s {Ql} {Qr} ql qr q =
      ℰᵍ-≡ refl
        (trans (revM-↑ e₃ (rcR-↑ (ρS e₃) mβ σtg) (sealₛ zero) σtβ Qr D)
          (⟨rev⟩-ren (ρS e₃) refl (sealₛ zero) (shift-ty T₀ T₀)
            (trans (open0 T₀ σe D) eBg)))
        (revR d r₁ (RConvI-↑ e₃ hβ) (CR.sR e₃ mβ σtβ σtg (sealₛ zero))
          (PreS-↑ psβ e₃) (≤-trans k≤s s≤) ql qr q)

    inner : ∀ {s} → s ≤ n′
      → ℰ d s r₁ w₁ δtg Ml₁
          (⇑ᵗᵐ Vr′ ⟨ ⌈ cbe ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T₀ ↑ Bt 〗♯ ⟩)
    inner {s} s≤ =
      ℰ-bind₂ d s r₁ r₁ w₁ {δ₁ = δtβ} {δ₂ = δtg} nothing revα (coreE s≤)
        (λ e₃ k≤ ql qr q → K₂ s≤ e₃ k≤ ql qr q)

    ------------------------------------------------------------------
    -- The two type applications
    ------------------------------------------------------------------

    out : ℰ d n′ r₁ w′
      (extPairI T (rightTyS cd) (sem (leafBelowS d (≤′-refl {n′}) cd)) δe)
      (renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ B₀ [ T₀ ])
    out =
      ℰ-pairI (sym eqT)
        (subst (λ X → ℰ d n′ r₁ w′ (extPairI T (ιT w′ T₀) Lt δe)
                        (renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩)
                          ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
                        (renameᵗᵐ ρs (Vr ⟨ ⌈ crW ⌉ ⟩) ⦂∀ X [ T₀ ]))
          eBt (twoSteps d r₁ stepL stepR inner))

  goal = ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》)
    (vr 《 CT.genᵥ ⦃ Bnv = Dnv₀ ⦄ ⦃ z∈B = zD₀ ⦄ ne safe₀ 》)
    (pair→𝒱 d n r₁ w (allPair-from d n r₁ w {Vr = Vr ⟨ ⌈ crW ⌉ ⟩}
      (λ e le cd wf T₀ eqT B₀ eqB → Clause.out e le cd wf T₀ eqT B₀ eqB)))

-- Case 7, from the induction hypothesis at the bodies
case7 : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → CastCase c c′
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (r₁ : pair Φt ⊢ B ⊑ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) (∀ᶜ c) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) ((gen c′) C≢★) ⌉ ⟩)
case7 {C′ = C′} c c′ C≢★ ih Anv z p₁ r₁ d n w h pC pA vl vr hyp
    with substᵗ (σR h) C′ ≟Ty ★
case7 {C′ = C′} c c′ C≢★ ih Anv z p₁ r₁ d n w h pC pA vl vr hyp
    | yes eq = ⊥-elim (only≢★ (σR h) p₁ Anv C≢★ eq)
case7 {C′ = C′} c c′ C≢★ ih Anv z p₁ r₁ d n w h pC pA vl vr hyp
    | no ne = Main.goal c c′ C≢★ ih d n Anv z p₁ r₁ w h pC pA vl vr hyp ne

------------------------------------------------------------------------
-- Case 7 with X left-only in the target too
------------------------------------------------------------------------

-- the left's pure step, counted in `≺`
oneStepL : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w′ : World} {δ : Interp Δ Δ′ (ΔL w′) (ΔR w′)} {Ml Ml₁ : Term (ΔL w′)}
    {Mr : Term (storeR w′)}
  → Ml —→ Ml₁ → (∀ {s} → s ≤ n′ → ℰ d s p w′ δ Ml₁ Mr)
  → ℰ d n′ p w′ δ Ml Mr
oneStepL ≺ {zero} p sl k = ℰ-zero ≺ p _
oneStepL ≺ {suc m} p sl k = ℰ-stepL ≺ m p _ sl (k (n≤1+n m))
oneStepL ≻ {n′} p sl k = ℰ-stepL ≻ n′ p _ sl (k ≤-refl)

-- the right's `gen` cast at a value is a value
genValue : ∀ {Δ Δ′} {ν′ : Env∼ Δ′} {A : Ty (suc Δ)} {C′ : Ty Δ′}
    {D : Ty (suc Δ′)} ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★) {Φs : Corr Δ Δ′}
    (Anv : NonVar A) (p₁ : only Φs ⊢ A ⊑ C′) {Θ} {νR : Env∼ Θ}
    {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ) {V : Term Θ}
  → Value V → Value (V ⟨ ⌈ subst∼ s ((gen c′) C≢★) ⌉ ⟩)
genValue {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s v with substᵗ σ C′ ≟Ty ★
genValue {C′ = C′} c′ C≢★ Anv p₁ {σ = σ} s v | yes eq =
  ⊥-elim (only≢★ σ p₁ Anv C≢★ eq)
genValue {C′ = C′} ⦃ Dnv ⦄ ⦃ zD ⦄ c′ C≢★ Anv p₁ {σ = σ} s v | no ne =
  v 《 CT.genᵥ ⦃ Bnv = substNonVar (extsᵗ σ) Dnv ⦄
         ⦃ z∈B = subst-∈ᵗ zD var-∈ ⦄ ne
         (gen-safe _ ne (substNonVar (extsᵗ σ) Dnv) (subst-∈ᵗ zD var-∈)) 》

-- a right value cast `g` (a `gen`, or a `∀ᶜ`) against a left `∀ᶜ`, X
-- left-only in the source and the target
module MainO {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ T′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (g : ν′ ⊢ C′ ∼ T′)
    (C≢★ : C′ ≢ ★) (T≢★ : T′ ≢ ★)
    (ih : CastCase c g)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
    (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ T′)
    (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′) (preA : PreB w (δr δ) (σR h) T′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr)
  where

  cl₁ : extᵐ (νL h)
    ⊢ substᵗ (extsᵗ (δl δ)) A ∼ substᵗ (extsᵗ (δl δ)) B
  cl₁ = subst∼ (ext-SubstEnv∼ (sL h)) c

  clρ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νL h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)
      ∼ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) B)
  clρ ρ = rename∼ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h))) cl₁

  -- the right's cast, at w: a value at the right's value
  cr : νR h ⊢ substᵗ (σR h) C′ ∼ substᵗ (σR h) T′
  cr = subst∼ (sR h) g

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (oc : OnlyS cd) where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    L : Leaf (ΔL w′) (ΔR w′)
    L = sem (onlyLeafS d le cd)

    -- the target's and the source's interpretation of the bodies: the
    -- same new leaf
    δt₁ δS₁ : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δt₁ = extOnlyI T L δe
    δS₁ = extOnlyI T L (srcI h ↑ᴵ e)

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    AL : Ty (suc (ΔL w′))
    AL = renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)

    Ml₁ : Term (ΔL w′)
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ ⌈ clρ ρ [ T ]ᶜ ⌉ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl)
          (trans (sym (⌈⌉-[] (clρ ρ) T))
            (cong (_[ T ]⇝)
              (sym (⌈⌉-rename _ (extᵗ (toRenameᵗ ρ))
                (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h)))
                cl₁)))))

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extOnlyI {T = T} {δ = srcI h ↑ᴵ e} (onlyLeafS-good d le cd)
      (GoodI-↑ {δ = srcI h} (goodS h) e)

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extOnlyI {T = T} {δ = δe} (onlyLeafS-good d le cd)
      (GoodI-↑ {δ = δ} (good h) e)

    -- the hypothesis's clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w′ δS₁ (Vl′ ⦂∀ AL [ T ]) Vr′
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ eqL refl
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (𝒱→only d n Anv z p₁ C≢★ w (proj₂ hyp) e le cd oc)))
      where
      eqL : Vl′ ⦂∀ substᵗ (extsᵗ (δl (srcI h ↑ᴵ e))) A [ T ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong (λ C → Vl′ ⦂∀ C [ T ])
        (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A))))

    typedH : Typedᴿ w′ (substᵗ (δr δS₁) C′) Vr′
    typedH = Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
      (Typedᴿ-mono e (proj₁ hyp))

    module IH {w″} (e″ : w″ ⊒ w′) where

      E : ∀ {w₃} → w₃ ⊒ w′ → w₃ ⊒ w
      E e₃ = ⊒-trans e₃ e

      hL : ∀ X → CastL.σC (sL h) ρ T (ρL e″) X ≡ δl (δt₁ ↑ᴵ e″) X
      hL zero = refl
      hL (suc X) =
        trans (CastL.σC-suc (sL h) ρ T (ρL e″) X)
          (sym (renameᵗ-comp (toRenameᵗ ρ) (toRenameᵗ (ρL e″)) (δl δ X)))

      sL₂ : SubstEnv∼ (extᵐ ν) (renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)))
        (δl (δt₁ ↑ᴵ e″))
      sL₂ = CastL.envL (sL h) ρ T (ρL e″) hL

      sR₂ = renSE (ρS e″) (renSE ρs (sR h))

      hyp₂ : CastHyp (only Φs) (only Φt) d w″ (δt₁ ↑ᴵ e″) (extᵐ ν) ν′
      hyp₂ = record
        { sL = sL₂
        ; σR = (σR h ↑ˢ e) ↑ˢ e″
        ; sR = sR₂
        ; ls = leaf (δS₁ ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δt₁} gt₁ e″
        ; goodS = GoodI-↑ {δ = δS₁} gS₁ e″
        ; freshP = λ
            { (↔-only {X = Z} x) → FreshP-↑ {d = d} e″ {L = leaf δe Z}
                {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)) }
        ; freshO = λ
            { only-here → FreshO-↑ {d = d} e″ {L = L}
                (proj₂ (oracle-all d n′) le ≤-refl cd)
            ; (only-only {X = Z} o) → FreshO-↑ {d = d} e″ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)) }
        ; freshR = λ
            { (↔-only {X = Z} x) → FreshR-↑ {d = d} e″ {L = leaf δe Z}
                (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
        ; freshPS = λ
            { (↔-only {X = Z} x) → FreshP-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { only-here → FreshO-↑ {d = d} e″ {L = L}
                (proj₂ (oracle-all d n′) le ≤-refl cd)
            ; (only-only {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { (↔-only {X = Z} x) → FreshR-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
        ; starFree = λ
            { zero ne′ eq → ne′ refl
            ; (suc Z) ne′ eq → starFree h Z ne′
                (ren≡★ (toRenameᵗ ρ) (ren≡★ (toRenameᵗ (ρL e″)) eq)) }
        ; starFreeR = λ Y ne′ eq → starFreeR h Y ne′
            (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e″)) eq))
        ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
        ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
        }
        where
        νe : Env∼ (storeR w′)
        νe = renameEnv∼ ρs (νR h)

        module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
            (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
              ≡ renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)) ‼ X)
            {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
              ≡ renameEnv∼ (ρS e″) νe ‼ Y) where

          e₃ : w‴ ⊒ w′
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = E e₃

          δ₂t δ₂s : Interp (suc Δ) Δ′ (ΔL w‴) (ΔR w‴)
          δ₂t = (δt₁ ↑ᴵ e″) ↑ᴵ e‴
          δ₂s = ((δt₁ ↑ᴵ e″) ⟪ leaf (δS₁ ↑ᴵ e″) ⟫) ↑ᴵ e‴

          lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
          lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

          lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
          lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcI h ↑ᴵ e) e‴ e″) Z)
            (leaf≈ (↑ᴵ-trans (srcI h) e₃ e) Z))

          ρLeq : ∀ X → toRenameᵗ (ρL e‴) (CastL.πL (sL h) ρ T (ρL e″) X)
            ≡ toRenameᵗ (ρL E′) X
          ρLeq = to-∘∘ (ρL e‴) (ρL e″) ρ

          -- the old variables keep their modes in νL′
          eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
          eνL′ X = trans (cong (νL′ ‼_) (sym (ρLeq X)))
            (trans (eνL (CastL.πL (sL h) ρ T (ρL e″) X))
              (CastL.eπL (sL h) ρ T (ρL e″) X))

          sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

          aL : Agree suc
            (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
          aL = agree-ren {ν₂ = νL′} {νL′} (CastL.πL (sL h) ρ T (ρL e″))
            (toRenameᵗ (ρL e‴)) (toRenameᵗ (ρL E′))
            (CastL.eπL (sL h) ρ T (ρL e″)) eνL eνL′ refl ρLeq
            (CastL.envL-old (sL h) ρ T (ρL e″) hL)

          prs = renameEnv∼-preserves ρs (νR h)

          π₃ : storeR w ⇒ʳ storeR w″
          π₃ X = toRenameᵗ (ρS e″) (toRenameᵗ ρs X)

          e₃′ : ∀ X → renameEnv∼ (ρS e″) νe ‼ π₃ X ≡ νR h ‼ X
          e₃′ X = trans (renameEnv∼-preserves (ρS e″) νe (toRenameᵗ ρs X))
            (prs X)

          a₁ : Agree (λ Y → Y) (renAfter {ν′ = renameEnv∼ (ρS e″) νe} π₃ e₃′
                 (sR h)) sR₂
          a₁ = agree-ren {ν₂ = renameEnv∼ (ρS e″) νe}
            {renameEnv∼ (ρS e″) νe} (toRenameᵗ ρs) (toRenameᵗ (ρS e″)) π₃
            prs (renameEnv∼-preserves (ρS e″) νe) e₃′ refl (λ X → refl)
            (agree-refl (renSE ρs (sR h)))

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
          pw₂ = to-∘∘ (ρS e‴) (ρS e″) ρs

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (π₃ Y)) (e₃′ Y))

          aR : Agree (λ Y → Y)
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁


          selfZ : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZ Wl =
            trans (cong (λ cc → Wl ⟨ ⌈ rename∼ (toRenameᵗ (ρL e‴)) h‴ cc ⌉ ⟩)
                    (refl-rename (toRenameᵗ (ρL e″)) h″ T))
              (trans (cong (λ cc → Wl ⟨ ⌈ cc ⌉ ⟩)
                       (refl-rename (toRenameᵗ (ρL e‴)) h‴
                         (renameᵗ (toRenameᵗ (ρL e″)) T)))
                (cong (λ A₀ → Wl ⟨ ⌈ refl∼ {μ = νL′} A₀ ⌉ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρL e″))
                            (toRenameᵗ (ρL e‴)) T)
                    (renameᵗ-cong T
                      (λ X → sym (toRenameᵗ-∘ (ρL e‴) (ρL e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρL e″) (renameEnv∼ ρ (νL h))
            h‴ = eνL

          selfZF : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩
              ≡ Wl ⟨ ⌈ refl∼ {μ = flipᵐ νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⌉ ⟩
          selfZF Wl = ≅ᶜ-⟨⟩ Wl (sym-≅ (⟨⟩-inj (selfZ Wl)) ⟫ sym-refl _)

          g₀ : GoodI δe
          g₀ = GoodI-↑ {δ = δ} (good h) e

          new : ∀ k → CastRel d k (X⊑★ (only-here {Φ = Φs}))
            (X⊑★ (only-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ ⌈ SubstEnv∼.self sL‴ zero ⌉ ⟩)
            (λ V → V)
          new k {Wl} {Wr} wl wr r =
            subst (λ M → ℰ d k (X⊑★ (only-here {Φ = Φt})) w‴ δ₂t
                           M Wr)
              (sym (selfZ Wl))
              (CastRel-resp d k (X⊑★ only-here) (X⊑★ only-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfO-only d k le {w′} cd δe g₀ e₃)
                wl wr (here→ d k w‴ refl r))

          newF : ∀ k → CastRel d k (X⊑★ (only-here {Φ = Φt}))
            (X⊑★ (only-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ ⌈ SubstEnv∼.self (flip-SubstEnv∼ sL‴) zero ⌉ ⟩)
            (λ V → V)
          newF k {Wl} {Wr} wl wr r =
            subst (λ M → ℰ d k (X⊑★ (only-here {Φ = Φs})) w‴ δ₂s
                    M Wr)
              (sym (selfZF Wl))
              (CastRel-resp d k (X⊑★ only-here) (X⊑★ only-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfO-only d k le {w′} cd (srcI h ↑ᴵ e)
                  (GoodI-↑ {δ = srcI h} (goodS h) e) e₃)
                wl wr (here→ d k w‴ refl r))

          var₂ : VarI (only Φs) (only Φt) d w‴ δ₂s δ₂t
            sL‴
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarI-ext d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′) new
            (λ k → λ { refl () }) (λ k → λ { refl () })

          varF₂ : VarI (only Φt) (only Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sL‴)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarI-ext d w‴ lv lvs (agree-flip aL) (agree-flip aR)
            (CastHyp.varF h E′ eνL′ eν′) newF (λ k → λ { refl () })
            (λ k → λ { refl () })

      preC₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) (σR hyp₂) C′
      preC₂ = PreB-↑ (PreB-↑ preC e) e″

      preA₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) (σR hyp₂) T′
      preA₂ = PreB-↑ (PreB-↑ preA e) e″

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩
          ≡ Q ⟨ ⌈ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⌉ ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

      castR₂ : ∀ (Q : Term (storeR w″))
        → Q ⟨ ⌈ subst∼ (sR hyp₂) g ⌉ ⟩
          ≡ Q ⟨ ⌈ renameᵐᶜ (ρS e″) (renameᵐᶜ ρs cr) ⌉ ⟩
      castR₂ Q =
        ≅ᶜ-⟨⟩ Q
          (≅-sym (rns ρ″ e₂ (ren-after ρ″ e₂ (renSE ρs (sR h))) g)
          ⟫ ren-≅ e₂ e₂ (≅-sym (rns ρsv prs (ren-after ρsv prs (sR h)) g)))
        where
        ρ″ = toRenameᵗ (ρS e″)
        ρsv = toRenameᵗ ρs
        prs = renameEnv∼-preserves ρs (νR h)
        e₂ = renameEnv∼-preserves (ρS e″) (renameEnv∼ ρs (νR h))

    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉))) Ql)
          (mplug (renameMFrame (ρS e″) (just (cast (renameᵐ⇝ ρs ⌈ cr ⌉))))
            Qr)
    K e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡
        (trans (IH.castL₂ e″ Ql)
          (cong (λ c′ → Ql ⟨ c′ ⟩)
            (sym (⌈⌉-renameᵐ (ρL e″) (clρ ρ [ T ]ᶜ)))))
        (trans (IH.castR₂ e″ Qr)
          (cong (λ c′ → Qr ⟨ c′ ⟩)
            (sym (trans (cong (renameᵐ⇝ (ρS e″)) (⌈⌉-renameᵐ ρs cr))
              (⌈⌉-renameᵐ (ρS e″) (renameᵐᶜ ρs cr))))))
        (ih d (suc j) p₁ r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″) (IH.preA₂ e″) ql qr
          (t , q))

    coreO : ∀ {s} → s ≤ n′
      → ℰ d s r₁ w′ δt₁ Ml₁ (renameᵗᵐ ρs (Vr ⟨ ⌈ cr ⌉ ⟩))
    coreO {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        (just (cast ⌈ clρ ρ [ T ]ᶜ ⌉)) (just (cast (renameᵐ⇝ ρs ⌈ cr ⌉)))
        typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁
      (renameᵗᵐ ρ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (renameᵗᵐ ρs (Vr ⟨ ⌈ cr ⌉ ⟩))
    out = oneStepL d r₁ stepL coreO

  -- when the right's cast is a value at the right's value
  goal : (∀ {Θ} {νR : Env∼ Θ} {σ : Δ′ ⇒ˢ Θ} (s : SubstEnv∼ ν′ νR σ)
           {V : Term Θ} → Value V → Value (V ⟨ ⌈ subst∼ s g ⌉ ⟩))
    → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ ∀ᶜ cl₁ ⌉ ⟩) (Vr ⟨ ⌈ cr ⌉ ⟩)
  goal gv =
    ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) (gv (sR h) vr)
      (only→𝒱 d n Bnv zB r₁ T≢★ w
        (λ e le cd oc →
          ℰᵍ-map d _ _
            (λ l w″ e′ V V′ a → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
            (Clause.out e le cd oc)))

-- case 7 with X left-only in the target, from the induction hypothesis
-- at the left's body against the whole right cast
case7o : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} {D : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    ⦃ Dnv : NonVar D ⦄ ⦃ zD : zero ∈ᵗ D ⦄
    (c′ : genᵐ ν′ ⊢ ⇑ᵗ C′ ∼ D) (C≢★ : C′ ≢ ★)
  → CastCase c ((gen c′) C≢★)
  → ∀ {Φs Φt : Corr Δ Δ′} (Anv : NonVar A) (z : zero ∈ᵗ A)
      (p₁ : only Φs ⊢ A ⊑ C′) (Bnv : NonVar B) (zB : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ `∀ D) d n w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) (`∀ D)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) (∀ᶜ c) ⌉ ⟩)
      (Vr ⟨ ⌈ subst∼ (sR h) ((gen c′) C≢★) ⌉ ⟩)
case7o c c′ C≢★ ih Anv z p₁ Bnv zB r₁ d n w h pC pA vl vr hyp =
  MainO.goal c ((gen c′) C≢★) C≢★ (λ ()) ih d n
    Anv z p₁ Bnv zB r₁ w h pC pA vl vr hyp (genValue c′ C≢★ Anv p₁)
