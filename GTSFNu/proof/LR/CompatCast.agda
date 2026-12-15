module proof.LR.CompatCast where

-- File Charter:
--   * The compatibility lemmas for the cast rules of `proof.LR.CastPrecision`
--     (notes/logrel-dgg.md, Section 7, "Compatibility lemmas"):
--     `⟨⟩⊑⟨⟩` from the cast lemma (`castLemma`), `⊑⟨⟩` from the right
--     cast alone (`castLemmaR`).
--   * The cast lemma's hypotheses at the fundamental lemma's
--     interpretation (`hypF`), as the notes' paper check says:
--     `Φs = Φt = Φ` and `ls = leaf δ`, so the source interpretation is δ
--     itself; the casts are read through the store embeddings (`sL`,
--     `sR` are renamings, `renAfter … idE`), so `subst∼` at them is the
--     renaming that closing the term applies (`subst-ren`); the leaves
--     are store entries, good and closed under conversions
--     (`storeFreshP`, `storeFreshO`, `storeFreshR`); no variable is read
--     as `★` (`starFree`, `starFreeR`: every type is a store variable).
--   * The base cases at the variables (`varFund`, every future world,
--     both environments and their flips): every world cast at Z is
--     `id α`, `α!` or `？α` at Z's store variable α (`Shape`), and α's
--     tag is Z's entry, tagged by Z's right partner if it has one
--     (`VarFacts`); so the base cases are those of a new store variable
--     (`NewVarP` of `proof.LR.CaseGenGen` for a paired Z, `NewVar` of
--     `proof.LR.CaseLGen` for a left-only one).  `genTo`/`genFrom` ask
--     for Z paired and left-only in one Φ, which is impossible.
--   * The interpretation is first put in a canonical form (`storeI`),
--     whose types are literally the store variables, so that the casts
--     `subst∼` reads are the renamings of the program's casts; the
--     relations transfer back by `ℰ-resp`.

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; renameᵐ⇝; ♯-⌈⌉)
open import proof.Coercion using (⌈⌉-renameᵐ)
open import CastTerms using (Term; Value; _⟨_⟩; renameᵗᵐ; ⊢⟨⟩)
open import Elaborate using (dynamic-function-cast)
open import proof.TermRename using (renameEnv∼-∘; toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.EagerCast using (Eager)
open import proof.LR.Desc using (Entry; renameEntry; renameTag)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Semantic
open import proof.LR.Monotone using (GoodI; GoodI-↑)
open import proof.LR.InterpProps using (_≈ᴵ_; δl≡; δr≡; leaf≈; ≈ˡ-refl;
  ≈ᴵ-sym; 𝒱-resp; ℰ-resp; Typedᴿ-resp; ℰᵍ-≡)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ)
open import proof.LR.ConvBase using (↔-only-⊥)
open import proof.LR.ConvLemma using (storeFreshP; storeFreshO; both)
open import proof.LR.ConvRight using (storeFreshR)
open import proof.LR.ConvLambda using (StoreI; preI)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅ᶜ-⟨⟩; renAfter; idE;
  subst-ren; ren-ren′)
open import proof.LR.CastLemma using (CastHyp; VarI; CastRel; toW; fromW)
open import proof.LR.CastInduction using (castLemma)
open import proof.LR.CastLemmaR using (castLemmaR)
open import proof.LR.CaseGenGen using (module NewVarP)
open import proof.LR.CaseLGen using (module NewVar)
open import proof.LR.CompatSubst using (close-ren)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The canonical interpretation
------------------------------------------------------------------------

storeI : (w : World) → Δ ↪ᵗ ΔL w → Δ′ ↪ᵗ storeR w
  → (TyVar Δ → Leaf (ΔL w) (ΔR w)) → Interp Δ Δ′ (ΔL w) (ΔR w)
storeI w ηL ηR ls =
  interp (λ X → ＇ toRenameᵗ ηL X)
    (λ Y → ＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) ls

module _ {Φ : Corr Δ Δ′} {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  storeI≈ : δ ≈ᴵ storeI w ηL ηR (leaf δ)
  δl≡ storeI≈ = δl≡ f
  δr≡ storeI≈ = δr≡ f
  leaf≈ storeI≈ X = ≈ˡ-refl

  storeF : FundI Φ w ηL ηR (storeI w ηL ηR (leaf δ))
  ent storeF = ent f
  δl≡ storeF X = refl
  δr≡ storeF Y = refl
  leaf≡ storeF = leaf≡ f
  tagP storeF = tagP f
  tagO storeF = tagO f
  entL storeF = entL f
  rsealP storeF = rsealP f
  noOrphan storeF = noOrphan f

------------------------------------------------------------------------
-- The world casts at the variables
------------------------------------------------------------------------

-- every cast of s at Z is at the store variable β Z
record Shape {Θ Δ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ ν σ) (β : TyVar Δ → TyVar Θ) : Set where
  field
    shSelf : ∀ Z → SubstEnv∼.self s Z ≅ᶜ id {μ = ν} (＇ β Z)
    shTo : ∀ Z {v} (eq : μ ‼ Z ≡ v) (t : VarTo★ v)
      → Σ[ g ∈ ν ⊢ ＇ β Z ∼★ ]
          (toW s Z eq t
            ≅ᶜ _! ⦃ ＇ β Z ⦄ ⦃ g ⦄ (id {μ = ν} (＇ β Z)) ⦃ nonstar-X ⦄)
    shFrom : ∀ Z {v} (eq : μ ‼ Z ≡ v) (t : ★ToVar v)
      → Σ[ g ∈ ν ⊢★∼ ＇ β Z ]
          (fromW s Z eq t
            ≅ᶜ ？_ ⦃ ＇ β Z ⦄ ⦃ g ⦄ (id {μ = ν} (＇ β Z)) ⦃ nonstar-X ⦄)

open Shape

module _ {Δ Θ₀ Θ} {μ : Env∼ Δ} {ν₀ : Env∼ Θ₀} {ν : Env∼ Θ}
    (ρ₀ : Δ ⇒ʳ Θ₀) (e₀ : ∀ X → ν₀ ‼ ρ₀ X ≡ μ ‼ X)
    (ρ : Θ₀ ⇒ʳ Θ) (e : ∀ X → ν ‼ ρ X ≡ ν₀ ‼ X) where

  private
    s = renAfter {ν′ = ν} ρ e (renAfter {ν′ = ν₀} ρ₀ e₀ (idE {μ = μ}))

  shapeRen : Shape s (λ Z → ρ (ρ₀ Z))
  shSelf shapeRen Z = hrefl
  shTo shapeRen Z eq to★-dynamic = _ , hrefl
  shTo shapeRen Z eq to★-cross = _ , hrefl
  shFrom shapeRen Z eq from★-dynamic = _ , hrefl
  shFrom shapeRen Z eq from★-cross = _ , hrefl

  shapeFlip : Shape (flip-SubstEnv∼ s) (λ Z → ρ (ρ₀ Z))
  shSelf shapeFlip Z = hrefl
  shTo shapeFlip Z eq to★-dynamic = _ , hrefl
  shTo shapeFlip Z eq to★-cross = _ , hrefl
  shFrom shapeFlip Z eq from★-dynamic = _ , hrefl
  shFrom shapeFlip Z eq from★-cross = _ , hrefl

------------------------------------------------------------------------
-- The base cases at the variables
------------------------------------------------------------------------

-- each variable is a store variable whose tag is its entry
record VarFacts (Φ : Corr Δ Δ′) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (βL : TyVar Δ → TyVar (ΔL w))
    (βR : TyVar Δ′ → TyVar (storeR w)) : Set₁ where
  field
    E : TyVar Δ → Entry (ΔL w) (ΔR w)
    leafE : ∀ Z → leaf δ Z ≡ syn (E Z)
    goodV : GoodI δ
    tagPV : ∀ {Z Y} → Φ ∋ Z ↔ Y
      → tag w (βL Z) ≡ (just (toRenameᵗ (ιʷ w) (βR Y)) , E Z)
    tagOV : ∀ {Z} → Φ ∋ Z only → tag w (βL Z) ≡ (nothing , E Z)

open VarFacts

factsF : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → VarFacts Φ w δ (toRenameᵗ ηL) (toRenameᵗ ηR)
E (factsF f) = ent f
leafE (factsF f) = leaf≡ f
goodV (factsF f) = goodF f
tagPV (factsF f) = tagP f
tagOV (factsF f) = tagO f

VarFacts-↑ : ∀ {Φ : Corr Δ Δ′} {w w′ : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {βL βR} → VarFacts Φ w δ βL βR → (e : w′ ⊒ w)
  → VarFacts Φ w′ (δ ↑ᴵ e) (λ Z → toRenameᵗ (ρL e) (βL Z))
      (λ Y → toRenameᵗ (ρS e) (βR Y))
E (VarFacts-↑ v e) Z = renameEntry (ρL e) (ρR e) (E v Z)
leafE (VarFacts-↑ v e) Z = cong (transportLeaf (ρL e) (ρR e)) (leafE v Z)
goodV (VarFacts-↑ {δ = δ} v e) = GoodI-↑ {δ = δ} (goodV v) e
tagPV (VarFacts-↑ {βL = βL} {βR} v e) {Z} {Y} x =
  trans (tags≡ e (βL Z))
    (trans (cong (renameTag (ρL e) (ρR e)) (tagPV v x))
      (cong (λ U → just U , renameEntry (ρL e) (ρR e) (E v Z))
        (coh e (βR Y))))
tagOV (VarFacts-↑ {βL = βL} v e) {Z} o =
  trans (tags≡ e (βL Z)) (cong (renameTag (ρL e) (ρR e)) (tagOV v o))

-- moving a cast relation along equal casts
CastRel-≡ : ∀ d k {Φs Φt : Corr Δ Δ′} {A A′ B B′} {p : Φs ⊢ A ⊑ A′}
    {r : Φt ⊢ B ⊑ B′} {w} {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {fl fl′ : Term (ΔL w) → Term (ΔL w)}
    {fr fr′ : Term (storeR w) → Term (storeR w)}
  → (∀ V → fl V ≡ fl′ V) → (∀ V → fr V ≡ fr′ V)
  → CastRel d k p r w δs δt fl fr → CastRel d k p r w δs δt fl′ fr′
CastRel-≡ d k el er c vl vr a = ℰᵍ-≡ (el _) (er _) (c vl vr a)

module _ (d : Dir) {Φ : Corr Δ Δ′} (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {βL βR}
    (vf : VarFacts Φ w δ βL βR)
    {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {νL : Env∼ (ΔL w)} {νR : Env∼ (storeR w)}
    {σL : Δ ⇒ˢ ΔL w} {σR : Δ′ ⇒ˢ storeR w}
    {sL : SubstEnv∼ ν νL σL} {sR : SubstEnv∼ ν′ νR σR}
    (hL : Shape sL βL) (hR : Shape sR βR) where

  private
    g = goodV vf

    sym⟨⟩ : ∀ {Θ} {μ μ′ : Env∼ Θ} {A B A′ B′} {c : μ ⊢ A ∼ B}
        {c′ : μ′ ⊢ A′ ∼ B′} → c ≅ᶜ c′ → ∀ V → V ⟨ ⌈ c′ ⌉ ⟩ ≡ V ⟨ ⌈ c ⌉ ⟩
    sym⟨⟩ h V = sym (≅ᶜ-⟨⟩ V h)

  varFund : VarI Φ Φ d w δ δ sL sR
  VarI.selfP varFund {Z} {Y′} x x′ k =
    CastRel-≡ d k (sym⟨⟩ (shSelf hL Z)) (sym⟨⟩ (shSelf hR Y′))
      (NewVarP.newSelf d w x x′ g (tagPV vf x) refl (leafE vf Z)
        (leafE vf Z) k)
  VarI.selfPL varFund {Z} {Y′} x x′ k =
    CastRel-≡ d k (sym⟨⟩ (shSelf hL Z)) (λ V → refl)
      (NewVarP.newSelfL d w x x′ g (tagPV vf x) refl (leafE vf Z)
        (leafE vf Z) k)
  VarI.selfO varFund {Z} o o′ k =
    CastRel-≡ d k (sym⟨⟩ (shSelf hL Z)) (λ V → refl)
      (NewVar.newSelf d w o o′ g g (tagOV vf o) (leafE vf Z) (leafE vf Z) k)
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k
      with shTo hL Z eq t | shTo hR Y′ eq′ t′
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr =
    CastRel-≡ d k (sym⟨⟩ hl) (sym⟨⟩ hr)
      (NewVarP.newTo d w x x {δs = δ} g (tagPV vf x) refl (leafE vf Z)
        (leafE vf Z) k gl gr)
  VarI.toO varFund {Z} o eq t k with shTo hL Z eq t
  VarI.toO varFund {Z} o eq t k | gl , hl =
    CastRel-≡ d k (sym⟨⟩ hl) (λ V → refl)
      (NewVar.newTo d w o o g g (tagOV vf o) (leafE vf Z)
        (leafE vf Z) k gl)
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k
      with shFrom hL Z eq t | shFrom hR Y′ eq′ t′
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr =
    CastRel-≡ d k (sym⟨⟩ hl) (sym⟨⟩ hr)
      (NewVarP.newFrom d w x x {δs = δ} g (tagPV vf x) refl
        (leafE vf Z) (leafE vf Z) k gl gr)
  VarI.fromO varFund {Z} o eq t k with shFrom hL Z eq t
  VarI.fromO varFund {Z} o eq t k | gl , hl =
    CastRel-≡ d k (sym⟨⟩ hl) (λ V → refl)
      (NewVar.newFrom d w o o g g (tagOV vf o) (leafE vf Z)
        (leafE vf Z) k gl)
  VarI.genTo varFund x o eq′ t′ k = ⊥-elim (↔-only-⊥ x o)
  VarI.genFrom varFund o x eq′ t′ k = ⊥-elim (↔-only-⊥ x o)

------------------------------------------------------------------------
-- The cast lemma's hypotheses
------------------------------------------------------------------------

module _ (d : Dir) {Φ : Corr Δ Δ′} {w : World} {ηL ηR} {ls}
    (f : FundI Φ w ηL ηR (storeI w ηL ηR ls)) where

  private
    δ⁰ = storeI w ηL ηR ls
    g = goodF f

  hypF : ∀ {ν ν′} → CastHyp Φ Φ d w δ⁰ ν ν′
  CastHyp.νL (hypF {ν} {ν′}) = renameEnv∼ ηL ν
  CastHyp.sL (hypF {ν} {ν′}) =
    renAfter {ν′ = renameEnv∼ ηL ν} (toRenameᵗ ηL)
      (renameEnv∼-preserves ηL ν) idE
  CastHyp.νR (hypF {ν} {ν′}) = renameEnv∼ ηR ν′
  CastHyp.σR (hypF {ν} {ν′}) Y = ＇ toRenameᵗ ηR Y
  CastHyp.sR (hypF {ν} {ν′}) =
    renAfter {ν′ = renameEnv∼ ηR ν′} (toRenameᵗ ηR)
      (renameEnv∼-preserves ηR ν′) idE
  CastHyp.ls (hypF {ν} {ν′}) = ls
  CastHyp.good (hypF {ν} {ν′}) = g
  CastHyp.goodS (hypF {ν} {ν′}) = g
  CastHyp.freshP (hypF {ν} {ν′}) {Z} x =
    storeFreshP {d = d} {N = zero} {w = w} (g Z) {rk = both}
  CastHyp.freshO (hypF {ν} {ν′}) {Z} o = storeFreshO {d = d} {w = w} (g Z)
  CastHyp.freshR (hypF {ν} {ν′}) {Z} x =
    storeFreshR {d = d} {N = zero} {w = w} (g Z)
  CastHyp.freshPS (hypF {ν} {ν′}) {Z} x =
    storeFreshP {d = d} {N = zero} {w = w} (g Z) {rk = both}
  CastHyp.freshOS (hypF {ν} {ν′}) {Z} o = storeFreshO {d = d} {w = w} (g Z)
  CastHyp.freshRS (hypF {ν} {ν′}) {Z} x =
    storeFreshR {d = d} {N = zero} {w = w} (g Z)
  CastHyp.starFree (hypF {ν} {ν′}) Z ne ()
  CastHyp.starFreeR (hypF {ν} {ν′}) Y ne ()
  CastHyp.var (hypF {ν} {ν′}) e″ {νL′} eνL {νR′} eν =
    varFund d _ (VarFacts-↑ (factsF f) e″)
      (shapeRen {ν₀ = renameEnv∼ ηL ν} {ν = νL′} (toRenameᵗ ηL)
        (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) eνL)
      (shapeRen {ν₀ = renameEnv∼ ηR ν′} {ν = νR′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) eν)
  CastHyp.varF (hypF {ν} {ν′}) e″ {νL′} eνL {νR′} eν =
    varFund d _ (VarFacts-↑ (factsF f) e″)
      (shapeFlip {ν₀ = renameEnv∼ ηL ν} {ν = νL′} (toRenameᵗ ηL)
        (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) eνL)
      (shapeFlip {ν₀ = renameEnv∼ ηR ν′} {ν = νR′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) eν)

  storeSv : StoreI w δ⁰
  StoreI.varL storeSv X = toRenameᵗ ηL X , refl
  StoreI.varR storeSv Y = toRenameᵗ ηR Y , refl

------------------------------------------------------------------------
-- The cast lemma at the fundamental lemma's interpretations
------------------------------------------------------------------------

-- renaming a cast twice
cast-comp : ∀ {Θ₁ Θ₂} {μ : Env∼ Δ} {A B} (π : Θ₁ ↪ᵗ Θ₂) (η : Δ ↪ᵗ Θ₁)
    (c : μ ⊢ A ∼ B)
  → renameᵐᶜ π (renameᵐᶜ η c) ≅ᶜ renameᵐᶜ (π ∘↪ η) c
cast-comp {μ = μ} π η c =
  ren-ren′ (renameEnv∼-preserves η μ)
    (renameEnv∼-preserves π (renameEnv∼ η μ))
    (renameEnv∼-preserves (π ∘↪ η) μ) (renameEnv∼-∘ π η μ)
    (toRenameᵗ-∘′ π η) c

-- a cast of a program, renamed twice
ren-twice : ∀ {Θ₁ Θ₂} {μ : Env∼ Δ} {A B} (π : Θ₁ ↪ᵗ Θ₂) (η : Δ ↪ᵗ Θ₁)
    (c : μ ⊢ A ∼ B) (V : Term Θ₂)
  → V ⟨ renameᵐ⇝ π (renameᵐ⇝ η ⌈ c ⌉) ⟩
    ≡ V ⟨ ⌈ renameᵐᶜ π (renameᵐᶜ η c) ⌉ ⟩
ren-twice π η c V =
  cong (λ c′ → V ⟨ c′ ⟩)
    (trans (cong (renameᵐ⇝ π) (⌈⌉-renameᵐ η c))
      (⌈⌉-renameᵐ π (renameᵐᶜ η c)))

castAt : ∀ d n {Φ : Corr Δ Δ′} {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {C A : Ty Δ} {C′ A′ : Ty Δ′} (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c → Eager c′ → (p : Φ ⊢ C ⊑ C′) (r : Φ ⊢ A ⊑ A′)
  → FundI Φ w ηL ηR δ → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱 d n p w δ Vl Vr → Typedᴿ w (substᵗ (δr δ) C′) Vr
  → ℰ d n r w δ (Vl ⟨ ⌈ renameᵐᶜ ηL c ⌉ ⟩) (Vr ⟨ ⌈ renameᵐᶜ ηR c′ ⌉ ⟩)
castAt d n {w = w} {ηL} {ηR} {δ} {ν} {ν′} {C′ = C′} {A′ = A′} c c′ ec ec′
    p r f {Vl} {Vr} vl vr a t =
  ℰ-resp d n r w (≈ᴵ-sym (storeI≈ f))
    (ℰᵍ-≡
      (≅ᶜ-⟨⟩ Vl (subst-ren (toRenameᵗ ηL) (renameEnv∼-preserves ηL ν) c))
      (≅ᶜ-⟨⟩ Vr (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR ν′) c′))
      (castLemma c c′ ec ec′ d n p r w (hypF d f⁰)
        (preI (storeSv d f⁰) C′) (preI (storeSv d f⁰) A′) vl vr
        (Typedᴿ-resp C′ (storeI≈ f) t , 𝒱-resp d n p w (storeI≈ f) a)))
  where
  f⁰ = storeF f

------------------------------------------------------------------------
-- ⟨⟩ ⊑ ⟨⟩
------------------------------------------------------------------------

compat-⟨⟩ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ C C′ A A′ p}
    {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ C ⊑ C′ ∶ p
  → (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′) → Eager c → Eager c′
  → (r : Φ ⊢ A ⊑ A′)
  → Φ ∣ γ ⊨ M ⟨ ⌈ c ⌉ ⟩ ⊑ M′ ⟨ ⌈ c′ ⌉ ⟩ ⦂ A ⊑ A′ ∶ r
typedR (compat-⟨⟩ h c c′ ec ec′ r) =
  ⊢⟨⟩ (typedR h) ⌈ c′ ⌉ (♯-⌈⌉ c′ refl)
run (compat-⟨⟩ {C′ = C′} {p = p} h c c′ ec ec′ r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ᵀ d n p r w (just (cast (renameᵐ⇝ ηL ⌈ c ⌉)))
    (just (cast (renameᵐ⇝ ηR ⌈ c′ ⌉))) (closeTyped d n (typedR h) f G)
    (run h d n w ηL ηR δ f σL σR G) K
  where
  K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ p w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) C′) Vr
    → ℰ d n′ r w′ (δ ↑ᴵ e)
        (Vl ⟨ renameᵐ⇝ (ρL e) (renameᵐ⇝ ηL ⌈ c ⌉) ⟩)
        (Vr ⟨ renameᵐ⇝ (ρS e) (renameᵐ⇝ ηR ⌈ c′ ⌉) ⟩)
  K e {n′} le {Vl} {Vr} vl vr a t =
    ℰᵍ-≡
      (trans (sym (≅ᶜ-⟨⟩ Vl (cast-comp (ρL e) ηL c)))
        (sym (ren-twice (ρL e) ηL c Vl)))
      (trans (sym (≅ᶜ-⟨⟩ Vr (cast-comp (ρS e) ηR c′)))
        (sym (ren-twice (ρS e) ηR c′ Vr)))
      (castAt d n′ c c′ ec ec′ p r (FundI-↑ f e) vl vr a t)

------------------------------------------------------------------------
-- ⊑ ⟨⟩
------------------------------------------------------------------------

compat-⊑⟨⟩ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ A p}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ ★ ∶ p
  → (r : Φ ⊢ A ⊑ ★ ⇒ ★)
  → Φ ∣ γ ⊨ M ⊑ M′ ⟨ ⌈ dynamic-function-cast ⌉ ⟩ ⦂ A ⊑ ★ ⇒ ★ ∶ r
typedR (compat-⊑⟨⟩ h r) =
  ⊢⟨⟩ (typedR h) ⌈ dynamic-function-cast ⌉ (♯-⌈⌉ dynamic-function-cast refl)
run (compat-⊑⟨⟩ {p = p} h r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n p r w nothing
    (just (cast (renameᵐ⇝ ηR ⌈ dynamic-function-cast ⌉)))
    (run h d n w ηL ηR δ f σL σR G)
    (λ {w′} e {n′} le vl vr a → castLemmaR d n′ p r w′ vl vr a)
