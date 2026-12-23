module proof.LR.CompatCast where

-- File Charter:
--   * The compatibility lemmas for the cast rules of `proof.LR.CastPrecision`
--     (notes/logrel-dgg.md, Section 7, "Compatibility lemmas"):
--     `⟨⟩⊑⟨⟩` from the cast lemma (`compat-⟨⟩`, which takes the lemma as
--     its first argument, `CastLemma` of `proof.LR.CastLemma`:
--     `compat-⟨⟩ castLemma M⊑ c c′ e e′ r`), `⊑⟨⟩` from the right cast
--     alone (`compat-⊑⟨⟩`, `castLemmaR`).
--   * The cast lemma's hypotheses at the fundamental lemma's
--     interpretation (`hypF`): `Φs = Φt = Φ` and `ls = leaf δ`, so the
--     source interpretation is δ itself; the casts are read through the
--     store embeddings (`sL`, `sR` are renamings, `renAfter … idE`) at
--     the seal environment `none`, so the cast term is the renaming that
--     closing the term applies (`subst-ren`); no variable is read as `★`
--     (`starFree`, `starFreeR`: every type is a store variable).  Φ has
--     no `rvar` (`NoRv Φ`, as for the fundamental lemma), so `rvN` is
--     vacuous.
--   * The base cases at the variables (`varFund`, every future world,
--     both environments and their flips).  Example: Z left-only, read as
--     the store variable α with `tag w α ≡ (nothing , leaf δ Z)`; the
--     world cast `Z!` at mode `X∼★` is `α!` (`Shape`), which a seal
--     environment that keeps α's mode embeds as the tag `α!` (`tagForm`),
--     so `V ⟨α!⟩` is related at `★` through α's tag (`tagO*`).  Every world
--     cast at Z is `id α`, `α!` or `？α`, at either mode (`X∼★ᵍ` or the
--     cross mode `X∼★ᶜ`), and α's tag is Z's leaf, tagged by Z's right
--     partner if it has one (`VarFacts`).  `genTo`/`genFrom` ask for Z
--     paired and left-only in one Φ, which is impossible.
--   * The interpretation is first put in a canonical form (`storeI`),
--     whose types are literally the store variables, so that the casts
--     `subst∼` reads are the renamings of the program's casts; the
--     relations transfer back by `ℰ-resp`.

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _≤_)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉; ⌈_⌉ˢ; renameᵐ⇝; SealEnv; Sealed;
  kept; sealed⁺; sealed⁻; tagVar; projVar; _‼ˢ_; flipˢ)
  renaming (none to noneˢ)
import Coercion as C
open import proof.Coercion using (⌈⌉-valid)
open import CastTerms using (Term; Value; _⟨_⟩; ⊢⟨⟩; _《_》; inj)
open import Elaborate using (dynamic-function-cast)
open import proof.CompileTyping using (dynamic-function-cast-eager)
open import proof.LR.EagerCast using (Eager)
open import proof.TermRename using (renameEnv∼-∘; toRenameᵗ-∘′)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc using (Entry; renameEntry; renameTag)
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Semantic
open import proof.LR.InterpProps using (_≈ᴵ_; δl≡; δr≡; leaf≡; ≈ᴵ-sym;
  𝒱-resp; ℰ-resp; Typedᴿ-resp; ℰᵍ-≡)
open import proof.LR.Expression using (ℰ-bind₂; ℰ-bind₂ᵀ; ℰ-value)
open import proof.LR.ConvBase using (↔-only-⊥; ℰ-zero)
open import proof.LR.ConvLemma using (PreB; preB)
open import proof.LR.SubstLemma using (from; 𝒱-X★; 𝒱-XY)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅-sym; ≅ᶜ-⟨⟩; renAfter;
  idE; subst-ren; ren-ren′)
open import proof.LR.CastSubst using (ig-ren; ig-idE)
open import proof.LR.CastLemma using (sealok-none)
open import proof.LR.CastLemma using (CastHyp; VarI; CastRel; CastLemma;
  toW; fromW; castˢ; ≅ᶜ-⟨⟩ˢ; EnvAt; evE; evC; keepE; keepC; sealE)
open import proof.LR.CastLemmaR using (castLemmaR)
open import proof.LR.CastCases2 using (⌈⌉ˢ-ren)
open import proof.LR.CastCases3 using (starView)
open import proof.LR.IdentityCast using (selfO-id; selfP-id; selfPL-id)
open import proof.LR.CaseLGen using (tagStar; untagAt; star★)
open import proof.LR.CaseGenGen using (tagStarP; untagP)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- The canonical interpretation
------------------------------------------------------------------------

storeI : (w : World) → Δ ↪ᵗ ΔL w → Δ′ ↪ᵗ storeR w
  → (TyVar Δ → Entry (ΔL w) (ΔR w)) → Interp Δ Δ′ (ΔL w) (ΔR w)
storeI w ηL ηR ls =
  interp (λ X → ＇ toRenameᵗ ηL X)
    (λ Y → ＇ toRenameᵗ (ιʷ w) (toRenameᵗ ηR Y)) ls

module _ {Φ : Corr Δ Δ′} {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  storeI≈ : δ ≈ᴵ storeI w ηL ηR (leaf δ)
  δl≡ storeI≈ = δl≡ f
  δr≡ storeI≈ = δr≡ f
  leaf≡ storeI≈ X = refl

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

-- a tag at a variable whose mode the seal environment keeps embeds as a
-- tag, at either mode
tagVarForm : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {α u v}
    (x : Sealed u v) (eq : u ≡ X∼★) (νX : ν ‼ α ≡ v) → v ≡ X∼★
  → Σ[ g ∈ ν ⊢ ＇ α ∼★ ]
      (tagVar s x eq νX (id (＇ α)) nonstar-X
        ≡ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄)
tagVarForm s kept refl νX vX = _ , refl
tagVarForm s sealed⁺ refl νX ()
tagVarForm s sealed⁻ () νX vX

tagForm : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {α}
  → ν ‼ α ≡ μ ‼ α → (g : μ ⊢ ＇ α ∼★)
  → Σ[ g′ ∈ ν ⊢ ＇ α ∼★ ]
      (⌈ _! ⦃ ＇ α ⦄ ⦃ g ⦄ (id (＇ α)) ⦃ nonstar-X ⦄ ⌉ˢ s
        ≡ C._! ⦃ ＇ α ⦄ ⦃ g′ ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄)
tagForm s m (X∼★ᶜ q) = _ , refl
tagForm s {α} m (X∼★ᵍ q) = tagVarForm s (s ‼ˢ α) q refl (trans m q)

-- and a projection as a projection
projVarForm : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {α u v}
    (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ α ≡ v) → v ≡ ★∼X
  → Σ[ g ∈ ν ⊢★∼ ＇ α ]
      (projVar s x eq νX (id (＇ α)) nonstar-X
        ≡ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄)
projVarForm s kept refl νX vX = _ , refl
projVarForm s sealed⁻ refl νX ()
projVarForm s sealed⁺ () νX vX

projForm : ∀ {Θ} {μ ν : Env∼ Θ} (s : SealEnv μ ν) {α}
  → ν ‼ α ≡ μ ‼ α → (g : μ ⊢★∼ ＇ α)
  → Σ[ g′ ∈ ν ⊢★∼ ＇ α ]
      (⌈ ？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (id (＇ α)) ⦃ nonstar-X ⦄ ⌉ˢ s
        ≡ C.？_ ⦃ ＇ α ⦄ ⦃ g′ ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄)
projForm s m (★∼Xᶜ q) = _ , refl
projForm s {α} m (★∼Xᵍ q) = projVarForm s (s ‼ˢ α) q refl (trans m q)

------------------------------------------------------------------------
-- Tags and projections at a store variable
------------------------------------------------------------------------

module _ (d : Dir) (w : World) {Φs Φt : Corr Δ Δ′}
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} where

  -- `α!` alone: related at `★` through α's tag, the source's leaf
  tagO* : ∀ k {X₀} (o : Φs ∋ X₀ only) {α}
    → tag w α ≡ (nothing , leaf δs X₀)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢ ＇ α ∼★)
    → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
        (λ V → V ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V)
  tagO* k o {α} eqT g vl vr a =
    ℰ-value d k ★⊑★ w
      (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》) vr
      (tagStar d k w (substTag (sym eqT) (from (𝒱-X★ d k o w) a)))
    where
    substTag : ∀ {t t′ W W′} → t ≡ t′ → tagRel d k w t W W′
      → tagRel d k w t′ W W′
    substTag refl r = r

  -- `α!` against `β′!`, α tagged by β′
  tagP* : ∀ k {X₀ Y₀} (x : Φs ∋ X₀ ↔ Y₀) {α β′}
    → tag w α ≡ (just (toRenameᵗ (ιʷ w) β′) , leaf δs X₀)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢ ＇ α ∼★) {μ′ : Env∼ (storeR w)}
      (g′ : μ′ ⊢ ＇ β′ ∼★)
    → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
        (λ V → V ⟨ C._! ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V ⟨ C._! ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
  tagP* k x {α} {β′} eqT g g′ vl vr a =
    ℰ-value d k ★⊑★ w
      (vl 《 inj ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ ⦃ Gns = nonstar-X ⦄ 》)
      (vr 《 inj ⦃ Gᵍ = ＇ β′ ⦄ ⦃ G∼★ = g′ ⦄ ⦃ Gns = nonstar-X ⦄ 》)
      (tagStarP d k w (substTag (sym eqT) (refl , from (𝒱-XY d k x w) a)))
    where
    substTag : ∀ {t t′ W W′} → t ≡ t′ → tagRel d k w t W W′
      → tagRel d k w t′ W W′
    substTag refl r = r

  -- `？α` alone
  projO* : ∀ k {X₀} (o : Φt ∋ X₀ only) {α}
    → tag w α ≡ (nothing , leaf δt X₀)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢★∼ ＇ α)
    → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
        (λ V → V ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V)
  projO* zero o eqT g vl vr a = ℰ-zero d (X⊑★ o) w
  projO* (suc j) o eqT g vl vr a =
    untagAt d j w o eqT vr (starView d (suc j) w vl (star★ d j w a))

  -- `？α` against `？β′`
  projP* : ∀ k {X₀ Y₀} (x : Φt ∋ X₀ ↔ Y₀) {α β′}
    → tag w α ≡ (just (toRenameᵗ (ιʷ w) β′) , leaf δt X₀)
    → ∀ {μ : Env∼ (ΔL w)} (g : μ ⊢★∼ ＇ α) {μ′ : Env∼ (storeR w)}
      (g′ : μ′ ⊢★∼ ＇ β′)
    → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
        (λ V → V ⟨ C.？_ ⦃ ＇ α ⦄ ⦃ g ⦄ (C.id (＇ α)) ⦃ nonstar-X ⦄ ⟩)
        (λ V → V ⟨ C.？_ ⦃ ＇ β′ ⦄ ⦃ g′ ⦄ (C.id (＇ β′)) ⦃ nonstar-X ⦄ ⟩)
  projP* zero x eqT g g′ vl vr a = ℰ-zero d (X⊑Y x) w
  projP* (suc j) x eqT g g′ vl vr a =
    untagP d j w x eqT refl vr (starView d (suc j) w vl (star★ d j w a))

------------------------------------------------------------------------
-- The base cases at the variables
------------------------------------------------------------------------

-- each variable is a store variable whose tag is its leaf
record VarFacts (Φ : Corr Δ Δ′) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) (βL : TyVar Δ → TyVar (ΔL w))
    (βR : TyVar Δ′ → TyVar (storeR w)) : Set₁ where
  field
    tagPV : ∀ {Z Y} → Φ ∋ Z ↔ Y
      → tag w (βL Z) ≡ (just (toRenameᵗ (ιʷ w) (βR Y)) , leaf δ Z)
    tagOV : ∀ {Z} → Φ ∋ Z only → tag w (βL Z) ≡ (nothing , leaf δ Z)

open VarFacts

factsF : ∀ {Φ : Corr Δ Δ′} {w ηL ηR} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
  → FundI Φ w ηL ηR δ → VarFacts Φ w δ (toRenameᵗ ηL) (toRenameᵗ ηR)
tagPV (factsF f) {Z} x =
  trans (tagP f x) (cong (λ E → just _ , E) (sym (leaf≡ f Z)))
tagOV (factsF f) {Z} o =
  trans (tagO f o) (cong (λ E → nothing , E) (sym (leaf≡ f Z)))

VarFacts-↑ : ∀ {Φ : Corr Δ Δ′} {w w′ : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {βL βR} → VarFacts Φ w δ βL βR → (e : w′ ⊒ w)
  → VarFacts Φ w′ (δ ↑ᴵ e) (λ Z → toRenameᵗ (ρL e) (βL Z))
      (λ Y → toRenameᵗ (ρS e) (βR Y))
tagPV (VarFacts-↑ {δ = δ} {βL = βL} {βR} v e) {Z} {Y} x =
  trans (tags≡ e (βL Z))
    (trans (cong (renameTag (ρL e) (ρR e)) (tagPV v x))
      (cong (λ U → just U , renameEntry (ρL e) (ρR e) (leaf δ Z))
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
    {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {νL νCL : Env∼ (ΔL w)}
    {νR νCR : Env∼ (storeR w)}
    {σL : Δ ⇒ˢ ΔL w} {σR : Δ′ ⇒ˢ storeR w}
    {sL : SubstEnv∼ ν νL σL} {sR : SubstEnv∼ ν′ νR σR}
    (hL : Shape sL βL) (hR : Shape sR βR)
    (eL : SealEnv νL νCL) (eR : SealEnv νR νCR)
    (mL : ∀ Z → νCL ‼ βL Z ≡ νL ‼ βL Z)
    (mR : ∀ Y → νCR ‼ βR Y ≡ νR ‼ βR Y) where

  private
    -- the casts at hand, read through their shapes
    viaL : ∀ {A B A′ B′} {c : νL ⊢ A ∼ B} {c′ : νL ⊢ A′ ∼ B′} → c ≅ᶜ c′
      → ∀ V → castˢ eL c′ V ≡ castˢ eL c V
    viaL h V = ≅ᶜ-⟨⟩ˢ V eL eL refl (≅-sym h)

    viaR : ∀ {A B A′ B′} {c : νR ⊢ A ∼ B} {c′ : νR ⊢ A′ ∼ B′} → c ≅ᶜ c′
      → ∀ V → castˢ eR c′ V ≡ castˢ eR c V
    viaR h V = ≅ᶜ-⟨⟩ˢ V eR eR refl (≅-sym h)

    cg : ∀ {Θ} {M : Term Θ} {μ : Env∼ Θ} {A B} {c c′ : μ ⊢ A ⇝ B}
      → c ≡ c′ → M ⟨ c′ ⟩ ≡ M ⟨ c ⟩
    cg refl = refl

  varFund : VarI Φ Φ d w δ δ sL eL sR eR
  VarI.selfP varFund {Z} {Y′} x x′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (viaR (shSelf hR Y′))
      (selfP-id d k x x′ w refl)
  VarI.selfPL varFund {Z} x x′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (λ V → refl)
      (selfPL-id d k x x′ w refl)
  VarI.selfO varFund {Z} o o′ k =
    CastRel-≡ d k (viaL (shSelf hL Z)) (λ V → refl)
      (selfO-id d k o o′ w refl)
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k
      with shTo hL Z eq t | shTo hR Y′ eq′ t′
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      with tagForm eL (mL Z) gl | tagForm eR (mR Y′) gr
  VarI.toP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      | gl′ , fl | gr′ , fr =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V))
      (λ V → trans (cg fr) (viaR hr V))
      (tagP* d w k x (tagPV vf x) gl′ gr′)
  VarI.toO varFund {Z} o eq t k with shTo hL Z eq t
  VarI.toO varFund {Z} o eq t k | gl , hl with tagForm eL (mL Z) gl
  VarI.toO varFund {Z} o eq t k | gl , hl | gl′ , fl =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V)) (λ V → refl)
      (tagO* d w k o (tagOV vf o) gl′)
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k
      with shFrom hL Z eq t | shFrom hR Y′ eq′ t′
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      with projForm eL (mL Z) gl | projForm eR (mR Y′) gr
  VarI.fromP varFund {Z} {Y′} x eq t eq′ t′ k | gl , hl | gr , hr
      | gl′ , fl | gr′ , fr =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V))
      (λ V → trans (cg fr) (viaR hr V))
      (projP* d w k x (tagPV vf x) gl′ gr′)
  VarI.fromO varFund {Z} o eq t k with shFrom hL Z eq t
  VarI.fromO varFund {Z} o eq t k | gl , hl with projForm eL (mL Z) gl
  VarI.fromO varFund {Z} o eq t k | gl , hl | gl′ , fl =
    CastRel-≡ d k (λ V → trans (cg fl) (viaL hl V)) (λ V → refl)
      (projO* d w k o (tagOV vf o) gl′)
  VarI.genTo varFund x o eq′ t′ k = ⊥-elim (↔-only-⊥ x o)
  VarI.genFrom varFund o x eq′ t′ k = ⊥-elim (↔-only-⊥ x o)

------------------------------------------------------------------------
-- The cast lemma's hypotheses
------------------------------------------------------------------------

-- the modes an environment in a future keeps, at a renamed variable
keptM : ∀ {Θ Θ′} {ρ : Θ ↪ᵗ Θ′} {νE : Env∼ Θ} (k : EnvAt ρ νE νE) X
  → evC k ‼ toRenameᵗ ρ X ≡ evE k ‼ toRenameᵗ ρ X
keptM k X = trans (keepC k X) (sym (keepE k X))

-- and flipped
keptF : ∀ {Θ Θ′} {ρ : Θ ↪ᵗ Θ′} {νE : Env∼ Θ} (k : EnvAt ρ νE νE) X
  → flipᵐ (evC k) ‼ toRenameᵗ ρ X ≡ flipᵐ (evE k) ‼ toRenameᵗ ρ X
keptF k X =
  trans (flipᵐ-‼ (evC k) _)
    (trans (cong flipVar∼ (keptM k X)) (sym (flipᵐ-‼ (evE k) _)))

module _ (d : Dir) {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {w : World} {ηL ηR} {ls}
    (f : FundI Φ w ηL ηR (storeI w ηL ηR ls)) where

  private
    δ⁰ = storeI w ηL ηR ls

  hypF : ∀ {ν ν′} → CastHyp Φ Φ d w δ⁰ ν ν′
  hypF {ν} {ν′} = record
    { sL = renAfter {ν′ = renameEnv∼ ηL ν} (toRenameᵗ ηL)
        (renameEnv∼-preserves ηL ν) idE
    ; eL = noneˢ
    ; σR = λ Y → ＇ toRenameᵗ ηR Y
    ; sR = renAfter {ν′ = renameEnv∼ ηR ν′} (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) idE
    ; eR = noneˢ
    ; ls = ls
    ; starFree = λ Z ne ()
    ; starFreeR = λ Y ne ()
    ; okR = sealok-none
    ; igR = ig-ren (toRenameᵗ ηR)
        (renameEnv∼-preserves ηR ν′) ig-idE
    ; rvN = λ { (inj₁ y) → ⊥-elim (rv-noRv y)
              ; (inj₂ y) → ⊥-elim (rv-noRv y) }
    ; var = λ e″ kL kR →
        varFund d _ (VarFacts-↑ (factsF f) e″)
          (shapeRen {ν₀ = renameEnv∼ ηL ν} {ν = evE kL} (toRenameᵗ ηL)
            (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) (keepE kL))
          (shapeRen {ν₀ = renameEnv∼ ηR ν′} {ν = evE kR} (toRenameᵗ ηR)
            (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) (keepE kR))
          (sealE kL) (sealE kR)
          (λ Z → keptM kL (toRenameᵗ ηL Z))
          (λ Y → keptM kR (toRenameᵗ ηR Y))
    ; varF = λ e″ kL kR →
        varFund d _ (VarFacts-↑ (factsF f) e″)
          (shapeFlip {ν₀ = renameEnv∼ ηL ν} {ν = evE kL} (toRenameᵗ ηL)
            (renameEnv∼-preserves ηL ν) (toRenameᵗ (ρL e″)) (keepE kL))
          (shapeFlip {ν₀ = renameEnv∼ ηR ν′} {ν = evE kR} (toRenameᵗ ηR)
            (renameEnv∼-preserves ηR ν′) (toRenameᵗ (ρS e″)) (keepE kR))
          (flipˢ (sealE kL)) (flipˢ (sealE kR))
          (λ Z → keptF kL (toRenameᵗ ηL Z))
          (λ Y → keptF kR (toRenameᵗ ηR Y))
    }

  -- every right type's preimage in the store
  preF : ∀ B → PreB w (δr δ⁰) (λ Y → ＇ toRenameᵗ ηR Y) B
  preF B = preB (sym (renameᵗ-subst (toRenameᵗ (ιʷ w))
    (λ Y → ＇ toRenameᵗ ηR Y) B))

------------------------------------------------------------------------
-- The cast lemma at the fundamental lemma's interpretations
------------------------------------------------------------------------

-- the embedding commutes with renaming
⌈⌉-renameᵐ : ∀ {Θ₁ Θ₂} {μ : Env∼ Θ₁} {A B} (η : Θ₁ ↪ᵗ Θ₂)
    (c : μ ⊢ A ∼ B)
  → renameᵐ⇝ η ⌈ c ⌉ ≡ ⌈ renameᵐᶜ η c ⌉
⌈⌉-renameᵐ {μ = μ} η c =
  ⌈⌉ˢ-ren (toRenameᵗ η) (renameEnv∼-preserves η μ)
    (renameEnv∼-preserves η μ) c noneˢ noneˢ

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

module _ (castLemma : CastLemma) where

  castAt : ∀ d n {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {w : World} {ηL ηR}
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
        (≅ᶜ-⟨⟩ Vr
          (subst-ren (toRenameᵗ ηR) (renameEnv∼-preserves ηR ν′) c′))
        (castLemma c c′ ec ec′ d n p r w (hypF d f⁰)
          (preF d f⁰ C′) (preF d f⁰ A′) vl vr
          (Typedᴿ-resp C′ (storeI≈ f) t , 𝒱-resp d n p w (storeI≈ f) a)))
    where
    f⁰ = storeF f

  ----------------------------------------------------------------------
  -- ⟨⟩ ⊑ ⟨⟩
  ----------------------------------------------------------------------

  compat-⟨⟩ : ∀ {Φ : Corr Δ Δ′} ⦃ _ : NoRv Φ ⦄ {γ : PrecCtx Φ}
      {M M′ C C′ A A′ p}
      {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    → Φ ∣ γ ⊨ M ⊑ M′ ⦂ C ⊑ C′ ∶ p
    → (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′) → Eager c → Eager c′
    → (r : Φ ⊢ A ⊑ A′)
    → Φ ∣ γ ⊨ M ⟨ ⌈ c ⌉ ⟩ ⊑ M′ ⟨ ⌈ c′ ⌉ ⟩ ⦂ A ⊑ A′ ∶ r
  typedR (compat-⟨⟩ h c c′ ec ec′ r) =
    ⊢⟨⟩ (typedR h) ⌈ c′ ⌉ (⌈⌉-valid c′ ec′)
  run (compat-⟨⟩ {C′ = C′} {p = p} h c c′ ec ec′ r) d n w ηL ηR δ f σL σR
      G =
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
  ⊢⟨⟩ (typedR h) ⌈ dynamic-function-cast ⌉
    (⌈⌉-valid dynamic-function-cast dynamic-function-cast-eager)
run (compat-⊑⟨⟩ {p = p} h r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n p r w nothing
    (just (cast (renameᵐ⇝ ηR ⌈ dynamic-function-cast ⌉)))
    (run h d n w ηL ηR δ f σL σR G)
    (λ {w′} e {n′} le vl vr a → castLemmaR d n′ p r w′ vl vr a)
