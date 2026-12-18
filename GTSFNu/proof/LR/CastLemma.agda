module proof.LR.CastLemma where

-- File Charter:
--   * The cast lemma (notes/logrel-dgg.md, Section 6.9, item 7): casts
--     at related types, in eager normal form, take related values to
--     related expressions.
--   * Casts are evidence over the type context Δ
--     (`proof.LR.CastPrecision`), read at the world through the
--     interpretation (`CastHyp`) and then embedded:
--       - left: `subst∼` with a `SubstEnv∼` for the cast's modes at δl;
--       - right: `subst∼` with a `SubstEnv∼` at a store substitution σR,
--         since right terms live in the store; σR is tied to δr by
--         `PreB` equations, for the cast's two types only;
--       - each side embeds by `⌈_⌉ˢ` at a `SealEnv` (`eL`, `eR`): a store
--         name allocated by the run of a `ν̅` cast is sealed, so a tag
--         (projection) at it embeds as an unseal (seal) at `★`
--         (notes/step2-design.md, "Coercion typing and modes").  At the
--         top the environment is `none`; a `ν̅` body extends it by
--         `sealed⁺`.  `castˢ` is the cast term so read.
--   * The hypothesis is `𝒱ᵀ` (the right value typed); the conclusion is
--     `ℰ` at the target precision.
--   * `CastHyp` carries what the cases need of δ: the source's entries
--     (`ls`, the cast lemma over two correspondences), the cast lemma at
--     the variables (`VarI`, the base cases, which the caller
--     discharges) in every future of w, the casts renamed into it and
--     read in any environment that keeps the modes of the store's
--     variables (`EnvAt`; a body's casts give its new variable its own
--     mode), and the same at the flipped environments (`varF`), which a
--     function's domain cast reads.  A variable at which `Z!` or `？Z`
--     can occur (mode not `X∼X`) is not read as `★` (`starFree`,
--     `starFreeR`; `proof.LR.CastCases3`, `collapse!ι`).
--   * Leaves are entries (notes/step2-design.md, "The relation's `∀`
--     clauses"), read on demand: there are no leaf bounds and no
--     closure of leaves under later conversions.
--   * `flipHyp`: the hypotheses at the flipped environments (a
--     function's domain); `CastHyp-↑`: the hypotheses in a future, the
--     casts renamed into it.  Both move `VarI` by `VarI-≅` (equivalent
--     interpretations, environments that agree).  `VarI-ext`: `VarI`
--     under one more left-only variable, from `VarI` before it.  `varW`:
--     `VarI` at w itself.
--   * Seal environments: `⌈_⌉ˢ` reads only the modes, so it does not
--     depend on the `SealEnv` (`⌈⌉ˢ-irr`); `≅ᶜ-⟨⟩ˢ` turns equal evidence
--     into equal cast terms; `renameˢ` renames a `SealEnv`.
--   * Right validity: `CastHyp` carries that the right `SealEnv` seals
--     only names of the right store (`okR`, `SealOK`) and that the right
--     substitution creates no `id ★` against a ground (`igR`,
--     `NoIGEnv`); so every eager right cast embeds to a valid coercion
--     in the right store (`validAt`, by `⌈⌉ˢ-valid`).  `rvN`: an `rvar`
--     (option Q, notes/step2-q-check.md) is read, by σR and by δr, as a
--     right store name at which the right's casts seal (`RvAt`; moved
--     by `rvN-at`, `rvN-↑`, `rvN-pair`, `rvN-only`).  `sealok-ren`,
--     `sealok-bind`, `sealok-none` move `SealOK` to a future, under a
--     new store name, and give it at `none`.
--   * The statement is `CastLemma`; `CastCase c c′` is its instance at
--     two given casts, the shape of an induction hypothesis.
--     `CastCaseL c`: the left cast alone, the right value unmoved
--     (`proof.LR.CastInductionL`); `dropIdR` gives from it the row of c
--     against a right `id ★`.
--   * Cases proved here: `id` against `id` at `★` and at base types, and
--     at variables (from `VarI` at w, `varW`).
--   * Runs on the right (`ℰ-runR`) and the replay of the right's run
--     after a left step (`ℰ-stepReplay`, for case 6: left `∀ᶜ`, right
--     `ν̅`; the right's
--     allocation `antiR₁⁺`, the stages `RStage`, `AllocB`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Vec using ([]) renaming (_∷_ to _∷ᵛ_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _≤?_; s≤s;
  _<_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans;
  <⇒≤; ≤′⇒≤; ≰⇒>; n≤1+n; +-monoʳ-≤; ≤⇒≤′; m+[n∸m]≡n; ∸-monoˡ-≤;
  m+n∸m≡n; m∸n≤m)
open import Data.Product using (_×_; _,_; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂) renaming (swap to swap⊎)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no; ¬_)

open import Types
open import Consistency
open import Coercion using (_⊢_⇝_; ⌈_⌉ˢ; tagVar; projVar; Sealed; kept;
  sealed⁺; sealed⁻; SealEnv; _‼ˢ_; flipˢ; keepˢ; _⊢♯_)
  renaming (none to noneˢ; _∷_ to _∷ˢ_)
import Coercion as C
open import TyStore using (TyStore; store-bind; S-bind∋)
open import proof.Coercion using (SealOK; IsSealed; sealok-flip;
  ⌈⌉ˢ-valid)
open import CastTerms using (Term; Value; _⟨_⟩; renameᵗᵐ)
open import Reduction using (StoreChanges; []; _∷_; applyStores; _—→_;
  _—→[_]_; β-id; ↠-refl; ↠-step; StoreChange)
open import proof.LR.Precision
open import proof.LR.EagerCast using (Eager)
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_; Runs; none; more; steps→↠;
  embedᶜˢ)
open import proof.LR.Relation
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.WorldProps using (⊒-refl; ⊒-trans; stepExt; steps;
  pairW⊒)
open import proof.LR.InterpProps using (ℰᵍ-≡; ℰᵍ-map; _≈ᴵ_; ≈ᴵ-sym;
  ≈ᴵ-refl; ↑ᴵ-refl; ↑ᴵ-trans; 𝒱-resp; ℰ-resp; entry-≡)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; _≅ᶜ_; hrefl; ≅-sym; _⟫_; flip-flip; agree-FLg; agree-FFg;
  agree-ren; agree-flip; irr; uip; ren-ext; subst-ren; subst-id; IdS;
  iself; ito; ifrom; icto; icfrom; idE; !-≅; ？-≅; NoIGEnv; ig-flip; ig-ren;
  subst-eager)
open import proof.LR.Monotone using (𝒱≤-cast; 𝒱-down)
open import proof.LR.Expression using (runs-prefix; ℰ-value;
  ℰ-anti-≺; ℰ-anti-≻; ℰ-stepL; ℰ-stepR; ℰ-down)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.ConvLemma using (PreB)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.Replay using (replayW; replayPre; release-coh;
  ℰ-replay≻ᵛ; ℰ-replay≺ᵛ)

------------------------------------------------------------------------
-- Seal environments
------------------------------------------------------------------------

-- the cast term: the evidence c embedded at the seal environment e
castˢ : ∀ {Θ} {μ ν : Env∼ Θ} {A B} → SealEnv μ ν → μ ⊢ A ∼ B → Term Θ
  → Term Θ
castˢ e c V = V ⟨ ⌈ c ⌉ˢ e ⟩

-- a variable's two modes determine how it is sealed
Sealed-irr : ∀ {u v} (x y : Sealed u v) → x ≡ y
Sealed-irr kept kept = refl
Sealed-irr sealed⁺ sealed⁺ = refl
Sealed-irr sealed⁻ sealed⁻ = refl

-- so the embedding does not depend on the seal environment
mutual
  ⌈⌉ˢ-irr : ∀ {Θ} {μ ν : Env∼ Θ} {A B} (c : μ ⊢ A ∼ B)
      (s s′ : SealEnv μ ν)
    → ⌈ c ⌉ˢ s ≡ ⌈ c ⌉ˢ s′
  ⌈⌉ˢ-irr (id a) s s′ = refl
  ⌈⌉ˢ-irr (c ↦ d) s s′ =
    cong₂ C._↦_ (⌈⌉ˢ-irr c (flipˢ s) (flipˢ s′)) (⌈⌉ˢ-irr d s s′)
  ⌈⌉ˢ-irr (∀ᶜ c) s s′ = cong C.∀ᶜ_ (⌈⌉ˢ-irr c (keepˢ s) (keepˢ s′))
  ⌈⌉ˢ-irr (_! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ Gᵍ ⦄ ⦃ ⇒∼★ ⦄ k ⦃ Ans ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (_! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ Gᵍ ⦄ ⦃ ι∼★ ⦄ k ⦃ Ans ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (_! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ c ⦃ Ans ⦄) s s′ =
    cong (λ k → C._! ⦃ Gᵍ ⦄ ⦃ ∀∼★ ⦄ k ⦃ Ans ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ {X = X} eq ⦄ c ⦃ Ans ⦄) s s′ =
    cong₂ (λ q k → C._! ⦃ Gᵍ ⦄ ⦃ X∼★ᶜ q ⦄ k ⦃ Ans ⦄) (uip _ _)
      (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (_! ⦃ Gᵍ ⦄ ⦃ X∼★ᵍ {X = X} eq ⦄ c ⦃ Ans ⦄) s s′ =
    trans (cong (λ x → tagVar s x eq refl c Ans)
            (Sealed-irr (s ‼ˢ X) (s′ ‼ˢ X)))
      (tagVar-irr s s′ (s′ ‼ˢ X) eq refl c Ans)
  ⌈⌉ˢ-irr (？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ Gᵍ ⦄ ⦃ ★∼⇒ ⦄ k ⦃ Bns ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ Gᵍ ⦄ ⦃ ★∼ι ⦄ k ⦃ Bns ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ c ⦃ Bns ⦄) s s′ =
    cong (λ k → C.？_ ⦃ Gᵍ ⦄ ⦃ ★∼∀ ⦄ k ⦃ Bns ⦄) (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ {X = X} eq ⦄ c ⦃ Bns ⦄) s s′ =
    cong₂ (λ q k → C.？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᶜ q ⦄ k ⦃ Bns ⦄) (uip _ _)
      (⌈⌉ˢ-irr c s s′)
  ⌈⌉ˢ-irr (？_ ⦃ Gᵍ ⦄ ⦃ ★∼Xᵍ {X = X} eq ⦄ c ⦃ Bns ⦄) s s′ =
    trans (cong (λ x → projVar s x eq refl c Bns)
            (Sealed-irr (s ‼ˢ X) (s′ ‼ˢ X)))
      (projVar-irr s s′ (s′ ‼ˢ X) eq refl c Bns)
  ⌈⌉ˢ-irr (inst_ ⦃ Anv ⦄ ⦃ z∈A ⦄ c B≢★) s s′ =
    cong (λ k → (C.ν̅ᶜ_ ⦃ Anv ⦄ ⦃ z∈A ⦄ k) B≢★)
      (⌈⌉ˢ-irr c (sealed⁺ ∷ˢ s) (sealed⁺ ∷ˢ s′))
  ⌈⌉ˢ-irr (gen_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ c A≢★) s s′ =
    cong (λ k → (C.νᶜ_ ⦃ Bnv ⦄ ⦃ z∈B ⦄ k) A≢★)
      (⌈⌉ˢ-irr c (keepˢ s) (keepˢ s′))
  ⌈⌉ˢ-irr bot-elim s s′ = refl
  ⌈⌉ˢ-irr bot-intro s s′ = refl

  tagVar-irr : ∀ {Θ} {μ ν : Env∼ Θ} {A X u v} (s s′ : SealEnv μ ν)
      (x : Sealed u v) (eq : u ≡ X∼★) (νX : ν ‼ X ≡ v)
      (c : μ ⊢ A ∼ ＇ X) (Ans : NonStar A)
    → tagVar s x eq νX c Ans ≡ tagVar s′ x eq νX c Ans
  tagVar-irr {X = X} s s′ kept eq νX c Ans =
    cong (λ k → C._! ⦃ ＇ X ⦄ ⦃ X∼★ᵍ (trans νX eq) ⦄ k ⦃ Ans ⦄)
      (⌈⌉ˢ-irr c s s′)
  tagVar-irr s s′ sealed⁺ eq νX (id (＇ X)) Ans = refl
  tagVar-irr s s′ sealed⁺ eq νX (？ c) ()
  tagVar-irr s s′ sealed⁺ eq νX (inst_ d B≢★) Ans = refl
  tagVar-irr s s′ sealed⁻ () νX c Ans

  projVar-irr : ∀ {Θ} {μ ν : Env∼ Θ} {B X u v} (s s′ : SealEnv μ ν)
      (x : Sealed u v) (eq : u ≡ ★∼X) (νX : ν ‼ X ≡ v)
      (c : μ ⊢ ＇ X ∼ B) (Bns : NonStar B)
    → projVar s x eq νX c Bns ≡ projVar s′ x eq νX c Bns
  projVar-irr {X = X} s s′ kept eq νX c Bns =
    cong (λ k → C.？_ ⦃ ＇ X ⦄ ⦃ ★∼Xᵍ (trans νX eq) ⦄ k ⦃ Bns ⦄)
      (⌈⌉ˢ-irr c s s′)
  projVar-irr s s′ sealed⁻ eq νX (id (＇ X)) Bns = refl
  projVar-irr s s′ sealed⁻ eq νX (c !) ()
  projVar-irr s s′ sealed⁻ eq νX (gen_ d A≢★) Bns = refl
  projVar-irr s s′ sealed⁺ () νX c Bns

-- equal evidence, embedded in equal coercion environments, gives equal
-- cast terms
≅ᶜ-⟨⟩ˢ : ∀ {Θ} {μ μ′ ν ν′ : Env∼ Θ} {A B A′ B′} {c : μ ⊢ A ∼ B}
    {c′ : μ′ ⊢ A′ ∼ B′} (Q : Term Θ) (s : SealEnv μ ν)
    (s′ : SealEnv μ′ ν′)
  → ν ≡ ν′ → c ≅ᶜ c′ → castˢ s c Q ≡ castˢ s′ c′ Q
≅ᶜ-⟨⟩ˢ {c = c} Q s s′ refl hrefl = cong (λ k → Q ⟨ k ⟩) (⌈⌉ˢ-irr c s s′)

-- a seal environment along an embedding: skipped variables are kept
renameˢ : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {μ ν : Env∼ Θ}
  → SealEnv μ ν → SealEnv (renameEnv∼ ρ μ) (renameEnv∼ ρ ν)
renameˢ ρ noneˢ = noneˢ
renameˢ (keep ρ) (x ∷ˢ s) = x ∷ˢ renameˢ ρ s
renameˢ (skip ρ) (x ∷ˢ s) = kept ∷ˢ renameˢ ρ (x ∷ˢ s)

-- a renamed seal environment seals only the images of sealed variables
renˢ-sealed : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {μ ν : Env∼ Θ} (s : SealEnv μ ν) Y
  → IsSealed (renameˢ ρ s ‼ˢ Y)
  → Σ[ X ∈ TyVar Θ ] (toRenameᵗ ρ X ≡ Y × IsSealed (s ‼ˢ X))
renˢ-sealed ρ noneˢ Y ()
renˢ-sealed (keep ρ) (x ∷ˢ s) zero p = zero , refl , p
renˢ-sealed (keep ρ) (x ∷ˢ s) (suc Y) p with renˢ-sealed ρ s Y p
renˢ-sealed (keep ρ) (x ∷ˢ s) (suc Y) p | X , refl , q = suc X , refl , q
renˢ-sealed (skip ρ) (x ∷ˢ s) zero ()
renˢ-sealed (skip ρ) (x ∷ˢ s) (suc Y) p with renˢ-sealed ρ (x ∷ˢ s) Y p
renˢ-sealed (skip ρ) (x ∷ˢ s) (suc Y) p | X , refl , q = X , refl , q

-- so a renaming into a future store keeps the sealed names at `★`
sealok-ren : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {S : TyStore Θ} {S′ : TyStore Θ′}
    {μ ν : Env∼ Θ} {s : SealEnv μ ν}
  → StoreRen ρ S S′ → SealOK S s → SealOK S′ (renameˢ ρ s)
SealOK.okAt (sealok-ren ρ {s = s} hR ok) Y p with renˢ-sealed ρ s Y p
SealOK.okAt (sealok-ren ρ {s = s} hR ok) Y p | X , refl , q =
  hR (SealOK.okAt ok X q)

-- under a new right name that is kept (a `∀` or `ν` body read at a
-- pair), the sealed names stay at `★`
sealok-bind : ∀ {Θ} {S : TyStore Θ} {A : Ty Θ} {μ ν : Env∼ Θ} {v}
    {s : SealEnv μ ν}
  → SealOK S s → SealOK (store-bind S A) (keepˢ {v = v} s)
SealOK.okAt (sealok-bind {s = noneˢ} ok) X ()
SealOK.okAt (sealok-bind {s = x ∷ˢ s} ok) zero ()
SealOK.okAt (sealok-bind {s = x ∷ˢ s} ok) (suc X) p =
  S-bind∋ (SealOK.okAt ok X p) refl

-- `none` seals nothing
sealok-none : ∀ {Θ} {S : TyStore Θ} {μ : Env∼ Θ}
  → SealOK S (noneˢ {μ = μ})
SealOK.okAt sealok-none X ()

-- environments in a future that keep the modes of the old variables:
-- the evidence's (`evE`) and the coercion's (`evC`), and how the
-- former embeds into the latter
record EnvAt {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) (νE νC : Env∼ Θ) : Set where
  constructor envAt
  field
    {evE evC} : Env∼ Θ′
    keepE : ∀ X → evE ‼ toRenameᵗ ρ X ≡ νE ‼ X
    keepC : ∀ X → evC ‼ toRenameᵗ ρ X ≡ νC ‼ X
    sealE : SealEnv evE evC

open EnvAt public

-- the renamed environments
ren-envAt : ∀ {Θ Θ′} (ρ : Θ ↪ᵗ Θ′) {νE νC : Env∼ Θ}
  → SealEnv νE νC → EnvAt ρ νE νC
ren-envAt ρ {νE} {νC} e = envAt (renameEnv∼-preserves ρ νE)
  (renameEnv∼-preserves ρ νC) (renameˢ ρ e)

------------------------------------------------------------------------
-- Casts at variables
------------------------------------------------------------------------

-- the cast into `★` that a substitution gives a variable of mode v
toW : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ μ ν σ → ∀ X {v} → μ ‼ X ≡ v → VarTo★ v → ν ⊢ σ X ∼ ★
toW s X eq to★-dynamic = SubstEnv∼.to-★ s X eq
toW s X eq to★-cross = SubstEnv∼.cross-to-★ s X eq

-- the cast out of `★`
fromW : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ μ ν σ → ∀ X {v} → μ ‼ X ≡ v → ★ToVar v → ν ⊢ ★ ∼ σ X
fromW s X eq from★-dynamic = SubstEnv∼.from-★ s X eq
fromW s X eq from★-cross = SubstEnv∼.cross-from-★ s X eq

-- the casts at hand take values related at p (source: Φs, δs) to
-- expressions related at r (target: Φt, δt), at every stage
CastRel : Dir → ℕ → ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
  → Φs ⊢ A ⊑ A′ → Φt ⊢ B ⊑ B′ → (w : World)
  → (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w))
  → (Term (ΔL w) → Term (ΔL w)) → (Term (storeR w) → Term (storeR w))
  → Set
CastRel d k p r w δs δt fl fr = ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱 d k p w δs Vl Vr → ℰ d k r w δt (fl Vl) (fr Vr)

-- the source interpretation: the target's types, with other entries
-- (notes/logrel-dgg.md, "The cast lemma over two correspondences")
_⟪_⟫ : ∀ {Δ Δ′ ΘL ΘR} → Interp Δ Δ′ ΘL ΘR → (TyVar Δ → Entry ΘL ΘR)
  → Interp Δ Δ′ ΘL ΘR
δ ⟪ ls ⟫ = interp (δl δ) (δr δ) ls

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

module _ {Δ Δ′} (Φs Φt : Corr Δ Δ′) (d : Dir) (w : World)
    (δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)) where

  -- The cast lemma at the variables, at every stage: the casts that
  -- `subst∼` puts at a variable's positions, embedded at the seal
  -- environments, against the right's cast there, from the source's
  -- reading of the variable to the target's.
  record VarI {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {νL νCL : Env∼ (ΔL w)}
      {νR νCR : Env∼ (storeR w)} {σL : Δ ⇒ˢ ΔL w} {σR : Δ′ ⇒ˢ storeR w}
      (sL : SubstEnv∼ ν νL σL) (eL : SealEnv νL νCL)
      (sR : SubstEnv∼ ν′ νR σR) (eR : SealEnv νR νCR) : Set where
    field
      -- `id` at X ⊑ Y against `id Y′`; and the left alone (the right
      -- value does not move, notes/logrel-dgg.md, "The left cast
      -- alone") at X ⊑ Y and at X ⊑ ★
      selfP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) (x′ : Φt ∋ Z ↔ Y′) k
        → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
            (castˢ eL (SubstEnv∼.self sL Z))
            (castˢ eR (SubstEnv∼.self sR Y′))
      selfPL : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) (x′ : Φt ∋ Z ↔ Y′) k
        → CastRel d k (X⊑Y x) (X⊑Y x′) w δs δt
            (castˢ eL (SubstEnv∼.self sL Z)) (λ V → V)
      selfO : ∀ {Z} (o : Φs ∋ Z only) (o′ : Φt ∋ Z only) k
        → CastRel d k (X⊑★ o) (X⊑★ o′) w δs δt
            (castˢ eL (SubstEnv∼.self sL Z)) (λ V → V)
      -- `Z!` against `Y′!`, and alone
      toP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {v v′}
        (eq : ν ‼ Z ≡ v) (t : VarTo★ v) (eq′ : ν′ ‼ Y′ ≡ v′)
        (t′ : VarTo★ v′) k
        → CastRel d k (X⊑Y x) (★⊑★ {Φ = Φt}) w δs δt
            (castˢ eL (toW sL Z eq t)) (castˢ eR (toW sR Y′ eq′ t′))
      toO : ∀ {Z} (o : Φs ∋ Z only) {v} (eq : ν ‼ Z ≡ v) (t : VarTo★ v) k
        → CastRel d k (X⊑★ o) (★⊑★ {Φ = Φt}) w δs δt
            (castˢ eL (toW sL Z eq t)) (λ V → V)
      -- `？Z` against `？Y′`, and alone
      fromP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {v v′}
        (eq : ν ‼ Z ≡ v) (t : ★ToVar v) (eq′ : ν′ ‼ Y′ ≡ v′)
        (t′ : ★ToVar v′) k
        → CastRel d k (★⊑★ {Φ = Φs}) (X⊑Y x) w δs δt
            (castˢ eL (fromW sL Z eq t)) (castˢ eR (fromW sR Y′ eq′ t′))
      fromO : ∀ {Z} (o : Φt ∋ Z only) {v} (eq : ν ‼ Z ≡ v) (t : ★ToVar v) k
        → CastRel d k (★⊑★ {Φ = Φs}) (X⊑★ o) w δs δt
            (castˢ eL (fromW sL Z eq t)) (λ V → V)
      -- `id Z` against `Y′!`, Z paired in the source and left-only in
      -- the target, and against `？Y′`, the other way (Y′ is bound by
      -- the right's `ν`)
      genTo : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) (o : Φt ∋ Z only) {v′}
        (eq′ : ν′ ‼ Y′ ≡ v′) (t′ : VarTo★ v′) k
        → CastRel d k (X⊑Y x) (X⊑★ o) w δs δt
            (castˢ eL (SubstEnv∼.self sL Z))
            (castˢ eR (toW sR Y′ eq′ t′))
      genFrom : ∀ {Z Y′} (o : Φs ∋ Z only) (x : Φt ∋ Z ↔ Y′) {v′}
        (eq′ : ν′ ‼ Y′ ≡ v′) (t′ : ★ToVar v′) k
        → CastRel d k (X⊑★ o) (X⊑Y x) w δs δt
            (castˢ eL (SubstEnv∼.self sL Z))
            (castˢ eR (fromW sR Y′ eq′ t′))

-- an environment renamed along an embedding (into a future world)
renSE : ∀ {Δ Θ Θ′} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ} (ρ : Θ ↪ᵗ Θ′)
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ μ (renameEnv∼ ρ ν) (λ X → renameᵗ (toRenameᵗ ρ) (σ X))
renSE {ν = ν} ρ s =
  renAfter {ν′ = renameEnv∼ ρ ν} (toRenameᵗ ρ) (renameEnv∼-preserves ρ ν) s

-- an environment read in a future, at environments that keep the modes
atE : ∀ {Δ Θ Θ′} {μ : Env∼ Δ} {ν νC : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    {ρ : Θ ↪ᵗ Θ′} (k : EnvAt ρ ν νC)
  → SubstEnv∼ μ ν σ
  → SubstEnv∼ μ (evE k) (λ X → renameᵗ (toRenameᵗ ρ) (σ X))
atE {ρ = ρ} k s = renAfter {ν′ = evE k} (toRenameᵗ ρ) (keepE k) s

module _ {Δ Δ′} (Φs Φt : Corr Δ Δ′) (d : Dir) (w : World)
    (δ : Interp Δ Δ′ (ΔL w) (ΔR w)) where

  -- how the casts are read at w, and what the cases need of the two
  -- interpretations: the target δ, and the source `δ ⟪ ls ⟫`, which
  -- reads the same types with other entries
  record CastHyp (ν : Env∼ Δ) (ν′ : Env∼ Δ′) : Set₁ where
    field
      {νL νCL} : Env∼ (ΔL w)
      sL : SubstEnv∼ ν νL (δl δ)
      eL : SealEnv νL νCL
      {νR νCR} : Env∼ (storeR w)
      σR : Δ′ ⇒ˢ storeR w
      sR : SubstEnv∼ ν′ νR σR
      eR : SealEnv νR νCR
      -- the source's entries
      ls : TyVar Δ → Entry (ΔL w) (ΔR w)
      -- a variable at which `Z!` or `？Z` can occur is not read as `★`
      -- (notes/logrel-dgg.md, "The ★ field of VarI")
      starFree : ∀ Z → ν ‼ Z ≢ X∼X → δl δ Z ≢ ★
      -- the same on the right (notes/logrel-dgg.md, "Right starFree")
      starFreeR : ∀ Y → ν′ ‼ Y ≢ X∼X → σR Y ≢ ★
      -- the right seal environment seals only store names bound to `★`,
      -- and the right environment's casts hold no `inst` or `gen`: so
      -- every eager right cast, read here, is valid in the right store
      -- (`validAt`)
      okR : SealOK (ΣR w) eR
      igR : NoIGEnv sR
      -- an `rvar` Y stands for a right store name β₀ that the right's
      -- casts seal (notes/step2-q-check.md, option Q): the link clause
      -- reads Y as that name
      rvN : ∀ {Y} → Φs ∋ Y rv ⊎ Φt ∋ Y rv
        → Σ[ β₀ ∈ TyVar (storeR w) ]
            (σR Y ≡ ＇ β₀ × δr δ Y ≡ ＇ toRenameᵗ (ιʷ w) β₀
             × νCR ‼ β₀ ≡ X♯)
      -- the lemma at the variables, in every future (the casts renamed
      -- into it, read at environments that keep the store's modes): an
      -- entry may relate values that exist only there
      var : ∀ {w″} (e″ : w″ ⊒ w) (kL : EnvAt (ρL e″) νL νCL)
          (kR : EnvAt (ρS e″) νR νCR)
        → VarI Φs Φt d w″ ((δ ⟪ ls ⟫) ↑ᴵ e″) (δ ↑ᴵ e″)
            (atE kL sL) (sealE kL) (atE kR sR) (sealE kR)
      -- the same at the flipped environments, from the target to the
      -- source, for a function's domain (notes/logrel-dgg.md, "The cast
      -- lemma: the case table")
      varF : ∀ {w″} (e″ : w″ ⊒ w) (kL : EnvAt (ρL e″) νL νCL)
          (kR : EnvAt (ρS e″) νR νCR)
        → VarI Φt Φs d w″ (δ ↑ᴵ e″) ((δ ⟪ ls ⟫) ↑ᴵ e″)
            (flip-SubstEnv∼ (atE kL sL)) (flipˢ (sealE kL))
            (flip-SubstEnv∼ (atE kR sR)) (flipˢ (sealE kR))

  open CastHyp public

-- one `rvN` witness: T (σR's reading) and U (δr's) are the right store
-- name β₀, at which the coercion environment νC seals
RvAt : (w : World) → Ty (storeR w) → Ty (ΔR w) → Env∼ (storeR w) → Set
RvAt w T U νC = Σ[ β₀ ∈ TyVar (storeR w) ]
  (T ≡ ＇ β₀ × U ≡ ＇ toRenameᵗ (ιʷ w) β₀ × νC ‼ β₀ ≡ X♯)

-- an `rvN` witness along an extension e, the store name β₀ read in the
-- future as f β₀ (for `ρS e` up to equality)
rvN-at : ∀ {w w′} (e : w′ ⊒ w) {T U νC T′ U′ νC′}
    (f : TyVar (storeR w) → TyVar (storeR w′))
  → (∀ β → toRenameᵗ (ρS e) β ≡ f β)
  → (∀ β → T ≡ ＇ β → T′ ≡ ＇ f β)
  → (∀ X → U ≡ ＇ X → U′ ≡ ＇ toRenameᵗ (ρR e) X)
  → (∀ β → νC′ ‼ f β ≡ νC ‼ β)
  → RvAt w T U νC → RvAt w′ T′ U′ νC′
rvN-at {w′ = w′} e f hf hT hU hm (β₀ , eσ , eδ , m) =
  f β₀ , hT β₀ eσ
  , trans (hU _ eδ)
      (cong ＇_ (trans (coh e β₀) (cong (toRenameᵗ (ιʷ w′)) (hf β₀))))
  , trans (hm β₀) m

-- an `rvN` witness in a future
rvN-↑ : ∀ {w w′} (e : w′ ⊒ w) {T U} (νC : Env∼ (storeR w))
  → RvAt w T U νC
  → RvAt w′ (renameᵗ (toRenameᵗ (ρS e)) T) (renameᵗ (toRenameᵗ (ρR e)) U)
      (renameEnv∼ (ρS e) νC)
rvN-↑ e νC = rvN-at e {νC = νC} {νC′ = renameEnv∼ (ρS e) νC}
  (toRenameᵗ (ρS e)) (λ β → refl)
  (λ β eq → cong (renameᵗ _) eq) (λ X eq → cong (renameᵗ _) eq)
  (renameEnv∼-preserves (ρS e) νC)

-- an `rvN` witness with the right's reading renamed along the identity
rvN-id : ∀ {w T U νC} → RvAt w T U νC
  → RvAt w T (renameᵗ (toRenameᵗ id↪ᵗ) U) νC
rvN-id (β₀ , eσ , refl , m) = β₀ , eσ , cong ＇_ (toRename-id-eq _) , m

-- `rvN` under a new pair, v the new store name's mode: the old store
-- name β₀ is `suc β₀`
rvN-pair : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν ν′}
    (h : CastHyp Φs Φt d w δ ν ν′) (np : NewPair w) t v {Y}
  → Φs ∋ Y rv ⊎ Φt ∋ Y rv
  → RvAt (pairW w np t) (renameᵗ suc (σR h Y))
      (renameᵗ (toRenameᵗ (ρᴺ np)) (δr δ Y)) (v ∷ᵛ νCR h)
rvN-pair {w = w} h np t v y =
  rvN-at (pairW⊒ w np t) {νC = νCR h} {νC′ = v ∷ᵛ νCR h} suc
    toRename-wk-eq (λ β eq → cong (renameᵗ suc) eq)
    (λ X eq → cong (renameᵗ _) eq) (λ β → refl) (rvN h y)

-- `rvN` under a new left name only: the right unchanged, its reading
-- renamed along the identity (`↑ᴼ`)
rvN-only : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν ν′}
    (h : CastHyp Φs Φt d w δ ν ν′) {Y}
  → only Φs ∋ Y rv ⊎ only Φt ∋ Y rv
  → RvAt w (σR h Y) (renameᵗ (toRenameᵗ id↪ᵗ) (δr δ Y)) (νCR h)
rvN-only {w = w} h (inj₁ (rv-only y)) =
  rvN-id {w = w} {νC = νCR h} (rvN h (inj₁ y))
rvN-only {w = w} h (inj₂ (rv-only y)) =
  rvN-id {w = w} {νC = νCR h} (rvN h (inj₂ y))

-- the source interpretation of the hypotheses
srcI : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {ν ν′} → CastHyp Φs Φt d w δ ν ν′ → Interp Δ Δ′ (ΔL w) (ΔR w)
srcI {δ = δ} h = δ ⟪ ls h ⟫

-- the lemma at the variables, at the store's own environments
varR : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {ν ν′} (h : CastHyp Φs Φt d w δ ν ν′) {w″} (e″ : w″ ⊒ w)
  → VarI Φs Φt d w″ (srcI h ↑ᴵ e″) (δ ↑ᴵ e″)
      (renSE (ρL e″) (sL h)) (renameˢ (ρL e″) (eL h))
      (renSE (ρS e″) (sR h)) (renameˢ (ρS e″) (eR h))
varR h e″ = var h e″ (ren-envAt (ρL e″) (eL h)) (ren-envAt (ρS e″) (eR h))

------------------------------------------------------------------------
-- Moving the casts at the variables between interpretations
------------------------------------------------------------------------

-- `★⊑★` does not read the interpretation
★⊑★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ → 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
★⊑★-at ≺ k w r = r
★⊑★-at ≻ zero w r = r
★⊑★-at ≻ (suc k) w r = r

-- the expression relation along a map of the value relations in the
-- futures
ℰ-conv : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′} {Φ₂ : Corr Δ₂ Δ₂′}
    {A₁ A₁′ A₂ A₂′} (r₁ : Φ₁ ⊢ A₁ ⊑ A₁′) (r₂ : Φ₂ ⊢ A₂ ⊑ A₂′) w
    {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
  → (∀ {m} w′ (e : w′ ⊒ w) {V V′} → 𝒱 d m r₁ w′ (δ₁ ↑ᴵ e) V V′
       → 𝒱 d m r₂ w′ (δ₂ ↑ᴵ e) V V′)
  → ∀ {Ml Mr} → ℰ d k r₁ w δ₁ Ml Mr → ℰ d k r₂ w δ₂ Ml Mr
ℰ-conv d k r₁ r₂ w f =
  ℰᵍ-map d k w (λ le w′ e V V′ a →
    𝒱≤-cast d ≤′-refl le r₂ w′ (f w′ e (𝒱≤-cast d le ≤′-refl r₁ w′ a)))

-- the casts at hand, moved to other derivations, interpretations and
-- equal casts
CastRel-map : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁s Φ₁t : Corr Δ₁ Δ₁′}
    {Φ₂s Φ₂t : Corr Δ₂ Δ₂′} {A₁ A₁′ B₁ B₁′ A₂ A₂′ B₂ B₂′}
    {p₁ : Φ₁s ⊢ A₁ ⊑ A₁′} {r₁ : Φ₁t ⊢ B₁ ⊑ B₁′} {p₂ : Φ₂s ⊢ A₂ ⊑ A₂′}
    {r₂ : Φ₂t ⊢ B₂ ⊑ B₂′} w {δ₁s δ₁t : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
    {fl₁ fl₂ : Term (ΔL w) → Term (ΔL w)}
    {fr₁ fr₂ : Term (storeR w) → Term (storeR w)}
  → (∀ {V V′} → 𝒱 d k p₂ w δ₂s V V′ → 𝒱 d k p₁ w δ₁s V V′)
  → (∀ {m} w′ (e : w′ ⊒ w) {V V′} → 𝒱 d m r₁ w′ (δ₁t ↑ᴵ e) V V′
       → 𝒱 d m r₂ w′ (δ₂t ↑ᴵ e) V V′)
  → (∀ V → fl₁ V ≡ fl₂ V) → (∀ V → fr₁ V ≡ fr₂ V)
  → CastRel d k p₁ r₁ w δ₁s δ₁t fl₁ fr₁ → CastRel d k p₂ r₂ w δ₂s δ₂t fl₂ fr₂
CastRel-map d k {r₁ = r₁} {r₂ = r₂} w fv fe el er c vl vr a =
  ℰᵍ-≡ (el _) (er _) (ℰ-conv d k r₁ r₂ w fe (c vl vr (fv a)))

-- the casts at hand, at equivalent interpretations
CastRel-resp : ∀ d k {Δ Δ′} {Φs Φt : Corr Δ Δ′} {A A′ B B′}
    (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′) w
    {δs δs′ δt δt′ : Interp Δ Δ′ (ΔL w) (ΔR w)} {fl fr}
  → δs ≈ᴵ δs′ → δt ≈ᴵ δt′ → CastRel d k p r w δs δt fl fr
  → CastRel d k p r w δs′ δt′ fl fr
CastRel-resp d k p r w hs ht c vl vr a =
  ℰ-resp d k r w ht (c vl vr (𝒱-resp d k p w (≈ᴵ-sym hs) a))

-- the casts a substitution gives a variable, in agreeing environments
toW-≅ : ∀ {Δ Δ′ Θ} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {ν ν′ : Env∼ Θ}
    {ρ : Δ ⇒ʳ Δ′} {σ : Δ ⇒ˢ Θ} {σ′ : Δ′ ⇒ˢ Θ} {s : SubstEnv∼ μ ν σ}
    {s′ : SubstEnv∼ μ′ ν′ σ′} → Agree ρ s s′
  → ∀ X {v} (eq′ : μ′ ‼ ρ X ≡ v) (eq : μ ‼ X ≡ v) (t : VarTo★ v)
  → toW s′ (ρ X) eq′ t ≅ᶜ toW s X eq t
toW-≅ a X eq′ eq to★-dynamic = ato a X eq′ eq
toW-≅ a X eq′ eq to★-cross = acto a X eq′ eq

fromW-≅ : ∀ {Δ Δ′ Θ} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {ν ν′ : Env∼ Θ}
    {ρ : Δ ⇒ʳ Δ′} {σ : Δ ⇒ˢ Θ} {σ′ : Δ′ ⇒ˢ Θ} {s : SubstEnv∼ μ ν σ}
    {s′ : SubstEnv∼ μ′ ν′ σ′} → Agree ρ s s′
  → ∀ X {v} (eq′ : μ′ ‼ ρ X ≡ v) (eq : μ ‼ X ≡ v) (t : ★ToVar v)
  → fromW s′ (ρ X) eq′ t ≅ᶜ fromW s X eq t
fromW-≅ a X eq′ eq from★-dynamic = afrom a X eq′ eq
fromW-≅ a X eq′ eq from★-cross = acfrom a X eq′ eq

-- VarI under one more left-only variable on both sides, of any mode v:
-- at the old variables it is VarI before the variable, through
-- agreeing environments and equal entries; at the new one it is `new`,
-- `newTo`, `newFrom`
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {v : Var∼}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (v ∷ᵛ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-only x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x a = to (𝒱-XY d _ x w)
      (entry-≡ d _ w (sym (lvs _)) (from (𝒱-XY d _ (↔-only x) w) a))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-only x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e a = to (𝒱-XY d _ (↔-only x) w′)
      (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))
        (from (𝒱-XY d _ x w′) a))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-only o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o a = to (𝒱-X★ d _ o w)
      (entry-≡ d _ w (sym (lvs _)) (from (𝒱-X★ d _ (only-only o) w) a))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-only o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e a = to (𝒱-X★ d _ (only-only o) w′)
      (entry-≡ d _ w′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))
        (from (𝒱-X★ d _ o w′) a))

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ (suc Z)) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y′ V → castˢ eR₁ (SubstEnv∼.self sR₁ Y′) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ Y′) V
    selfR Y′ V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y′))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ (suc Z) eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y eq t) V ≡ castˢ eR₂ (toW sR₂ Y eq t) V
    toR Y eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V
        ≡ castˢ eL₂ (fromW sL₂ (suc Z) eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y eq t) V ≡ castˢ eR₂ (fromW sR₂ Y eq t) V
    fromR Y eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y eq eq t))

  VarI-ext : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k → CastRel d k (X⊑★ (only-here {Φ = Φs}))
         (X⊑★ (only-here {Φ = Φt})) w δ₂s δ₂t
         (castˢ eL₂ (SubstEnv∼.self sL₂ zero)) (λ V → V))
    → (∀ k {u} (eq : v ≡ u) (t : VarTo★ u)
         → CastRel d k (X⊑★ (only-here {Φ = Φs})) (★⊑★ {Φ = only Φt})
             w δ₂s δ₂t (castˢ eL₂ (toW sL₂ zero eq t)) (λ V → V))
    → (∀ k {u} (eq : v ≡ u) (t : ★ToVar u)
         → CastRel d k (★⊑★ {Φ = only Φs}) (X⊑★ (only-here {Φ = Φt}))
             w δ₂s δ₂t (castˢ eL₂ (fromW sL₂ zero eq t)) (λ V → V))
    → VarI (only Φs) (only Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-ext v new nT nF) (↔-only {X = Z} {Y = Y′} x) (↔-only x′)
      k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-ext v new nT nF) (↔-only {X = Z} x) (↔-only x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-ext v new nT nF) only-here only-here k = new k
  VarI.selfO (VarI-ext v new nT nF) (only-only {X = Z} o) (only-only o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-ext v new nT nF) (↔-only {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (vP x) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-ext v new nT nF) only-here eq t k = nT k eq t
  VarI.toO (VarI-ext v new nT nF) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (vO o) (λ w′ e a → ★⊑★-at d _ w′ a)
      (toL Z eq t) (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-ext v new nT nF) (↔-only {X = Z} {Y = Y′} x) eq t eq′ t′
      k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x)
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-ext v new nT nF) only-here eq t k = nF k eq t
  VarI.fromO (VarI-ext v new nT nF) (only-only {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o)
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-ext v new nT nF) (↔-only {X = Z} {Y = Y′} x)
      (only-only o) eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z) (toR Y′ eq′ t′)
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-ext v new nT nF) (only-only {X = Z} o)
      (↔-only {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z) (fromR Y′ eq′ t′)
      (VarI.genFrom v o x eq′ t′ k)

-- VarI at equivalent interpretations, and environments with the same
-- modes, the same casts and equal coercion environments
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t δ₂s δ₂t : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν₁ ν₂ : Env∼ Δ}
    {ν₁′ ν₂′ : Env∼ Δ′} {νL₁ νL₂ νCL₁ νCL₂ : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR₁ νCR₂ : Env∼ (storeR w)} {σL₁ σL₂ : Δ ⇒ˢ ΔL w}
    {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν₁ νL₁ σL₁} {sR₁ : SubstEnv∼ ν₁′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ ν₂ νL₂ σL₂} {sR₂ : SubstEnv∼ ν₂′ νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL₁} {eL₂ : SealEnv νL₂ νCL₂}
    {eR₁ : SealEnv νR₁ νCR₁} {eR₂ : SealEnv νR₂ νCR₂}
    (hs : δ₁s ≈ᴵ δ₂s) (ht : δ₁t ≈ᴵ δ₂t)
    (mL : ∀ Z → ν₂ ‼ Z ≡ ν₁ ‼ Z) (mR : ∀ Y → ν₂′ ‼ Y ≡ ν₁′ ‼ Y)
    (aL : Agree (λ X → X) sL₁ sL₂) (aR : Agree (λ Y → Y) sR₁ sR₂)
    (cL : νCL₁ ≡ νCL₂) (cR : νCR₁ ≡ νCR₂)
  where

  private
    e₁ : ∀ Z {v} → ν₂ ‼ Z ≡ v → ν₁ ‼ Z ≡ v
    e₁ Z eq = trans (sym (mL Z)) eq

    e₁′ : ∀ Y {v} → ν₂′ ‼ Y ≡ v → ν₁′ ‼ Y ≡ v
    e₁′ Y eq = trans (sym (mR Y)) eq

    mv : ∀ {k} {A A′ B B′} (p : Φs ⊢ A ⊑ A′) (r : Φt ⊢ B ⊑ B′)
        {fl₁ fl₂ : Term (ΔL w) → Term (ΔL w)}
        {fr₁ fr₂ : Term (storeR w) → Term (storeR w)}
      → (∀ V → fl₁ V ≡ fl₂ V) → (∀ V → fr₁ V ≡ fr₂ V)
      → CastRel d k p r w δ₁s δ₁t fl₁ fr₁ → CastRel d k p r w δ₂s δ₂t fl₂ fr₂
    mv {k} p r el er c =
      CastRel-resp d k p r w hs ht
        (CastRel-map d k w (λ a → a) (λ w′ e a → a) el er c)

    sl : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ Z) V
    sl Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ cL (≅-sym (aself aL Z))

    sr : ∀ Y V → castˢ eR₁ (SubstEnv∼.self sR₁ Y) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ Y) V
    sr Y V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ cR (≅-sym (aself aR Y))

  VarI-≅ : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → VarI Φs Φt d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-≅ v) {Z} {Y′} x x′ k =
    mv (X⊑Y x) (X⊑Y x′) (sl Z) (sr Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-≅ v) {Z} x x′ k =
    mv (X⊑Y x) (X⊑Y x′) (sl Z) (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-≅ v) {Z} o o′ k =
    mv (X⊑★ o) (X⊑★ o′) (sl Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-≅ v) {Z} {Y′} x eq t eq′ t′ k =
    mv (X⊑Y x) ★⊑★
      (λ V → ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ cL (≅-sym (toW-≅ aL Z eq (e₁ Z eq) t)))
      (λ V → ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ cR
        (≅-sym (toW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarI.toP v x (e₁ Z eq) t (e₁′ Y′ eq′) t′ k)
  VarI.toO (VarI-≅ v) {Z} o eq t k =
    mv (X⊑★ o) ★⊑★
      (λ V → ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ cL (≅-sym (toW-≅ aL Z eq (e₁ Z eq) t)))
      (λ V → refl)
      (VarI.toO v o (e₁ Z eq) t k)
  VarI.fromP (VarI-≅ v) {Z} {Y′} x eq t eq′ t′ k =
    mv ★⊑★ (X⊑Y x)
      (λ V → ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ cL (≅-sym (fromW-≅ aL Z eq (e₁ Z eq) t)))
      (λ V → ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ cR
        (≅-sym (fromW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarI.fromP v x (e₁ Z eq) t (e₁′ Y′ eq′) t′ k)
  VarI.fromO (VarI-≅ v) {Z} o eq t k =
    mv ★⊑★ (X⊑★ o)
      (λ V → ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ cL (≅-sym (fromW-≅ aL Z eq (e₁ Z eq) t)))
      (λ V → refl)
      (VarI.fromO v o (e₁ Z eq) t k)
  VarI.genTo (VarI-≅ v) {Z} {Y′} x o eq′ t′ k =
    mv (X⊑Y x) (X⊑★ o) (sl Z)
      (λ V → ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ cR
        (≅-sym (toW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarI.genTo v x o (e₁′ Y′ eq′) t′ k)
  VarI.genFrom (VarI-≅ v) {Z} {Y′} o x eq′ t′ k =
    mv (X⊑★ o) (X⊑Y x) (sl Z)
      (λ V → ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ cR
        (≅-sym (fromW-≅ aR Y′ eq′ (e₁′ Y′ eq′) t′)))
      (VarI.genFrom v o x (e₁′ Y′ eq′) t′ k)

-- an environment agrees with itself
agree-refl : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ ν σ) → Agree (λ X → X) s s
aself (agree-refl s) X = hrefl
ato (agree-refl s) X e e′ = irr (SubstEnv∼.to-★ s X) e e′
afrom (agree-refl s) X e e′ = irr (SubstEnv∼.from-★ s X) e e′
acto (agree-refl s) X e e′ = irr (SubstEnv∼.cross-to-★ s X) e e′
acfrom (agree-refl s) X e e′ = irr (SubstEnv∼.cross-from-★ s X) e e′

-- renaming at the identity
ren-id : ∀ {Θ} {μ : Env∼ Θ} {A B} (e : ∀ X → μ ‼ X ≡ μ ‼ X)
    (c : μ ⊢ A ∼ B)
  → rename∼ {μ = μ} {μ} (λ X → X) e c ≅ᶜ c
ren-id {μ = μ} e c =
  ≅-sym (subst-ren (λ X → X) e c) ⟫ subst-id idRen c
  where
  idRen : IdS (renAfter {ν′ = μ} (λ X → X) e (idE {μ = μ}))
  iself idRen X = hrefl
  ito idRen X e₀ = !-≅ hrefl
  ifrom idRen X e₀ = ？-≅ hrefl
  icto idRen X e₀ = !-≅ hrefl
  icfrom idRen X e₀ = ？-≅ hrefl

-- an environment renamed along the identity embedding agrees with it
agree-id : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ ν σ) (k : ∀ X → ν ‼ toRenameᵗ id↪ᵗ X ≡ ν ‼ X)
  → Agree (λ X → X) (renAfter {ν′ = ν} (toRenameᵗ id↪ᵗ) k s) s
aself (agree-id s k) X = ≅-sym (ri (SubstEnv∼.self s X))
  where
  ri : ∀ {A B} (c : _ ⊢ A ∼ B) → rename∼ (toRenameᵗ id↪ᵗ) k c ≅ᶜ c
  ri c = ren-ext k (λ _ → refl) toRename-id-eq c ⟫ ren-id (λ _ → refl) c
ato (agree-id s k) X e e′ =
  irr (SubstEnv∼.to-★ s X) e e′
  ⟫ ≅-sym (ren-ext k (λ _ → refl) toRename-id-eq _ ⟫ ren-id (λ _ → refl) _)
afrom (agree-id s k) X e e′ =
  irr (SubstEnv∼.from-★ s X) e e′
  ⟫ ≅-sym (ren-ext k (λ _ → refl) toRename-id-eq _ ⟫ ren-id (λ _ → refl) _)
acto (agree-id s k) X e e′ =
  irr (SubstEnv∼.cross-to-★ s X) e e′
  ⟫ ≅-sym (ren-ext k (λ _ → refl) toRename-id-eq _ ⟫ ren-id (λ _ → refl) _)
acfrom (agree-id s k) X e e′ =
  irr (SubstEnv∼.cross-from-★ s X) e e′
  ⟫ ≅-sym (ren-ext k (λ _ → refl) toRename-id-eq _ ⟫ ren-id (λ _ → refl) _)

-- the lemma at the variables at w itself, the casts unrenamed
varW : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {ν ν′} (h : CastHyp Φs Φt d w δ ν ν′)
  → VarI Φs Φt d w (srcI h) δ (sL h) (eL h) (sR h) (eR h)
varW {d = d} {w} {δ} h =
  VarI-≅ d w (↑ᴵ-refl {w = w} (srcI h)) (↑ᴵ-refl {w = w} δ)
    (λ Z → refl) (λ Y → refl)
    (agree-id (sL h) (kE (νL h))) (agree-id (sR h) (kE (νR h))) refl refl
    (var h (⊒-refl w) (envAt (kE (νL h)) (kE (νCL h)) (eL h))
      (envAt (kE (νR h)) (kE (νCR h)) (eR h)))
  where
  kE : ∀ {Θ} (μ : Env∼ Θ) → ∀ X → μ ‼ toRenameᵗ id↪ᵗ X ≡ μ ‼ X
  kE μ X = cong (μ ‼_) (toRename-id-eq X)

-- a renamed type is `★` only if it was
ren≡★ : ∀ {Θ Θ′} (ρ : Θ ⇒ʳ Θ′) {T : Ty Θ} → renameᵗ ρ T ≡ ★ → T ≡ ★
ren≡★ ρ {★} eq = refl
ren≡★ ρ {＇ X} ()
ren≡★ ρ {‵ ι} ()
ren≡★ ρ {A ⇒ B} ()
ren≡★ ρ {`∀ A} ()

-- the flipped environment keeps the unflipped modes
private
  eF : ∀ {Θ Θ′} (ρ : Θ ⇒ʳ Θ′) (ν₀ : Env∼ Θ) (ν₁ : Env∼ Θ′)
    → (∀ Y → ν₁ ‼ ρ Y ≡ flipᵐ ν₀ ‼ Y) → ∀ Y → flipᵐ ν₁ ‼ ρ Y ≡ ν₀ ‼ Y
  eF ρ ν₀ ν₁ eν Y =
    trans (flip-rename-env {μ = flipᵐ ν₀} {ν₁} ρ eν Y)
      (cong (_‼ Y) (flip-flip ν₀))

  -- environments at the flipped modes, flipped back
  flipAt : ∀ {Θ Θ′} {ρ : Θ ↪ᵗ Θ′} {νE νC : Env∼ Θ}
    → EnvAt ρ (flipᵐ νE) (flipᵐ νC) → EnvAt ρ νE νC
  flipAt {ρ = ρ} {νE} {νC} k =
    envAt (eF (toRenameᵗ ρ) νE (evE k) (keepE k))
      (eF (toRenameᵗ ρ) νC (evC k) (keepC k)) (flipˢ (sealE k))

-- the hypotheses at a function's domain: the environments flipped, and
-- the source and the target swapped
flipHyp : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
  → (h : CastHyp Φs Φt d w δ ν ν′)
  → CastHyp Φt Φs d w (srcI h) (flipᵐ ν) (flipᵐ ν′)
flipHyp {d = d} {w = w} {δ = δ} {ν = ν} {ν′} h = record
  { sL = flip-SubstEnv∼ (sL h)
  ; eL = flipˢ (eL h)
  ; σR = σR h
  ; sR = flip-SubstEnv∼ (sR h)
  ; eR = flipˢ (eR h)
  ; ls = leaf δ
  ; starFree = λ Z ne → starFree h Z (λ eq →
      ne (trans (flipᵐ-‼ ν Z) (cong flipVar∼ eq)))
  ; starFreeR = λ Y ne → starFreeR h Y (λ eq →
      ne (trans (flipᵐ-‼ ν′ Y) (cong flipVar∼ eq)))
  ; okR = sealok-flip (okR h)
  ; igR = ig-flip (igR h)
  ; rvN = λ y → rvF (rvN h (swap⊎ y))
  ; var = λ {w″} e″ kL kR → VarI-≅ d w″ ≈ᴵ-refl ≈ᴵ-refl
      (λ Z → refl) (λ Y → refl)
      (agree-FLg (toRenameᵗ (ρL e″)) (sL h) {ν₀ = flipᵐ (evE kL)}
        {evE kL} (keepE (flipAt kL)) (keepE kL) (flip-flip (evE kL)))
      (agree-FLg (toRenameᵗ (ρS e″)) (sR h) {ν₀ = flipᵐ (evE kR)}
        {evE kR} (keepE (flipAt kR)) (keepE kR) (flip-flip (evE kR)))
      (flip-flip (evC kL)) (flip-flip (evC kR))
      (varF h e″ (flipAt kL) (flipAt kR))
  ; varF = λ {w″} e″ kL kR → VarI-≅ d w″ ≈ᴵ-refl ≈ᴵ-refl
      (λ Z → cong (_‼ Z) (flip-flip ν))
      (λ Y → cong (_‼ Y) (flip-flip ν′))
      (agree-FFg (toRenameᵗ (ρL e″)) (sL h) {ν₀ = flipᵐ (evE kL)}
        {evE kL} (keepE (flipAt kL)) (keepE kL) (flip-flip (evE kL)))
      (agree-FFg (toRenameᵗ (ρS e″)) (sR h) {ν₀ = flipᵐ (evE kR)}
        {evE kR} (keepE (flipAt kR)) (keepE kR) (flip-flip (evE kR)))
      refl refl
      (var h e″ (flipAt kL) (flipAt kR))
  }
  where
  rvF : ∀ {T U} → RvAt w T U (νCR h) → RvAt w T U (flipᵐ (νCR h))
  rvF (β₀ , eσ , eδ , m) =
    β₀ , eσ , eδ , trans (flipᵐ-‼ (νCR h) β₀) (cong flipVar∼ m)

-- the hypotheses in a future, the casts renamed into it
CastHyp-↑ : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w w′}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
  → (h : CastHyp Φs Φt d w δ ν ν′) → (e : w′ ⊒ w)
  → CastHyp Φs Φt d w′ (δ ↑ᴵ e) ν ν′
CastHyp-↑ {d = d} {w′ = w′} {δ = δ} h e = record
  { sL = renSE (ρL e) (sL h)
  ; eL = renameˢ (ρL e) (eL h)
  ; σR = λ Y → renameᵗ (toRenameᵗ (ρS e)) (σR h Y)
  ; sR = renSE (ρS e) (sR h)
  ; eR = renameˢ (ρS e) (eR h)
  ; ls = λ Z → renameEntry (ρL e) (ρR e) (ls h Z)
  ; starFree = λ Z ne eq → starFree h Z ne (ren≡★ (toRenameᵗ (ρL e)) eq)
  ; starFreeR = λ Y ne eq →
      starFreeR h Y ne (ren≡★ (toRenameᵗ (ρS e)) eq)
  ; okR = sealok-ren (ρS e) (ΣR⊒ e) (okR h)
  ; igR = ig-ren (toRenameᵗ (ρS e)) (renameEnv∼-preserves (ρS e) (νR h))
      (igR h)
  ; rvN = λ y → rvN-↑ e (νCR h) (rvN h y)
  ; var = λ {w″} e″ kL kR → VarI-≅ d w″
      (≈ᴵ-sym (↑ᴵ-trans (srcI h) e″ e))
      (≈ᴵ-sym (↑ᴵ-trans δ e″ e))
      (λ Z → refl) (λ Y → refl)
      (aT (ρL e″) (ρL e) (sL h) kL)
      (aT (ρS e″) (ρS e) (sR h) kR)
      refl refl
      (var h (⊒-trans e″ e) (cT (ρL e″) (ρL e) kL) (cT (ρS e″) (ρS e) kR))
  ; varF = λ {w″} e″ kL kR → VarI-≅ d w″
      (≈ᴵ-sym (↑ᴵ-trans δ e″ e))
      (≈ᴵ-sym (↑ᴵ-trans (srcI h) e″ e))
      (λ Z → refl) (λ Y → refl)
      (agree-flip (aT (ρL e″) (ρL e) (sL h) kL))
      (agree-flip (aT (ρS e″) (ρS e) (sR h) kR))
      refl refl
      (varF h (⊒-trans e″ e) (cT (ρL e″) (ρL e) kL)
        (cT (ρS e″) (ρS e) kR))
  }
  where
  -- the composite renaming keeps the store's modes
  eT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (ν₀ : Env∼ Θ₀)
      (ν₂ : Env∼ Θ₂)
    → (∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
    → ∀ Y → ν₂ ‼ toRenameᵗ (π₂ ∘↪ π₁) Y ≡ ν₀ ‼ Y
  eT π₂ π₁ ν₀ ν₂ eν Y =
    trans (cong (ν₂ ‼_) (sym (toRenameᵗ-∘′ π₂ π₁ Y)))
      (trans (eν (toRenameᵗ π₁ Y)) (renameEnv∼-preserves π₁ ν₀ Y))

  cT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) {νE νC : Env∼ Θ₀}
    → EnvAt π₂ (renameEnv∼ π₁ νE) (renameEnv∼ π₁ νC)
    → EnvAt (π₂ ∘↪ π₁) νE νC
  cT π₂ π₁ {νE} {νC} k = envAt (eT π₂ π₁ νE (evE k) (keepE k))
    (eT π₂ π₁ νC (evC k) (keepC k)) (sealE k)

  aT : ∀ {Δ₀ Θ₀ Θ₁ Θ₂} {μ₀ : Env∼ Δ₀} {ν₀ νC₀ : Env∼ Θ₀} {σ₀ : Δ₀ ⇒ˢ Θ₀}
      (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (s : SubstEnv∼ μ₀ ν₀ σ₀)
      (k : EnvAt π₂ (renameEnv∼ π₁ ν₀) (renameEnv∼ π₁ νC₀))
    → Agree (λ Y → Y) (atE (cT π₂ π₁ k) s) (atE k (renSE π₁ s))
  aT {ν₀ = ν₀} π₂ π₁ s k =
    agree-ren {ν₂ = evE k} {evE k} (toRenameᵗ π₁) (toRenameᵗ π₂)
      (toRenameᵗ (π₂ ∘↪ π₁))
      (renameEnv∼-preserves π₁ ν₀) (keepE k) (eT π₂ π₁ ν₀ (evE k) (keepE k))
      refl (toRenameᵗ-∘′ π₂ π₁) (agree-refl (renSE π₁ s))

-- every eager right cast, read at the hypotheses, is valid in the right
-- store
validAt : ∀ {Δ Δ′} {Φs Φt : Corr Δ Δ′} {d w}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ν ν′}
    (h : CastHyp Φs Φt d w δ ν ν′) {C′ A′ : Ty Δ′} (c′ : ν′ ⊢ C′ ∼ A′)
  → Eager c′ → ΣR w ⊢♯ ⌈ subst∼ (sR h) c′ ⌉ˢ (eR h)
validAt h c′ ec′ =
  ⌈⌉ˢ-valid (eR h) (okR h) (subst∼ (sR h) c′) (subst-eager (igR h) c′ ec′)

------------------------------------------------------------------------
-- The statement
------------------------------------------------------------------------

-- the lemma at two given casts: from the source (Φs, `srcI h`) to the
-- target (Φt, δ)
CastCase : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C′ A′ : Ty Δ′} → ν ⊢ C ∼ A → ν′ ⊢ C′ ∼ A′ → Set₁
CastCase {Δ} {Δ′} {ν} {ν′} {C} {A} {C′} {A′} c c′ =
  ∀ d n {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′ → PreB w (δr δ) (σR h) A′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl)
      (castˢ (eR h) (subst∼ (sR h) c′) Vr)

CastLemma : Set₁
CastLemma =
  ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ} {C′ A′ : Ty Δ′}
    (c : ν ⊢ C ∼ A) (c′ : ν′ ⊢ C′ ∼ A′) → Eager c → Eager c′
  → CastCase c c′

-- the lemma with the left cast alone: the right value does not move
-- (notes/logrel-dgg.md, "The left cast alone")
CastCaseL : ∀ {Δ} {ν : Env∼ Δ} {C A : Ty Δ} → ν ⊢ C ∼ A → Set₁
CastCaseL {Δ} {ν} {C} {A} c =
  ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
    (p : Φs ⊢ C ⊑ C′) (r : Φt ⊢ A ⊑ C′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (castˢ (eL h) (subst∼ (sL h) c) Vl) Vr

-- a right `id ★`: its one step is added in front (the cheap direction;
-- dropping it is not free, `proof.LR.DropId`)
dropIdR : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    (c : ν ⊢ C ∼ A) → CastCaseL c → CastCase c (id {μ = ν′} ★)
dropIdR c L ≺ n p r w h pC pA vl vr hyp =
  ℰ-stepR ≺ n r w (β-id vr) (L ≺ n p r w h pC vl vr hyp)
dropIdR c L ≻ zero p r w h pC pA vl vr hyp = ℰ-zero ≻ r w
dropIdR c L ≻ (suc m) p r w h pC pA vl vr (t , a) =
  ℰ-stepR ≻ m r w (β-id vr)
    (L ≻ m p r w h pC vl vr (t , 𝒱-down ≻ (n≤1+n m) p w a))

------------------------------------------------------------------------
-- Identity casts at `★`, at base types and at variables
------------------------------------------------------------------------

-- both sides take an identity step
ℰ-ids : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr} {μ μ′} {B B′}
    (al : Atom B) (ar : Atom B′)
  → Value Vl → Value Vr → 𝒱 d n p w δ Vl Vr
  → ℰ d n p w δ (Vl ⟨ C.id {μ = μ} al ⟩) (Vr ⟨ C.id {μ = μ′} ar ⟩)
ℰ-ids ≺ zero p w al ar vl vr r = ℰ-zero ≺ p w
ℰ-ids ≺ (suc m) p w al ar vl vr r =
  ℰ-stepL ≺ m p w (β-id vl)
    (ℰ-stepR ≺ m p w (β-id vr)
      (ℰ-value ≺ m p w vl vr (𝒱-down ≺ (n≤1+n m) p w r)))
ℰ-ids ≻ zero p w al ar vl vr r = ℰ-zero ≻ p w
ℰ-ids ≻ (suc m) p w al ar vl vr r =
  ℰ-stepR ≻ m p w (β-id vr)
    (ℰ-stepL ≻ m p w (β-id vl)
      (ℰ-value ≻ m p w vl vr (𝒱-down ≻ (n≤1+n m) p w r)))

-- `ι ⊑ ★` does not read the correspondence or the interpretation
ι★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
    {Φ₂ : Corr Δ₂ Δ₂′} {ι} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
    {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d k (ι⊑★ {Φ = Φ₁} {ι = ι}) w δ₁ V V′
  → 𝒱 d k (ι⊑★ {Φ = Φ₂} {ι = ι}) w δ₂ V V′
ι★-at ≺ k w r = r
ι★-at ≻ zero w r = r
ι★-at ≻ (suc k) w r = r

-- `id ★` against `id ★`
caseId★ : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
  → CastCase (id {μ = ν} ★) (id {μ = ν′} ★)
caseId★ d n ★⊑★ ★⊑★ w h pC pA vl vr (t , r) =
  ℰ-ids d n ★⊑★ w ★ ★ vl vr (★⊑★-at d n w r)

-- `id ι` against `id ι`
caseIdι : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {ι}
  → CastCase (id {μ = ν} (‵ ι)) (id {μ = ν′} (‵ ι))
caseIdι {ι = ι} ≺ n ι⊑ι ι⊑ι w h pC pA vl vr (t , r) =
  ℰ-ids ≺ n ι⊑ι w (‵ ι) (‵ ι) vl vr r
caseIdι {ι = ι} ≻ n ι⊑ι ι⊑ι w h pC pA vl vr (t , r) =
  ℰ-ids ≻ n ι⊑ι w (‵ ι) (‵ ι) vl vr r

-- `id Z` against `id Y′` at a paired variable: a base case (`VarI`)
caseVarP : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Z Y′}
  → CastCase (id {μ = ν} (＇ Z)) (id {μ = ν′} (＇ Y′))
caseVarP d n (X⊑Y x) (X⊑Y x′) w h pC pA vl vr (t , r) =
  VarI.selfP (varW h) x x′ n vl vr r

-- `id Z` alone, at a paired or a left-only variable: base cases
caseVarL : ∀ {Δ} {ν : Env∼ Δ} {Z} → CastCaseL (id {μ = ν} (＇ Z))
caseVarL d n (X⊑Y x) (X⊑Y x′) w h pC vl vr (t , r) =
  VarI.selfPL (varW h) x x′ n vl vr r
caseVarL d n (X⊑★ o) (X⊑★ o′) w h pC vl vr (t , r) =
  VarI.selfO (varW h) o o′ n vl vr r

-- `id Z` against `id ★` at a left-only variable
caseVarO : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {Z}
  → CastCase (id {μ = ν} (＇ Z)) (id {μ = ν′} ★)
caseVarO = dropIdR (id (＇ _)) caseVarL

------------------------------------------------------------------------
-- Runs on the right
------------------------------------------------------------------------

-- the world a right run from w arrives at, the left unchanged
arrTags : (w : World) {Δ₁ : TyCtx} → ΔR w ↪ᵗ Δ₁ → TyVar (ΔL w)
  → Tag (ΔL w) Δ₁
arrTags w ρ X = renameTag id↪ᵗ ρ (tag w X)

arrOk : ∀ (w : World) {Δ₁} (ρ : ΔR w ↪ᵗ Δ₁) X
  → arrTags w ρ (toRenameᵗ (embedᶜˢ ([] {ΔL w})) X)
    ≡ renameTag (embedᶜˢ ([] {ΔL w})) ρ (tag w X)
arrOk w ρ X = cong (arrTags w ρ) (toRename-id-eq X)

arrW : (w : World) {Θ′ Δ₁ : TyCtx} {χs : StoreChanges (storeR w) Θ′}
    {p₁ : Prefix Θ′ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Steps (pre w) χs p₁ ρ → World
arrW w {χs = χs} {p₁} {ρ} st =
  mkWorld (ΔL w) _ (arrTags w ρ) _ p₁ (applyStores χs (ΣR w))

arrE : ∀ (w : World) {Θ′ Δ₁} {χs : StoreChanges (storeR w) Θ′}
    {p₁ : Prefix Θ′ Δ₁} {ρ : ΔR w ↪ᵗ Δ₁} (st : Steps (pre w) χs p₁ ρ)
  → arrW w st ⊒ w
arrE w {χs = χs} {ρ = ρ} st =
  stepExt {w = w} [] χs st (arrTags w ρ) (arrOk w ρ)

-- the stages at which a run's arrival is read: any up to s in `≺`; in
-- `≻` the run's k steps are counted first
RunB : Dir → ℕ → ℕ → ℕ → Set
RunB ≺ k m s = m ≤ s
RunB ≻ k m s = k + m ≤ s

-- the left is a value and the right runs to one
ℰ-runR : ∀ d {s} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {k Θ′} {χs : StoreChanges (storeR w) Θ′}
    {W : Term Θ′}
  → Value Ml → Mr —→^ k [ χs ] W → Value W
  → (∀ {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ} (st : Steps (pre w) χs p₁ ρ) {m}
       → RunB d k m s → 𝒱 d m q (arrW w st) (δ ↑ᴵ arrE w st) Ml W)
  → ℰ d s q w δ Ml Mr
ℰ-runR ≺ {s} q w {χs = χs} vl run vW H with steps (pre w) χs
ℰ-runR ≺ {s} q w {χs = χs} vl run vW H | Δ₁ , p₁ , ρ , st =
  ℰ-anti-≺ q none (steps→↠ run) st (arrTags w ρ) (arrOk w ρ)
    (ℰ-value ≺ s q _ vl vW (H st ≤-refl))
ℰ-runR ≻ {s} q w {k = k} vl run vW H with k ≤? s
ℰ-runR ≻ {s} q w {k = k} vl run vW H | no k≰s =
  inj₁ (runs-prefix run (<⇒≤ (≰⇒> k≰s)))
ℰ-runR ≻ {s} q w {δ = δ} {Ml} {Mr} {k = k} {χs = χs} vl run vW H
    | yes k≤s with steps (pre w) χs
ℰ-runR ≻ {s} q w {δ = δ} {Ml} {Mr} {k = k} {χs = χs} vl run vW H
    | yes k≤s | Δ₁ , p₁ , ρ , st =
  subst (λ m → ℰ ≻ m q w δ Ml Mr) (m+[n∸m]≡n k≤s)
    (ℰ-anti-≻ q ↠-refl run st (arrTags w ρ) (arrOk w ρ)
      (ℰ-value ≻ (s ∸ k) q _ vl vW
        (H st (≤-reflexive (m+[n∸m]≡n k≤s)))))

------------------------------------------------------------------------
-- Replaying the right's run after a left step (case 6)
------------------------------------------------------------------------

-- the stage s at which a replay is read, for a clause at stage n′: in
-- `≺` the left's step is counted, in `≻` the right's run
data RStage : Dir → ℕ → ℕ → ℕ → Set where
  r≺ : ∀ {k s} → RStage ≺ k (suc s) s
  r≻ : ∀ {k n′} → RStage ≻ k n′ (k + n′)

-- the stage after the right's allocation at the cast, against the
-- cast's: in `≻` the allocation is counted
AllocB : Dir → ℕ → ℕ → Set
AllocB ≺ s n = n ≤ s
AllocB ≻ s n = s < n

-- the right's allocation step at the cast (as `antiR₁`, keeping the
-- count in `≻`)
antiR₁⁺ : ∀ d {n} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (p : Φ ⊢ A ⊑ A′)
    {w : World} {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘR Δ₁} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {Mr′ : Term ΘR} {χR : StoreChange (storeR w) ΘR}
    {p₁ : Prefix ΘR Δ₁} {ρ : ΔR w ↪ᵗ Δ₁}
  → Mr —→[ χR ] Mr′
  → (st : Steps (pre w) (χR ∷ []) p₁ ρ)
  → (tags : TyVar (ΔL w) → Tag (ΔL w) Δ₁)
  → (ok : ∀ X → tags (toRenameᵗ (embedᶜˢ ([] {ΔL w})) X)
            ≡ renameTag (embedᶜˢ ([] {ΔL w})) ρ (tag w X))
  → (∀ {s} → s ≤ n → AllocB d s n
       → ℰ d s p
           (mkWorld (ΔL w) Δ₁ tags ΘR p₁ (applyStores (χR ∷ []) (ΣR w)))
           (δ ↑ᴵ stepExt {w = w} [] (χR ∷ []) st tags ok) Ml Mr′)
  → ℰ d n p w δ Ml Mr
antiR₁⁺ ≺ p sr st tags ok k =
  ℰ-anti-≺ p none (↠-step sr ↠-refl) st tags ok (k ≤-refl ≤-refl)
antiR₁⁺ ≻ {zero} p sr st tags ok k = ℰ-zero ≻ p _
antiR₁⁺ ≻ {suc s} p sr st tags ok k =
  ℰ-anti-≻ p ↠-refl (more sr none) st tags ok (k (n≤1+n s) ≤-refl)

-- The right ran Mr₁ to W from w₁'s store, arriving in w₂.  In a future
-- w′ of w₂, the left takes a pure step; the rest is read at the replay
-- world (w′'s left store, scope and tags, over w₁'s store), where the
-- right runs Mr₁ again (`proof.LR.Replay`), at the stage s of
-- `RStage`.
ℰ-stepReplay : ∀ d {n′} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (q : Φ ⊢ A ⊑ A′)
    {w₁ w₂ w′ : World} (e₂ : w₂ ⊒ w₁) (e : w′ ⊒ w₂)
    (δ : Interp Δ Δ′ (ΔL w′) (ΔR w′)) {Ml Ml₁ : Term (ΔL w′)}
    {Mr₁ : Term (storeR w₁)} {k₀} {χs₀ : StoreChanges (storeR w₁) (storeR w₂)}
    {W : Term (storeR w₂)}
  → Ml —→ Ml₁ → Mr₁ —→^ k₀ [ χs₀ ] W → Value W
  → StoreRen (ρS e) (applyStores χs₀ (ΣR w₁)) (ΣR w′)
  → (∀ {s} → RStage d k₀ n′ s
       → ℰ d s q (replayW w′ (replayPre (⊒-trans e e₂)) (ΣR w₁)) δ Ml₁ Mr₁)
  → ℰ d n′ q w′ δ Ml (renameᵗᵐ (ρS e) W)
ℰ-stepReplay ≺ {zero} q e₂ e δ sl r v hR k = ℰ-zero ≺ q _
ℰ-stepReplay ≺ {suc s} q e₂ e δ sl r v hR k =
  ℰ-stepL ≺ s q _ sl
    (ℰ-replay≺ᵛ (replayPre (⊒-trans e e₂)) (replayPre e) (ρS e) q
      (release-coh e (replayPre e)) hR r v (k r≺))
ℰ-stepReplay ≻ {n′} q e₂ e δ sl r v hR k =
  ℰ-stepL ≻ n′ q _ sl
    (ℰ-replay≻ᵛ (replayPre (⊒-trans e e₂)) (replayPre e) (ρS e) q
      (release-coh e (replayPre e)) hR r v (k r≻))

------------------------------------------------------------------------
-- Derivations and left-only clauses
------------------------------------------------------------------------

-- derivations between equal types relate the same values
𝒱-at : ∀ d n {Δ Δ′} {Ψ : Corr Δ Δ′} {A₁ A₂ B₁ B₂} → A₁ ≡ A₂ → B₁ ≡ B₂
  → (s₁ : Ψ ⊢ A₁ ⊑ B₁) (s₂ : Ψ ⊢ A₂ ⊑ B₂) → ∀ w
  → ∀ {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n s₁ w δ V V′ → 𝒱 d n s₂ w δ V V′
𝒱-at d n refl refl s₁ s₂ w {δ} {V} {V′} r =
  subst (λ s → 𝒱 d n s w δ V V′) (⊑-unique s₁ s₂) r

-- a derivation into a variable has a variable on the left
nv⊑var : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A Y} → Φ ⊢ A ⊑ ＇ Y → NonVar A → ⊥
nv⊑var (X⊑Y x) ()
nv⊑var (∀⊑ Anv z p) nv = nv⊑var p Anv
nv⊑var (∀⊑ᴸ y Anv z p) nv = nv⊑var p Anv

-- the right type of a left-only binder's body, when not `★`, has no
-- instance `★`
only≢★ : ∀ {Δ Δ′ Θ} {Φ : Corr Δ Δ′} {A B} (σ : Δ′ ⇒ˢ Θ)
  → only Φ ⊢ A ⊑ B → NonVar A → B ≢ ★ → substᵗ σ B ≢ ★
only≢★ {B = ★} σ q nv ne eq = ne refl
only≢★ {B = ＇ Y} σ q nv ne eq = nv⊑var q nv
only≢★ {B = ‵ ι} σ q nv ne ()
only≢★ {B = B₁ ⇒ B₂} σ q nv ne ()
only≢★ {B = `∀ B₁} σ q nv ne ()

-- the `∀⊑` clause, at a right type that is not `★`
only→𝒱 : ∀ d m {Δ Δ′} {Φ : Corr Δ Δ′} {A B} (Anv : NonVar A)
    (z : zero ∈ᵗ A) (q : only Φ ⊢ A ⊑ B) → B ≢ ★ → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → allOnly d m q w δ V V′ → 𝒱 d m (∀⊑ Anv z q) w δ V V′
only→𝒱 d m {B = ★} Anv z q ne w a = ⊥-elim (ne refl)
only→𝒱 ≺ m {B = ＇ Y} Anv z q ne w a = a
only→𝒱 ≻ m {B = ＇ Y} Anv z q ne w a = a
only→𝒱 ≺ m {B = ‵ ι} Anv z q ne w a = a
only→𝒱 ≻ m {B = ‵ ι} Anv z q ne w a = a
only→𝒱 ≺ m {B = B₁ ⇒ B₂} Anv z q ne w a = a
only→𝒱 ≻ m {B = B₁ ⇒ B₂} Anv z q ne w a = a
only→𝒱 ≺ m {B = `∀ B₁} Anv z q ne w a = a
only→𝒱 ≻ m {B = `∀ B₁} Anv z q ne w a = a
