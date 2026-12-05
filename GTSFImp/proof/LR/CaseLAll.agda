module proof.LR.CaseLAll where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `∀ᶜ` (notes/logrel-dgg.md, "The left cast alone"): only the left
--     instantiates, the right value does not move.
--   * `∀⊑` to `∀⊑` (`caseLAllOnly`): case 7's `MainO` without the
--     right's cast (`MainOL`): the target's left-only clause at a
--     descriptor, the left's `β-∀`, the hypothesis's clause at the same
--     descriptor, then the induction hypothesis at the left's body
--     against the right's value.  Example: left
--     `∀ᶜ (id X ↦ id ★) : ∀X.X→★ ∼ ∀X.X→★`, right `ƛ y : ★ → ★`, at
--     `∀X.X→★ ⊑ ★→★`.  Into `★` the clause has slack g (`OnlyCl`): 0 in
--     `≺`, 1 in `≻` (the guarded clause, `allOnlyG→Cl`, `Cl→allOnlyG`),
--     and the right's injection carries over (`injOf-cast`: the body
--     cast keeps the shape, `shape-cast`).
--   * Over a dead variable into `★` (`caseLAllDead`: `∀★⊑★` or `∀⊑★` on
--     either side): the right is injected at `∀★`; in its clause both
--     instantiate, the left also takes `β-∀` (`MainDL`), then the
--     induction hypothesis at the bodies, the new variable dead
--     (`VarI-extD`: no base case).  Example: left `∀ᶜ (id ★)`, right
--     `(Λ ($1 ⟨ℕ!⟩)) ⟨∀★!⟩`, at `∀★ ⊑ ★`.
--   * `∀⊑∀` to `∀⊑∀` (`caseLAllPair`): `CaseAll`'s `MainP` without the
--     right's cast (`MainPL`): both sides instantiate in the clause, the
--     left also takes `β-∀`; the induction hypothesis at the bodies, the
--     new variable paired on both sides (`VarI-extP`).  Example: left
--     `∀ᶜ (id X ↦ id X)`, right `Λ ƛ y : ∀Y.Y→Y`, at `∀X.X→X ⊑ ∀Y.Y→Y`
--     (the rule `⟨⟩⊑`).
--   * The impossible shapes, as `proof.LR.Positions` with the right's
--     cast the identity: `∀ᶜ` across `∀⊑∀`/`∀⊑` (`crossPOL`,
--     `crossOPL`), a left-only binder against `★` or a dead one
--     (`onlyTo★`, `onlyToDead`, `onlyFrom★`, `onlyFromDead`), `inst`
--     from `∀⊑∀` (`instPairL`), `gen` to `∀⊑∀` (`genPairL`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _∸_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; m∸n≤m)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Maybe using (just; nothing)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; all; _⦂∀_[_];
  renameᵗᵐ; ⊢•; ⊢⟨⟩; Inert; inj; ƛ_; Λ_; $; _↑_; _↓_)
open import Reduction using (_—→_; β-∀)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.InterpProps using (_≈ˡ_; ≈ˡ-sym; ≈ˡ-trans; leaf≈;
  ℰᵍ-≡; ℰᵍ-map; Typedᴿ-≡; ≈ᴵ-sym; ↑ᴵ-trans; leafRel-resp;
  transportLeaf-resp)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extPairI;
  GoodI-extOnlyI; GoodI-extDeadI; leafBelowS-good; onlyLeafS-good;
  𝒱≤-cast)
open import proof.LR.Expression using (ℰ-value; ℰ-bind₂ᵀ; mplug;
  renameMFrame; Typedᴿ-mono)
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.CastSubst using (Agree; _≅ᶜ_; ≅ᶜ-⟨⟩; _⟫_; agree-ren;
  renAfter; agree-flip; module CastL; sym-≅; ⟨⟩-inj; sym-refl; aself;
  ≅-sym)
open import proof.LR.CastLemma using (VarI; CastRel; CastRel-map;
  CastRel-resp; CastCaseL; CastHyp; sL; sR; σR; νL; νR; srcI;
  good; goodS; freshP; freshO; freshR; freshPS; freshOS; freshRS;
  starFree; starFreeR; var; varF; ℰ-down; ren≡★; renSE; _⟪_⟫; ls;
  only→𝒱; VarI-ext; agree-refl; toW-≅; fromW-≅)
open import proof.LR.ConvLemma using (PreB; pre≡; PreB-↑; _↑ˢ_; ∀-inj;
  PreB-ext; PreB-body; pre-typed; FreshP; FreshO; both; FreshP-↑;
  FreshO-↑; OnlyCl; leafLe; preB)
open import proof.LR.ConvRight using (FreshR; FreshR-↑)
open import proof.LR.ConvClose using (oracle-all; oracleR-all)
open import proof.LR.ConvMain using (pre∀; allOnlyG→Cl; Cl→allOnlyG;
  nv⊑var; ⊑ι-closed)
open import proof.LR.Case6 using (to-∘∘; retype; here→)
open import proof.LR.Case7 using (𝒱→only; pair→𝒱; oneStepL)
open import proof.LR.CaseAll using (VarI-extP; 𝒱→pair)
open import proof.DGG.CenterRename using (toRenameᵗ-∘)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.LR.IdentityCast using (refl-rename; open-•; selfP-pair;
  selfO-only)
open import proof.LR.IdentityCastR using (selfPairW)
open import proof.LR.Positions using (_at_∈_; ★Along; at★; at→∈; ∈→at;
  keep→; keep←; pair→; only⊑; unall; ★⊑; ★-unren; fresh→; fresh←;
  zero∉⇑)
open import proof.LR.GroundAgree using (only★; Shape; sb; sv; sf; sa; sn;
  shapeOf; down; shape-in; down≡sf; down≡sa; nv-sv; deadShape; shape-cast;
  injOf-sf; injOf-sa)
open import TypeRenaming using (∈→≢★)
open import proof.LR.SubstLemma using (_⇔_; ⇔-id; to; from; 𝒱-XY;
  𝒱-X★; allDeadStar-★)
open import proof.LR.Frame using (cast)

------------------------------------------------------------------------
-- The impossible shapes
------------------------------------------------------------------------

-- source `∀⊑∀`, target `∀⊑`, the right unmoved (`crossPO` at the right's
-- identity)
crossPOL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → pair Φs ⊢ A ⊑ C → zero ∈ᵗ B → only Φt ⊢ B ⊑ `∀ C
  → ⊥
crossPOL c p₁ zB r₁ with ∈→at zB
crossPOL c p₁ zB r₁ | π , x =
  at★ (pair→ p₁ ↔-here (keep← c refl x)) (unall (only⊑ r₁ only-here x))

-- source `∀⊑`, target `∀⊑∀`
crossOPL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A B : Ty (suc Δ)} {C : Ty (suc Δ′)}
    {Φs Φt : Corr Δ Δ′}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → only Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ C
  → ⊥
crossOPL c zA p₁ r₁ with ∈→at zA
crossOPL c zA p₁ r₁ | π , x =
  at★ (pair→ r₁ ↔-here (keep→ c refl x)) (unall (only⊑ p₁ only-here x))

-- a dead variable does not occur
deadIn : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty (suc Δ)} {π}
  → dead Φ ⊢ A ⊑ ★ → zero at π ∈ A → ⊥
deadIn p i with only★ p (at→∈ i)
deadIn p i | ()

-- `∀⊑` against a target body `★`, or a dead target body
onlyTo★ : ∀ {Δ} {ν : Env∼ Δ} {A : Ty (suc Δ)}
  → extᵐ ν ⊢ A ∼ ★ → zero ∈ᵗ A → ⊥
onlyTo★ c zA with ∈→at zA
onlyTo★ c zA | π , x with keep→ c refl x
onlyTo★ c zA | π , x | ()

onlyToDead : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ : Corr Δ Δ′} {A B : Ty (suc Δ)}
  → extᵐ ν ⊢ A ∼ B → zero ∈ᵗ A → dead Φ ⊢ B ⊑ ★ → ⊥
onlyToDead c zA r₁ with ∈→at zA
onlyToDead c zA r₁ | π , x = deadIn r₁ (keep→ c refl x)

onlyFrom★ : ∀ {Δ} {ν : Env∼ Δ} {B : Ty (suc Δ)}
  → extᵐ ν ⊢ ★ ∼ B → zero ∈ᵗ B → ⊥
onlyFrom★ c zB with ∈→at zB
onlyFrom★ c zB | π , x with keep← c refl x
onlyFrom★ c zB | π , x | ()

onlyFromDead : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ : Corr Δ Δ′} {A B : Ty (suc Δ)}
  → extᵐ ν ⊢ A ∼ B → dead Φ ⊢ A ⊑ ★ → zero ∈ᵗ B → ⊥
onlyFromDead c p₁ zB with ∈→at zB
onlyFromDead c p₁ zB | π , x = deadIn p₁ (keep← c refl x)

-- a dead variable is not the bound variable of a body
deadZ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty (suc Δ)}
  → dead Φ ⊢ A ⊑ ★ → zero ∈ᵗ A → ⊥
deadZ p z with ∈→at z
deadZ p z | π , x = deadIn p x

-- left `inst` alone, source `∀⊑∀`: the left sends X to `★` (`fresh←`),
-- where the right keeps its partner (`instPair` at the right's
-- identity)
instPairL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty (suc Δ)} {B : Ty Δ}
    {C : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → zero ∈ᵗ A → instᵐ ν ⊢ A ∼ ⇑ᵗ B → pair Φs ⊢ A ⊑ C → Φt ⊢ B ⊑ `∀ C
  → ⊥
instPairL {B = B} zA c p₁ r with ∈→at zA
instPairL {B = B} zA c p₁ r | π , x =
  at★ (pair→ p₁ ↔-here x)
    (unall (★⊑ (★-unren suc B (fresh← c (zero∉⇑ B) x)) r))

-- left `gen` alone, target `∀⊑∀`: the new variable sits below a `★` of
-- the source (`fresh→`), where the right has `★` too
genPairL : ∀ {Δ Δ′} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    {C : Ty (suc Δ′)} {Φs Φt : Corr Δ Δ′}
  → zero ∈ᵗ B → genᵐ ν ⊢ ⇑ᵗ A ∼ B → Φs ⊢ A ⊑ `∀ C → pair Φt ⊢ B ⊑ C
  → ⊥
genPairL {A = A} zB c p r₁ with ∈→at zB
genPairL {A = A} zB c p r₁ | π , x =
  at★ (pair→ r₁ ↔-here x)
    (unall (★⊑ (★-unren suc A (fresh→ c (zero∉⇑ A) x)) p))

------------------------------------------------------------------------
-- `∀⊑` to `∀⊑`
------------------------------------------------------------------------

-- the left-only clause with slack g (`OnlyCl`; g = 0 is `allOnly`, g = 1
-- the guarded clause into `★` read by `𝒱`), from the hypothesis's
-- clause with the same slack
module MainOL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    {C′ : Ty Δ′} (c : extᵐ ν ⊢ A ∼ B) (ih : CastCaseL c)
    (d : Dir) (g n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : only Φs ⊢ A ⊑ C′) (r₁ : only Φt ⊢ B ⊑ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (t : Typedᴿ w (substᵗ (δr (srcI h)) C′) Vr)
    (hyp : OnlyCl d g n p₁ w (srcI h) Vl Vr)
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

    -- the new variable's leaf bound
    lb : n′ ∸ g ≤′ n
    lb = leafLe g le

    lg : n′ ∸ g ≤ n′
    lg = m∸n≤m n′ g

    L : Leaf (ΔL w′) (ΔR w′)
    L = sem (onlyLeafS d lb cd)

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
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ clρ ρ [ T ]ᶜ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl) refl)

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extOnlyI {T = T} {δ = srcI h ↑ᴵ e} (onlyLeafS-good d lb cd)
      (GoodI-↑ {δ = srcI h} (goodS h) e)

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extOnlyI {T = T} {δ = δe} (onlyLeafS-good d lb cd)
      (GoodI-↑ {δ = δ} (good h) e)

    -- the hypothesis's clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w′ δS₁ (Vl′ ⦂∀ AL [ T ]) Vr′
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ eqL refl
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (hyp e le cd oc)))
      where
      eqL : Vl′ ⦂∀ substᵗ (extsᵗ (δl (srcI h ↑ᴵ e))) A [ T ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong (λ C → Vl′ ⦂∀ C [ T ])
        (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A))))

    typedH : Typedᴿ w′ (substᵗ (δr δS₁) C′) Vr′
    typedH = Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
      (Typedᴿ-mono e t)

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
                (proj₂ (oracle-all d n′) lb lg cd)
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
                (proj₂ (oracle-all d n′) lb lg cd)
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
            → Wl ⟨ SubstEnv∼.self sL‴ zero ⟩
              ≡ Wl ⟨ refl∼ {μ = νL′} (renameᵗ (toRenameᵗ (ρL e₃)) T) ⟩
          selfZ Wl =
            trans (cong (λ cc → Wl ⟨ rename∼ (toRenameᵗ (ρL e‴)) h‴ cc ⟩)
                    (refl-rename (toRenameᵗ (ρL e″)) h″ T))
              (trans (cong (λ cc → Wl ⟨ cc ⟩)
                       (refl-rename (toRenameᵗ (ρL e‴)) h‴
                         (renameᵗ (toRenameᵗ (ρL e″)) T)))
                (cong (λ A₀ → Wl ⟨ refl∼ {μ = νL′} A₀ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρL e″))
                            (toRenameᵗ (ρL e‴)) T)
                    (renameᵗ-cong T
                      (λ X → sym (toRenameᵗ-∘ (ρL e‴) (ρL e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρL e″) (renameEnv∼ ρ (νL h))
            h‴ = eνL

          selfZF : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ SubstEnv∼.self
                     (flip-SubstEnv∼ sL‴) zero ⟩
              ≡ Wl ⟨ refl∼ {μ = flipᵐ νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⟩
          selfZF Wl = ≅ᶜ-⟨⟩ Wl (sym-≅ (⟨⟩-inj (selfZ Wl)) ⟫ sym-refl _)

          g₀ : GoodI δe
          g₀ = GoodI-↑ {δ = δ} (good h) e

          new : ∀ k → CastRel d k (X⊑★ (only-here {Φ = Φs}))
            (X⊑★ (only-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ SubstEnv∼.self sL‴ zero ⟩)
            (λ V → V)
          new k {Wl} {Wr} wl wr r =
            subst (λ M → ℰ d k (X⊑★ (only-here {Φ = Φt})) w‴ δ₂t
                           M Wr)
              (sym (selfZ Wl))
              (CastRel-resp d k (X⊑★ only-here) (X⊑★ only-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfO-only d k lb {w′} cd δe g₀ e₃)
                wl wr (here→ d k w‴ refl r))

          newF : ∀ k → CastRel d k (X⊑★ (only-here {Φ = Φt}))
            (X⊑★ (only-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ SubstEnv∼.self
                         (flip-SubstEnv∼ sL‴) zero ⟩)
            (λ V → V)
          newF k {Wl} {Wr} wl wr r =
            subst (λ M → ℰ d k (X⊑★ (only-here {Φ = Φs})) w‴ δ₂s
                    M Wr)
              (sym (selfZF Wl))
              (CastRel-resp d k (X⊑★ only-here) (X⊑★ only-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfO-only d k lb {w′} cd (srcI h ↑ᴵ e)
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

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ subst∼ (sL hyp₂) c ⟩ ≡ Q ⟨ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C′) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast (clρ ρ [ T ]ᶜ)))) Ql)
          (mplug (renameMFrame (ρS e″) nothing) Qr)
    K e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ (IH.castL₂ e″ Ql) refl
        (ih d (suc j) p₁ r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″) ql qr (t , q))

    coreO : ∀ {s} → s ≤ n′ → ℰ d s r₁ w′ δt₁ Ml₁ Vr′
    coreO {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        (just (cast (clρ ρ [ T ]ᶜ))) nothing typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁
      (renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]) Vr′
    out = oneStepL d r₁ stepL coreO

  goal : OnlyCl d g n r₁ w δ (Vl ⟨ ∀ᶜ cl₁ ⟩) Vr
  goal e le cd oc =
    ℰᵍ-map d _ _
      (λ l w″ e′ V V′ a → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
      (Clause.out e le cd oc)

------------------------------------------------------------------------
-- The right's ground, from the source body to the target body
------------------------------------------------------------------------

-- the shapes that predict no ground
data NoGround {Δ} : Shape Δ → Set where
  ng-b : ∀ {ι} → NoGround (sb ι)
  ng-v : ∀ {X} → NoGround (sv X)
  ng-n : NoGround sn

noGround-down : ∀ {Δ} (s : Shape (suc Δ)) → NoGround (down s)
  → NoGround s
noGround-down (sb ι) ng = ng-b
noGround-down (sv zero) ()
noGround-down (sv (suc X)) ng = ng-v
noGround-down sf ()
noGround-down sa ()
noGround-down sn ng = ng-n

injOf-none : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {B} (r : Φ ⊢ B ⊑ ★)
  → NoGround (shapeOf B) → ∀ {Θ} {V : Term Θ} → injOf r V
injOf-none ★⊑★ ng = tt
injOf-none (⇒⊑★ p q) ()
injOf-none ι⊑★ ng = tt
injOf-none (X⊑★ o) ng = tt
injOf-none {B = `∀ B} (∀⊑ a z r) ng {V = V} =
  injOf-none r (noGround-down (shapeOf B) (subst NoGround (shape-in z) ng))
    {V = V}
injOf-none ∀★⊑★ ()
injOf-none (∀⊑★ ns p) ng with subst NoGround (deadShape p) ng
injOf-none (∀⊑★ ns p) ng | ()
injOf-none bot⊑★ ng = tt

-- the converses of `injOf-sf`, `injOf-sa`
injOf→sf : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) → shapeOf A ≡ sf
  → ∀ {Θ} {V : Term Θ} → injOf p V → injFun V
injOf→sf ★⊑★ () i
injOf→sf (⇒⊑★ p q) eq i = i
injOf→sf ι⊑★ () i
injOf→sf (X⊑★ o) () i
injOf→sf {A = `∀ A} (∀⊑ a z p) eq {V = V} i =
  injOf→sf p (down≡sf (shapeOf A) (trans (sym (shape-in z)) eq)) {V = V} i
injOf→sf ∀★⊑★ () i
injOf→sf (∀⊑★ ns p) eq i with trans (sym (deadShape p)) eq
injOf→sf (∀⊑★ ns p) eq i | ()
injOf→sf bot⊑★ () i

injOf→sa : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A} (p : Φ ⊢ A ⊑ ★) {X} → X ∈ᵗ A
  → shapeOf A ≡ sa → ∀ {Θ} {V : Term Θ} → injOf p V → injAll V
injOf→sa ★⊑★ () eq i
injOf→sa (⇒⊑★ p q) x () i
injOf→sa ι⊑★ () eq i
injOf→sa (X⊑★ o) x () i
injOf→sa {A = `∀ A} (∀⊑ a z p) x eq {V = V} i =
  injOf→sa p z
    (down≡sa (shapeOf A) (trans (sym (shape-in z)) eq) (nv-sv a)) {V = V} i
injOf→sa ∀★⊑★ x eq i = i
injOf→sa (∀⊑★ ns p) x eq i = i
injOf→sa bot⊑★ (∈-all ()) eq i

-- bodies of the same shape predict the same ground
injOf-at : ∀ {Δ Δ′} {Φ Ψ : Corr Δ Δ′} {A B} (p : Φ ⊢ A ⊑ ★)
    (r : Ψ ⊢ B ⊑ ★) {X} → X ∈ᵗ A → ∀ s → shapeOf A ≡ s → shapeOf B ≡ s
  → ∀ {Θ} {V : Term Θ} → injOf p V → injOf r V
injOf-at p r x (sb ι) ea eb i = injOf-none r (subst NoGround (sym eb) ng-b)
injOf-at p r x (sv Y) ea eb i = injOf-none r (subst NoGround (sym eb) ng-v)
injOf-at p r x sf ea eb {V = V} i =
  injOf-sf r eb {V = V} (injOf→sf p ea {V = V} i)
injOf-at p r x sa ea eb {V = V} i =
  injOf-sa r eb {V = V} (injOf→sa p x ea {V = V} i)
injOf-at p r x sn ea eb i = injOf-none r (subst NoGround (sym eb) ng-n)

-- the left's body cast keeps the shape
injOf-cast : ∀ {Δ Δ′} {ν : Env∼ Δ} {Φ Ψ : Corr Δ Δ′} {A B}
    (c : ν ⊢ A ∼ B) (p : Φ ⊢ A ⊑ ★) (r : Ψ ⊢ B ⊑ ★) {X Y}
  → X ∈ᵗ A → Y ∈ᵗ B → ∀ {Θ} {V : Term Θ} → injOf p V → injOf r V
injOf-cast {B = B} c p r x y {V = V} =
  injOf-at p r x (shapeOf B) (shape-cast c (∈→≢★ x) (∈→≢★ y)) refl {V = V}

------------------------------------------------------------------------
-- `∀⊑` to `∀⊑`
------------------------------------------------------------------------

-- by the right type; into `★` the hypothesis's injection carries over,
-- and in `≻` the clause is the guarded one, read with slack 1
caseLAllOnly : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (Anv : NonVar A) (z : zero ∈ᵗ A) (p₁ : only Φs ⊢ A ⊑ C′)
      (Bnv : NonVar B) (zB : zero ∈ᵗ B) (r₁ : only Φt ⊢ B ⊑ C′) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑ Anv z p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑ Bnv zB r₁) w δ (Vl ⟨ subst∼ (sL h) (∀ᶜ c) ⟩) Vr
caseLAllOnly c ih {C′ = ★} ≺ n Anv z p₁ Bnv zB r₁ w h pC {Vr = Vr} vl vr
    (t , i , a) =
  ℰ-value ≺ n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (injOf-cast c p₁ r₁ z zB {V = Vr} i ,
     MainOL.goal c ih ≺ 0 n p₁ r₁ w h pC vl t a)
caseLAllOnly c ih {C′ = ★} ≻ zero Anv z p₁ Bnv zB r₁ w h pC vl vr hyp =
  ℰ-value ≻ zero (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr tt
caseLAllOnly c ih {C′ = ★} ≻ (suc k) Anv z p₁ Bnv zB r₁ w h pC {Vr = Vr}
    vl vr (t , i , a) =
  ℰ-value ≻ (suc k) (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (injOf-cast c p₁ r₁ z zB {V = Vr} i ,
     Cl→allOnlyG Bnv zB r₁ k w
       (MainOL.goal c ih ≻ 1 (suc k) p₁ r₁ w h pC vl t
         (allOnlyG→Cl Anv z p₁ k w a)))
caseLAllOnly c ih {C′ = ＇ Y} d n Anv z p₁ Bnv zB r₁ w h pC vl vr hyp =
  ⊥-elim (nv⊑var p₁ Anv)
caseLAllOnly c ih {C′ = ‵ ι} d n Anv z p₁ Bnv zB r₁ w h pC vl vr hyp =
  ⊥-elim (⊑ι-closed p₁ z)
caseLAllOnly c ih {C′ = C₁ ⇒ C₂} d n Anv z p₁ Bnv zB r₁ w h pC vl vr
    (t , a) =
  ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (only→𝒱 d n Bnv zB r₁ (λ ()) w
      (MainOL.goal c ih d 0 n p₁ r₁ w h pC vl t
        (𝒱→only d n Anv z p₁ (λ ()) w a)))
caseLAllOnly c ih {C′ = `∀ C₁} d n Anv z p₁ Bnv zB r₁ w h pC vl vr
    (t , a) =
  ℰ-value d n (∀⊑ Bnv zB r₁) w (vl 《 all 》) vr
    (only→𝒱 d n Bnv zB r₁ (λ ()) w
      (MainOL.goal c ih d 0 n p₁ r₁ w h pC vl t
        (𝒱→only d n Anv z p₁ (λ ()) w a)))

------------------------------------------------------------------------
-- `∀⊑∀` to `∀⊑∀`
------------------------------------------------------------------------

module MainPL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′}
    {A B : Ty (suc Δ)} {C : Ty (suc Δ′)} (c : extᵐ ν ⊢ A ∼ B)
    (ih : CastCaseL c)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ C) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C))
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  -- the left's body cast at w, and renamed into a future
  cl₁ : extᵐ (νL h)
    ⊢ substᵗ (extsᵗ (δl δ)) A ∼ substᵗ (extsᵗ (δl δ)) B
  cl₁ = subst∼ (ext-SubstEnv∼ (sL h)) c

  clρ : ∀ {Θ} (ρ : ΔL w ↪ᵗ Θ)
    → extᵐ (renameEnv∼ ρ (νL h))
      ⊢ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)
      ∼ renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) B)
  clρ ρ = rename∼ (extᵗ (toRenameᵗ ρ))
    (extᵐ-rename (toRenameᵗ ρ) (renameEnv∼-preserves ρ (νL h))) cl₁

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (wf : WFS cd) (T₀ : Ty (storeR w′))
      (eqT : rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀)
      (B₀ : Ty (suc (storeR w′)))
      (eqB : substᵗ (extsᵗ (δr (δ ↑ᴵ e))) C
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀)
    where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    TR : Ty (ΔR w′)
    TR = rightTyS cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    σe : Δ′ ⇒ˢ storeR w′
    σe = σ₀ ↑ˢ e

    L : Leaf (ΔL w′) (ΔR w′)
    L = sem (leafBelowS d le cd)

    -- the target's and the source's interpretation of the bodies: the
    -- same new leaf, paired
    δt₁ δS₁ : Interp (suc Δ) (suc Δ′) (ΔL w′) (ΔR w′)
    δt₁ = extPairI T TR L δe
    δS₁ = extPairI T TR L (srcI h ↑ᴵ e)

    gt₀ : GoodI δe
    gt₀ = GoodI-↑ {δ = δ} (good h) e

    gs₀ : GoodI (srcI h ↑ᴵ e)
    gs₀ = GoodI-↑ {δ = srcI h} (goodS h) e

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = δe}
      (leafBelowS-good d le cd) gt₀

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extPairI {T = T} {T′ = TR} {δ = srcI h ↑ᴵ e}
      (leafBelowS-good d le cd) gs₀

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    AL : Ty (suc (ΔL w′))
    AL = renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)

    Ct : Ty (suc (storeR w′))
    Ct = renameᵗ (extᵗ (toRenameᵗ ρs)) (substᵗ (extsᵗ σ₀) C)

    eCg : substᵗ (extsᵗ σe) C ≡ Ct
    eCg = sym (∀-inj (renameᵗ-subst (toRenameᵗ ρs) σ₀ (`∀ C)))

    eBt : Ct ≡ B₀
    eBt = trans (sym eCg) (pre∀ C (PreB-↑ preC e) eqB)

    -- the left's type application takes `β-∀`
    Ml₁ : Term (ΔL w′)
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ clρ ρ [ T ]ᶜ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl) refl)

    -- the hypothesis's pair clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′
      → ℰ d s p₁ w′ δS₁ (Vl′ ⦂∀ AL [ T ]) (Vr′ ⦂∀ Ct [ T₀ ])
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ eqL (cong (λ X → Vr′ ⦂∀ X [ T₀ ]) eCg)
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (𝒱→pair d n p₁ w (proj₂ hyp) e le cd wf T₀ eqT
              (substᵗ (extsᵗ σe) C) (PreB-body C (PreB-↑ preC e)))))
      where
      eqL : Vl′ ⦂∀ substᵗ (extsᵗ (δl (srcI h ↑ᴵ e))) A [ T ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong (λ X → Vl′ ⦂∀ X [ T ])
        (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A))))

    -- the right's type application is typed
    typedH : Typedᴿ w′ (substᵗ (δr δS₁) C) (Vr′ ⦂∀ Ct [ T₀ ])
    typedH = typedᴿ (Ct [ T₀ ]ᵗ) eqTy (⊢• {A = T₀} tV)
      where
      tV = retype (cong `∀ eCg)
        (pre-typed (PreB-↑ preC e)
          (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) (`∀ C))
            (Typedᴿ-mono e (proj₁ hyp))))
      eqTy : substᵗ (δr δS₁) C ≡ renameᵗ (toRenameᵗ (ιʷ w′)) (Ct [ T₀ ]ᵗ)
      eqTy =
        trans (cong (λ U → substᵗ (U •ˢ δr δe) C) eqT)
          (trans (pre≡ (PreB-ext C (PreB-↑ preC e) T₀))
            (cong (renameᵗ (toRenameᵗ (ιʷ w′)))
              (trans (open-• σe T₀ C) (cong (_[ T₀ ]ᵗ) eCg))))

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

      σ₂ : suc Δ′ ⇒ˢ storeR w″
      σ₂ = (T₀ •ˢ σe) ↑ˢ e″

      hR : ∀ Y → CastL.σC (sR h) ρs T₀ (ρS e″) Y ≡ σ₂ Y
      hR zero = refl
      hR (suc Y) =
        trans (CastL.σC-suc (sR h) ρs T₀ (ρS e″) Y)
          (sym (renameᵗ-comp (toRenameᵗ ρs) (toRenameᵗ (ρS e″)) (σ₀ Y)))

      νR₂ : Env∼ (storeR w″)
      νR₂ = renameEnv∼ (ρS e″) (renameEnv∼ ρs (νR h))

      sR₂ : SubstEnv∼ (extᵐ ν′) νR₂ σ₂
      sR₂ = CastL.envL (sR h) ρs T₀ (ρS e″) hR

      hyp₂ : CastHyp (pair Φs) (pair Φt) d w″ (δt₁ ↑ᴵ e″) (extᵐ ν)
        (extᵐ ν′)
      hyp₂ = record
        { sL = sL₂
        ; σR = σ₂
        ; sR = sR₂
        ; ls = leaf (δS₁ ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δt₁} gt₁ e″
        ; goodS = GoodI-↑ {δ = δS₁} gS₁ e″
        ; freshP = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = L} {rk = both} fPX
            ; (↔-pair {X = Z} x) → FreshP-↑ {d = d} e″ {L = leaf δe Z}
                {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)) }
        ; freshO = λ
            { (only-pair {X = Z} o) → FreshO-↑ {d = d} e″ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)) }
        ; freshR = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = L} fRX
            ; (↔-pair {X = Z} x) → FreshR-↑ {d = d} e″ {L = leaf δe Z}
                (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
        ; freshPS = λ
            { ↔-here → FreshP-↑ {d = d} e″ {L = L} {rk = both} fPX
            ; (↔-pair {X = Z} x) → FreshP-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { (only-pair {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { ↔-here → FreshR-↑ {d = d} e″ {L = L} fRX
            ; (↔-pair {X = Z} x) → FreshR-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
        ; starFree = λ
            { zero ne′ eq → ne′ refl
            ; (suc Z) ne′ eq → starFree h Z ne′
                (ren≡★ (toRenameᵗ ρ) (ren≡★ (toRenameᵗ (ρL e″)) eq)) }
        ; starFreeR = λ
            { zero ne′ eq → ne′ refl
            ; (suc Y) ne′ eq → starFreeR h Y ne′
                (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e″)) eq)) }
        ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
        ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
        }
        where
        fPX : FreshP d both w′ L T T₀
        fPX = proj₁ (oracle-all d n′) le ≤-refl cd wf T₀ eqT

        fRX : FreshR d w′ L T₀
        fRX = oracleR-all d n′ le ≤-refl cd wf T₀ eqT

        module Var {w‴} (e‴ : w‴ ⊒ w″) {νL′ : Env∼ (ΔL w‴)}
            (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
              ≡ renameEnv∼ (ρL e″) (renameEnv∼ ρ (νL h)) ‼ X)
            {νR′ : Env∼ (storeR w‴)}
            (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y ≡ νR₂ ‼ Y) where

          e₃ : w‴ ⊒ w′
          e₃ = ⊒-trans e‴ e″

          E′ : w‴ ⊒ w
          E′ = E e₃

          δ₂t δ₂s : Interp (suc Δ) (suc Δ′) (ΔL w‴) (ΔR w‴)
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

          πR : storeR w ⇒ʳ storeR w″
          πR = CastL.πL (sR h) ρs T₀ (ρS e″)

          pw₂ : ∀ X → toRenameᵗ (ρS e‴) (πR X) ≡ toRenameᵗ (ρS E′) X
          pw₂ = to-∘∘ (ρS e‴) (ρS e″) ρs

          eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
          eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
            (trans (eν (πR Y)) (CastL.eπL (sR h) ρs T₀ (ρS e″) Y))

          aR : Agree suc (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          aR = agree-ren {ν₂ = νR′} {νR′} πR (toRenameᵗ (ρS e‴))
            (toRenameᵗ (ρS E′)) (CastL.eπL (sR h) ρs T₀ (ρS e″)) eν eν′
            refl pw₂ (CastL.envL-old (sR h) ρs T₀ (ρS e″) hR)


          -- the new variable's world casts are `refl∼` on both sides
          selfZ : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ SubstEnv∼.self sL‴ zero ⟩
              ≡ Wl ⟨ refl∼ {μ = νL′} (renameᵗ (toRenameᵗ (ρL e₃)) T) ⟩
          selfZ Wl =
            trans (cong (λ cc → Wl ⟨ rename∼ (toRenameᵗ (ρL e‴)) h‴ cc ⟩)
                    (refl-rename (toRenameᵗ (ρL e″)) h″ T))
              (trans (cong (λ cc → Wl ⟨ cc ⟩)
                       (refl-rename (toRenameᵗ (ρL e‴)) h‴
                         (renameᵗ (toRenameᵗ (ρL e″)) T)))
                (cong (λ A₀ → Wl ⟨ refl∼ {μ = νL′} A₀ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρL e″))
                            (toRenameᵗ (ρL e‴)) T)
                    (renameᵗ-cong T
                      (λ X → sym (toRenameᵗ-∘ (ρL e‴) (ρL e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρL e″) (renameEnv∼ ρ (νL h))
            h‴ = eνL

          selfZR : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ SubstEnv∼.self
                     (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂) zero ⟩
              ≡ Wr ⟨ refl∼ {μ = νR′} (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⟩
          selfZR Wr =
            trans (cong (λ cc → Wr ⟨ rename∼ (toRenameᵗ (ρS e‴)) eν cc ⟩)
                    (refl-rename (toRenameᵗ (ρS e″)) h″ T₀))
              (trans (cong (λ cc → Wr ⟨ cc ⟩)
                       (refl-rename (toRenameᵗ (ρS e‴)) eν
                         (renameᵗ (toRenameᵗ (ρS e″)) T₀)))
                (cong (λ A₀ → Wr ⟨ refl∼ {μ = νR′} A₀ ⟩)
                  (trans (renameᵗ-comp (toRenameᵗ (ρS e″))
                            (toRenameᵗ (ρS e‴)) T₀)
                    (renameᵗ-cong T₀
                      (λ X → sym (toRenameᵗ-∘ (ρS e‴) (ρS e″) X))))))
            where
            h″ = renameEnv∼-preserves (ρS e″) (renameEnv∼ ρs (νR h))

          selfZF : ∀ (Wl : Term (ΔL w‴))
            → Wl ⟨ SubstEnv∼.self
                     (flip-SubstEnv∼ sL‴) zero ⟩
              ≡ Wl ⟨ refl∼ {μ = flipᵐ νL′}
                       (renameᵗ (toRenameᵗ (ρL e₃)) T) ⟩
          selfZF Wl = ≅ᶜ-⟨⟩ Wl (sym-≅ (⟨⟩-inj (selfZ Wl)) ⟫ sym-refl _)

          selfZRF : ∀ (Wr : Term (storeR w‴))
            → Wr ⟨ SubstEnv∼.self (flip-SubstEnv∼
                     (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)) zero ⟩
              ≡ Wr ⟨ refl∼ {μ = flipᵐ νR′}
                       (renameᵗ (toRenameᵗ (ρS e₃)) T₀) ⟩
          selfZRF Wr = ≅ᶜ-⟨⟩ Wr (sym-≅ (⟨⟩-inj (selfZR Wr)) ⟫ sym-refl _)

          new : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
            (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ SubstEnv∼.self sL‴ zero ⟩)
            (λ V → V ⟨ SubstEnv∼.self
                         (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
                         zero ⟩)
          new k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZ V)) (λ V → sym (selfZR V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfPairW d k le cd T₀ eqT wf (srcI h ↑ᴵ e) δe gs₀ gt₀ e₃))

          newF : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
            (X⊑Y (↔-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ SubstEnv∼.self
                         (flip-SubstEnv∼ sL‴) zero ⟩)
            (λ V → V ⟨ SubstEnv∼.self (flip-SubstEnv∼
                         (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
                         zero ⟩)
          newF k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZF V)) (λ V → sym (selfZRF V))
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfPairW d k le cd T₀ eqT wf δe (srcI h ↑ᴵ e) gt₀ gs₀ e₃))

          -- the left alone at the new variable: the identity-cast lemma
          newL : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
            (X⊑Y (↔-here {Φ = Φt})) w‴ δ₂s δ₂t
            (λ V → V ⟨ SubstEnv∼.self sL‴ zero ⟩)
            (λ V → V)
          newL k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZ V)) (λ V → refl)
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″))
                (selfP-pair d k le cd (srcI h ↑ᴵ e) δe gt₀ e₃))

          newLF : ∀ k → CastRel d k (X⊑Y (↔-here {Φ = Φt}))
            (X⊑Y (↔-here {Φ = Φs})) w‴ δ₂t δ₂s
            (λ V → V ⟨ SubstEnv∼.self
                         (flip-SubstEnv∼ sL‴) zero ⟩)
            (λ V → V)
          newLF k =
            CastRel-map d k w‴ (λ a → a) (λ w₄ e₄ a → a)
              (λ V → sym (selfZF V)) (λ V → refl)
              (CastRel-resp d k (X⊑Y ↔-here) (X⊑Y ↔-here) w‴
                (≈ᴵ-sym (↑ᴵ-trans δt₁ e‴ e″)) (≈ᴵ-sym (↑ᴵ-trans δS₁ e‴ e″))
                (selfP-pair d k le cd δe (srcI h ↑ᴵ e) gs₀ e₃))

          var₂ : VarI (pair Φs) (pair Φt) d w‴ δ₂s δ₂t
            sL‴
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarI-extP d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)
            new newL

          varF₂ : VarI (pair Φt) (pair Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sL‴)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarI-extP d w‴ lv lvs (agree-flip aL) (agree-flip aR)
            (CastHyp.varF h E′ eνL′ eν′) newF newLF

      preC₂ : PreB w″ (δr (δt₁ ↑ᴵ e″)) σ₂ C
      preC₂ = PreB-↑ (subst (λ U → PreB w′ (U •ˢ δr δe) (T₀ •ˢ σe) C)
        (sym eqT) (PreB-ext C (PreB-↑ preC e) T₀)) e″

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ subst∼ (sL hyp₂) c ⟩ ≡ Q ⟨ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

    -- the casts, by the induction hypothesis
    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ (substᵗ (δr (δS₁ ↑ᴵ e″)) C) Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast (clρ ρ [ T ]ᶜ)))) Ql)
          (mplug (renameMFrame (ρS e″) nothing) Qr)
    K e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ (IH.castL₂ e″ Ql) refl
        (ih d (suc j) p₁ r₁ _ (IH.hyp₂ e″) (IH.preC₂ e″) ql qr (t , q))

    coreP : ∀ {s} → s ≤ n′ → ℰ d s r₁ w′ δt₁ Ml₁ (Vr′ ⦂∀ Ct [ T₀ ])
    coreP {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        (just (cast (clρ ρ [ T ]ᶜ))) nothing typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁
      (renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
      (Vr′ ⦂∀ B₀ [ T₀ ])
    out =
      subst (λ X → ℰ d n′ r₁ w′ δt₁
                     (renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩)
                       ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ])
                     (Vr′ ⦂∀ X [ T₀ ]))
        eBt (oneStepL d r₁ stepL coreP)

  goal : ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ ∀ᶜ cl₁ ⟩) Vr
  goal =
    ℰ-value d n (∀⊑∀ r₁) w (vl 《 all 》) vr
      (pair→𝒱 d n r₁ w
        (λ e le cd wf T₀ eqT B₀ eqB →
          ℰᵍ-map d _ _
            (λ l w″ e′ V V′ a →
              𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
            (Clause.out e le cd wf T₀ eqT B₀ eqB)))

-- left `∀ᶜ` alone from `∀⊑∀` to `∀⊑∀`: the induction hypothesis at the
-- bodies, the new variable paired on both sides
caseLAllPair : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C : Ty (suc Δ′)} d n {Φs Φt : Corr Δ Δ′}
      (p₁ : pair Φs ⊢ A ⊑ C) (r₁ : pair Φt ⊢ B ⊑ C) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) (`∀ C)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n (∀⊑∀ p₁) w (srcI h) Vl Vr
  → ℰ d n (∀⊑∀ r₁) w δ (Vl ⟨ subst∼ (sL h) (∀ᶜ c) ⟩) Vr
caseLAllPair c ih d n p₁ r₁ w h pC vl vr hyp =
  MainPL.goal c ih d n p₁ r₁ w h pC vl vr hyp

------------------------------------------------------------------------
-- Into `★` over a dead variable (`∀★⊑★`, `∀⊑★`)
------------------------------------------------------------------------

private
  -- `★⊑★` does not read the interpretation
  ★⊑★-at : ∀ d k {Δ₁ Δ₁′ Δ₂ Δ₂′} {Φ₁ : Corr Δ₁ Δ₁′}
      {Φ₂ : Corr Δ₂ Δ₂′} w {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)}
      {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)} {V V′}
    → 𝒱 d k (★⊑★ {Φ = Φ₁}) w δ₁ V V′ → 𝒱 d k (★⊑★ {Φ = Φ₂}) w δ₂ V V′
  ★⊑★-at ≺ k w r = r
  ★⊑★-at ≻ zero w r = r
  ★⊑★-at ≻ (suc k) w r = r

-- VarI under one more dead variable: it has no base cases
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) Δ′ (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {νL₁ νL₂ : Env∼ (ΔL w)} {νR₁ νR₂ : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ σR₂ : Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂} {sR₂ : SubstEnv∼ ν′ νR₂ σR₂}
    (lvs : ∀ Z → leaf δ₁s Z ≈ˡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≈ˡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree (λ Y → Y) sR₁ sR₂)
  where

  private
    vP : ∀ {Z Y′} (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y (↔-dead x)) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x a =
      to (𝒱-XY d _ x w)
        (leafRel-resp d _ w (≈ˡ-sym (lvs _))
          (from (𝒱-XY d _ (↔-dead x) w) a))

    uP : ∀ {Z Y′} (x : Φt ∋ Z ↔ Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y (↔-dead x)) w′ (δ₂t ↑ᴵ e) V V′
    uP x w′ e a =
      to (𝒱-XY d _ (↔-dead x) w′)
        (leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lvt _))
          (from (𝒱-XY d _ x w′) a))

    vO : ∀ {Z} (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ (only-dead o)) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o a =
      to (𝒱-X★ d _ o w)
        (leafRel-resp d _ w (≈ˡ-sym (lvs _))
          (from (𝒱-X★ d _ (only-dead o) w) a))

    uO : ∀ {Z} (o : Φt ∋ Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ (only-dead o)) w′ (δ₂t ↑ᴵ e) V V′
    uO o w′ e a =
      to (𝒱-X★ d _ (only-dead o) w′)
        (leafRel-resp d _ w′ (transportLeaf-resp (ρL e) (ρR e) (lvt _))
          (from (𝒱-X★ d _ o w′) a))

    selfL : ∀ Z V → V ⟨ SubstEnv∼.self sL₁ Z ⟩
      ≡ V ⟨ SubstEnv∼.self sL₂ (suc Z) ⟩
    selfL Z V = ≅ᶜ-⟨⟩ V (≅-sym (aself aL Z))

    selfR : ∀ Y′ V → V ⟨ SubstEnv∼.self sR₁ Y′ ⟩
      ≡ V ⟨ SubstEnv∼.self sR₂ Y′ ⟩
    selfR Y′ V = ≅ᶜ-⟨⟩ V (≅-sym (aself aR Y′))

  VarI-extD : VarI Φs Φt d w δ₁s δ₁t sL₁ sR₁
    → VarI (dead Φs) (dead Φt) d w δ₂s δ₂t sL₂ sR₂
  VarI.selfP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) (↔-dead x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (selfR Y′)
      (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-extD v) (↔-dead {X = Z} x) (↔-dead x′) k =
    CastRel-map d k w (vP x) (uP x′) (selfL Z) (λ V → refl)
      (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-extD v) (only-dead {X = Z} o) (only-dead o′) k =
    CastRel-map d k w (vO o) (uO o′) (selfL Z) (λ V → refl)
      (VarI.selfO v o o′ k)
  VarI.toP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (vP x) (λ w′ e a → ★⊑★-at d _ w′ a)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aL Z eq eq t)))
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-extD v) (only-dead {X = Z} o) eq t k =
    CastRel-map d k w (vO o) (λ w′ e a → ★⊑★-at d _ w′ a)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aL Z eq eq t))) (λ V → refl)
      (VarI.toO v o eq t k)
  VarI.fromP (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aL Z eq eq t)))
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-extD v) (only-dead {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aL Z eq eq t))) (λ V → refl)
      (VarI.fromO v o eq t k)
  VarI.genTo (VarI-extD v) (↔-dead {X = Z} {Y = Y′} x) (only-dead o)
      eq′ t′ k =
    CastRel-map d k w (vP x) (uO o) (selfL Z)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (toW-≅ aR Y′ eq′ eq′ t′)))
      (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-extD v) (only-dead {X = Z} o) (↔-dead {Y = Y′} x)
      eq′ t′ k =
    CastRel-map d k w (vO o) (uP x) (selfL Z)
      (λ V → ≅ᶜ-⟨⟩ V (≅-sym (fromW-≅ aR Y′ eq′ eq′ t′)))
      (VarI.genFrom v o x eq′ t′ k)

-- a right value injected at `∀★` holds a value of type `∀★`
typed∀ : ∀ {w : World} {Wr : Term (storeR w)} {μ} {A B}
    {cr : μ ⊢ A ∼ B} → Inert cr → IsInj∀ cr
  → Typedᴿ w ★ (Wr ⟨ cr ⟩) → Typedᴿ w (`∀ ★) Wr
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ ★ refl (⊢⟨⟩ tw _)) =
  typedᴿ (`∀ ★) refl tw
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (＇ X) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (‵ ι) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (A ⇒ B) () tr)
typed∀ (inj ⦃ Gᵍ = ∀★ ⦄) tt (typedᴿ (`∀ A) () tr)
typed∀ (inj ⦃ Gᵍ = ＇ X ⦄) () t
typed∀ (inj ⦃ Gᵍ = ‵ ι ⦄) () t
typed∀ (inj ⦃ Gᵍ = ★⇒★ ⦄) () t

-- its instantiation has type `★`
inst★ : ∀ {w : World} {W : Term (storeR w)} → Typedᴿ w (`∀ ★) W
  → ∀ T₀ → Typedᴿ w ★ (W ⦂∀ ★ [ T₀ ])
inst★ (typedᴿ (`∀ ★) refl tw) T₀ = typedᴿ ★ refl (⊢• {A = T₀} tw)
inst★ (typedᴿ (`∀ (＇ X)) () tw) T₀
inst★ (typedᴿ (`∀ (‵ ι)) () tw) T₀
inst★ (typedᴿ (`∀ (A ⇒ B)) () tw) T₀
inst★ (typedᴿ (`∀ (`∀ A)) () tw) T₀
inst★ (typedᴿ (＇ X) () tw) T₀
inst★ (typedᴿ (‵ ι) () tw) T₀
inst★ (typedᴿ ★ () tw) T₀
inst★ (typedᴿ (A ⇒ B) () tw) T₀

-- the dead clause, from the hypothesis's: both instantiate, the left
-- also takes `β-∀`, then the induction hypothesis at the left's body
-- against the right's instantiation
module MainDL {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) (ih : CastCaseL c)
    (d : Dir) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (p₁ : dead Φs ⊢ A ⊑ ★) (r₁ : dead Φt ⊢ B ⊑ ★) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    {Vl : Term (ΔL w)} {Wr : Term (storeR w)} (vl : Value Vl)
    (tW : Typedᴿ w (`∀ ★) Wr)
    (hyp : allDead d n p₁ w (srcI h) Vl Wr)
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

  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (cd : SDesc (ΔL w′) (ΔR w′)) (wf : WFS cd) (T₀ : Ty (storeR w′))
      (eqT : rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀) where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = leftTyS cd

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    δt₁ δS₁ : Interp (suc Δ) Δ′ (ΔL w′) (ΔR w′)
    δt₁ = extDeadI T δe
    δS₁ = extDeadI T (srcI h ↑ᴵ e)

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Ir : Term (storeR w′)
    Ir = renameᵗᵐ ρs Wr ⦂∀ ★ [ T₀ ]

    AL : Ty (suc (ΔL w′))
    AL = renameᵗ (extᵗ (toRenameᵗ ρ)) (substᵗ (extsᵗ (δl δ)) A)

    Ml₁ : Term (ΔL w′)
    Ml₁ = (Vl′ ⦂∀ AL [ T ]) ⟨ clρ ρ [ T ]ᶜ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→ Ml₁
    stepL =
      subst (λ X → renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ X [ T ] —→ Ml₁)
        (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ B)))
        (β-∀ (renameᵗᵐ-preserves-Value ρ vl) refl)

    gS₁ : GoodI δS₁
    gS₁ = GoodI-extDeadI {T = T} {δ = srcI h ↑ᴵ e}
      (GoodI-↑ {δ = srcI h} (goodS h) e)

    gt₁ : GoodI δt₁
    gt₁ = GoodI-extDeadI {T = T} {δ = δe} (GoodI-↑ {δ = δ} (good h) e)

    -- the hypothesis's clause at the same descriptor
    clauseH : ∀ {s} → s ≤ n′ → ℰ d s p₁ w′ δS₁ (Vl′ ⦂∀ AL [ T ]) Ir
    clauseH s≤ =
      ℰ-down d s≤ p₁ w′ gS₁
        (ℰᵍ-≡ eqL refl
          (ℰᵍ-map d n′ w′
            (λ l w″ e′ V V′ a → 𝒱≤-cast d (≤′-trans l le) l p₁ w″ a)
            (hyp e le cd wf T₀ eqT)))
      where
      eqL : Vl′ ⦂∀ substᵗ (extsᵗ (δl (srcI h ↑ᴵ e))) A [ T ]
        ≡ Vl′ ⦂∀ AL [ T ]
      eqL = cong (λ C → Vl′ ⦂∀ C [ T ])
        (sym (∀-inj (renameᵗ-subst (toRenameᵗ ρ) (δl δ) (`∀ A))))

    typedH : Typedᴿ w′ ★ Ir
    typedH = inst★ (Typedᴿ-mono e tW) T₀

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

      hyp₂ : CastHyp (dead Φs) (dead Φt) d w″ (δt₁ ↑ᴵ e″) (extᵐ ν) ν′
      hyp₂ = record
        { sL = sL₂
        ; σR = (σR h ↑ˢ e) ↑ˢ e″
        ; sR = sR₂
        ; ls = leaf (δS₁ ↑ᴵ e″)
        ; good = GoodI-↑ {δ = δt₁} gt₁ e″
        ; goodS = GoodI-↑ {δ = δS₁} gS₁ e″
        ; freshP = λ
            { (↔-dead {X = Z} x) → FreshP-↑ {d = d} e″ {L = leaf δe Z}
                {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)) }
        ; freshO = λ
            { (only-dead {X = Z} o) → FreshO-↑ {d = d} e″ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)) }
        ; freshR = λ
            { (↔-dead {X = Z} x) → FreshR-↑ {d = d} e″ {L = leaf δe Z}
                (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
        ; freshPS = λ
            { (↔-dead {X = Z} x) → FreshP-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x)) }
        ; freshOS = λ
            { (only-dead {X = Z} o) → FreshO-↑ {d = d} e″
                {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o)) }
        ; freshRS = λ
            { (↔-dead {X = Z} x) → FreshR-↑ {d = d} e″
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

          var₂ : VarI (dead Φs) (dead Φt) d w‴ δ₂s δ₂t
            sL‴
            (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
          var₂ = VarI-extD d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)

          varF₂ : VarI (dead Φt) (dead Φs) d w‴ δ₂t δ₂s
            (flip-SubstEnv∼ sL‴)
            (flip-SubstEnv∼
              (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
          varF₂ = VarI-extD d w‴ lv lvs (agree-flip aL) (agree-flip aR)
            (CastHyp.varF h E′ eνL′ eν′)

      castL₂ : ∀ (Q : Term (ΔL w″))
        → Q ⟨ subst∼ (sL hyp₂) c ⟩ ≡ Q ⟨ renameᵐᶜ (ρL e″) (clρ ρ [ T ]ᶜ) ⟩
      castL₂ Q = CastL.castL (sL h) ρ T (ρL e″) hL c Q

    K : ∀ {w″} (e″ : w″ ⊒ w′) {k} → k ≤ n′ → ∀ {Ql Qr}
      → Value Ql → Value Qr → 𝒱 d k p₁ w″ (δS₁ ↑ᴵ e″) Ql Qr
      → Typedᴿ w″ ★ Qr
      → ℰ d k r₁ w″ (δt₁ ↑ᴵ e″)
          (mplug (renameMFrame (ρL e″) (just (cast (clρ ρ [ T ]ᶜ)))) Ql)
          (mplug (renameMFrame (ρS e″) nothing) Qr)
    K e″ {zero} k≤ ql qr q t = ℰ-zero d r₁ _
    K e″ {suc j} k≤ {Ql} {Qr} ql qr q t =
      ℰᵍ-≡ (IH.castL₂ e″ Ql) refl
        (ih d (suc j) p₁ r₁ _ (IH.hyp₂ e″) (preB refl) ql qr (t , q))

    coreD : ∀ {s} → s ≤ n′ → ℰ d s r₁ w′ δt₁ Ml₁ Ir
    coreD {s} s≤ =
      ℰ-bind₂ᵀ d s p₁ r₁ w′ {δ₁ = δS₁} {δ₂ = δt₁}
        (just (cast (clρ ρ [ T ]ᶜ))) nothing typedH
        (clauseH s≤)
        (λ e″ k≤ ql qr q t → K e″ (≤-trans k≤ s≤) ql qr q t)

    out : ℰ d n′ r₁ w′ δt₁
      (renameᵗᵐ ρ (Vl ⟨ ∀ᶜ cl₁ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]) Ir
    out = oneStepL d r₁ stepL coreD

  goal : allDead d n r₁ w δ (Vl ⟨ ∀ᶜ cl₁ ⟩) Wr
  goal e le cd wf T₀ eqT =
    ℰᵍ-map d _ _
      (λ l w″ e′ V V′ a → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a)
      (Clause.out e le cd wf T₀ eqT)

-- the derivations from a `∀` over a dead variable into `★`, and their
-- bodies
data DeadAt {Δ Δ′} {Φ : Corr Δ Δ′} : ∀ {A : Ty (suc Δ)}
    → Φ ⊢ `∀ A ⊑ ★ → dead Φ ⊢ A ⊑ ★ → Set where
  da★ : DeadAt ∀★⊑★ ★⊑★
  da⊑ : ∀ {A} {ns : NonStar A} {q : dead Φ ⊢ A ⊑ ★} → DeadAt (∀⊑★ ns q) q

-- the value relation there: the injection's clause, one stage down in
-- `≻`
DStage : Dir → ℕ → (ℕ → Set) → Set
DStage ≺ n P = P n
DStage ≻ zero P = ⊤
DStage ≻ (suc k) P = P k

deadV : ∀ d n {Δ Δ′} {Φ : Corr Δ Δ′} {A : Ty (suc Δ)}
    {p : Φ ⊢ `∀ A ⊑ ★} {q : dead Φ ⊢ A ⊑ ★} → DeadAt p q → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → DStage d n (λ k → allDeadStar d k q w δ Vl Vr) ⇔ 𝒱 d n p w δ Vl Vr
deadV ≺ n {Φ = Φ} da★ w = allDeadStar-★ ≺ n {Ψ = Φ} w
deadV ≻ zero da★ w = ⇔-id
deadV ≻ (suc k) {Φ = Φ} da★ w = allDeadStar-★ ≻ k {Ψ = Φ} w
deadV ≺ n da⊑ w = ⇔-id
deadV ≻ zero da⊑ w = ⇔-id
deadV ≻ (suc k) da⊑ w = ⇔-id

-- the injection's clause, from the hypothesis's
deadStep : ∀ {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ d k {Φs Φt : Corr Δ Δ′} (p₁ : dead Φs ⊢ A ⊑ ★)
      (r₁ : dead Φt ⊢ B ⊑ ★) w
      {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr → Typedᴿ w ★ Vr
  → allDeadStar d k p₁ w (srcI h) Vl Vr
  → allDeadStar d k r₁ w δ (Vl ⟨ subst∼ (sL h) (∀ᶜ c) ⟩) Vr
deadStep c ih d k p₁ r₁ w h vl (wv 《 i 》) t (ij , a) =
  ij , MainDL.goal c ih d k p₁ r₁ w h vl (typed∀ i ij t) a
deadStep c ih d k p₁ r₁ w h vl (ƛ N) t ()
deadStep c ih d k p₁ r₁ w h vl (Λ v) t ()
deadStep c ih d k p₁ r₁ w h vl ($ κ) t ()
deadStep c ih d k p₁ r₁ w h vl (v ↑ rv) t ()
deadStep c ih d k p₁ r₁ w h vl (v ↓ cv) t ()

-- left `∀ᶜ` alone, from `∀` over a dead variable into `★` to the same
caseLAllDead : ∀ {Δ} {ν : Env∼ Δ} {A B : Ty (suc Δ)}
    (c : extᵐ ν ⊢ A ∼ B) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} d n {Φs Φt : Corr Δ Δ′}
      {p : Φs ⊢ `∀ A ⊑ ★} {p₁ : dead Φs ⊢ A ⊑ ★} → DeadAt p p₁
  → ∀ {r : Φt ⊢ `∀ B ⊑ ★} {r₁ : dead Φt ⊢ B ⊑ ★} → DeadAt r r₁
  → ∀ w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
  → ∀ {Vl Vr} → Value Vl → Value Vr
  → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n r w δ (Vl ⟨ subst∼ (sL h) (∀ᶜ c) ⟩) Vr
caseLAllDead c ih ≺ n {p = p} {p₁} dp {r} {r₁} dr w h vl vr (t , a) =
  ℰ-value ≺ n r w (vl 《 all 》) vr
    (to (deadV ≺ n dr w)
      (deadStep c ih ≺ n p₁ r₁ w h vl vr t (from (deadV ≺ n dp w) a)))
caseLAllDead c ih ≻ zero dp {r} dr w h vl vr (t , a) =
  ℰ-value ≻ zero r w (vl 《 all 》) vr (to (deadV ≻ zero dr w) tt)
caseLAllDead c ih ≻ (suc k) {p = p} {p₁} dp {r} {r₁} dr w h vl vr
    (t , a) =
  ℰ-value ≻ (suc k) r w (vl 《 all 》) vr
    (to (deadV ≻ (suc k) dr w)
      (deadStep c ih ≻ k p₁ r₁ w h vl vr t
        (from (deadV ≻ (suc k) dp w) a)))
