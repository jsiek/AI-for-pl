module proof.LR.CaseLGen where

-- File Charter:
--   * The cast lemma with the left cast alone (`CastCaseL`) at a left
--     `gen` (case 5; notes/logrel-dgg.md, "The left cast alone"), into a
--     target `∀⊑` (X left-only): the right value does not move.
--     Example: left `(ƛ x) ⟨gen (X! ↦ ？X)⟩`, right `ƛ y`, from
--     `★→★ ⊑ ★→★` to `∀X.X→X ⊑ ★→★`.
--   * At a clause of the target (descriptor `sdesc Xs Ys c`, type T):
--     the left's `β-gen` allocates α := T with α's entry as its tag,
--     `(nothing , seals α Xs Ys c)` (`allocL`, `worldLE`); the reveal of
--     α is `LamOnly` (slack g: 1 for the guarded clause into `★` in
--     `≻`); inside, the induction hypothesis at the body cast c, X read
--     as α (`IH.hyp₂`; the source p weakened by `wk-onlyᵖ`).
--   * `IH.hyp₂`'s base cases at X (`NewVar`): its world casts are
--     `id α`, `？α` and, flipped, `α!`; `★` at the ground α reads α's
--     tag, which is X's leaf, at the same stage.  The old variables by
--     `VarI-ext` at the mode `★∼X` of a `gen` body, from `CastHyp.var`
--     at the body's left environment.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc; _≟_)
open import Data.List using (List; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _∸_; _≤′_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; m≤n+m∸n;
  ≤′⇒≤; ≤⇒≤′)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; inj; _⦂∀_[_];
  ⇑ᵗᵐ; renameᵗᵐ; GenSafe)
import CastTerms as CT
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; subst-left-⇝; rename⇝)
open import proof.Coercion using (⌈⌉-rename; ⌈⌉-subst-left)
open import Reduction using (_—→_; _—→[_]_; β-id; bind; tag-untag; [];
  _∷_)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (embedᶜˢ)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-id)
open import proof.Consistency using (gen-safe; renameGenSafe;
  subst-left-gen-safe)
open import proof.LR.WorldProps using (⊒-trans)
open import proof.LR.InterpProps using (_≈ᴵ_; _≈ˡ_; δl≡; δr≡; leaf≈; ≈ˡ-refl;
  ≈ˡ-sym; ≈ˡ-trans; ↑ᴵ-trans; ℰᵍ-≡; ℰᵍ-map; ℰ-resp; Typedᴿ-≡)
open import proof.LR.Monotone using (GoodI; GoodI-↑; GoodI-extOnlyI;
  good-syn; 𝒱≤-cast; 𝒱-mono; 𝒱-down; entry-down)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; Typedᴿ-mono;
  tickR)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; stay; step)
open import proof.LR.SubstLemma using (to; from; 𝒱-X★; 𝒱-substR; 𝒱-ren;
  RenI; rl≡; rr≡; rleaf)
open import proof.LR.PrecisionSubst using (wk-onlyᴿ; renᵖ; wk-onlyᵖ)
open import proof.LR.ConvLemma using (PreB; PreB-↑; _↑ˢ_; FreshI; fgood;
  fP; fO; forc; FreshP; FreshO; FreshP-↑; FreshO-↑; both; OnlyCl; leafLe;
  ∀-inj;
  storeFreshO; shift-term; shift-ty; embed-var)
open import proof.LR.ConvRight using (FreshR-↑)
open import proof.LR.ConvClose using (oracle-all)
open import proof.LR.ConvMain using (allOnlyG→Cl; Cl→allOnlyG; nv⊑var;
  ⊑ι-closed)
open import proof.LR.ConvLambda using (RevL; revL₀; revL₁; tagsLE;
  okBindLE; worldLE; extLE; module LamOnly)
open import proof.LR.CastSubst using (Agree; aself; ato; afrom; acto;
  acfrom; _≅ᶜ_; ≅ᶜ-⟨⟩; ≅-sym; _⟫_; rns; rq-gen; ren-after; ren-≅; sl-≅;
  ren-sl; ren-ren; irr; renAfter; agree-ren; agree-flip)
open import proof.LR.CastLemma using (VarI; CastRel; CastCaseL; CastHyp;
  sL; sR; σR; νL; νR; srcI; good; goodS; freshP; freshO; freshR; freshPS;
  freshOS; freshRS; starFree; starFreeR; var; varF; VarI-ext; renSE;
  _⟪_⟫; ls; ren≡★; agree-refl; toW; fromW; only→𝒱)
open import proof.LR.CastCases using (ℰ-blameStep)
open import proof.LR.CastCases3 using (StarView; tagged; starView;
  untagBad)
open import proof.LR.CaseLInst using (allocL; LStage; LStage-≤)
open import proof.LR.CaseLAll using (NoGround; ng-b; ng-v; ng-n;
  injOf-none)
open import proof.LR.CaseBInj using (lift⇒; lift∀)
open import proof.LR.CaseBRows using (injTopOf)
open import proof.LR.Case6 using (to-∘∘)
open import proof.LR.Case7 using (𝒱→only; β-gen′)
open import proof.LR.GroundAgree using (Shape; sb; sv; sf; sa; sn;
  shapeOf; shape-cast; injOf-sf; injOf-sa)

------------------------------------------------------------------------
-- The left's `gen`, read through a substitution
------------------------------------------------------------------------

-- a `gen`'s source is not a variable (its body would cast out of one
-- into a type that is neither a variable nor `★`), so no substitution
-- sends it to `★`
genSrc★ : ∀ {Δ Θ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
  → NonVar B → zero ∈ᵗ B → genᵐ ν ⊢ ⇑ᵗ A ∼ B → A ≢ ★
  → (σ : Δ ⇒ˢ Θ) → substᵗ σ A ≡ ★ → ⊥
genSrc★ {A = ★} nv z c ne σ eq = ne refl
genSrc★ {A = ＇ Z} nv z c ne σ eq =
  var-to-nonstar-nonvar-impossible c nv (nonvar-occurs-nonstar nv z)
genSrc★ {A = ‵ ι} nv z c ne σ ()
genSrc★ {A = A₁ ⇒ A₂} nv z c ne σ ()
genSrc★ {A = `∀ A₁} nv z c ne σ ()

-- the left's world cast, when the source is not read as `★`
cwG : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄ {Θ} {μ : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ ν μ σ → genᵐ ν ⊢ ⇑ᵗ A ∼ B → substᵗ σ A ≢ ★
  → μ ⊢ substᵗ σ A ∼ `∀ (substᵗ (extsᵗ σ) B)
cwG {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ {σ = σ} s c ne =
  (gen_ ⦃ substNonVar (extsᵗ σ) Bnv ⦄ ⦃ subst-∈ᵗ zB var-∈ ⦄
    (subst-left-∼ (substᵗ-shift σ A) (subst∼ (gen-SubstEnv∼ s) c))) ne

------------------------------------------------------------------------
-- The right's injection into `★`, from the source to the target
------------------------------------------------------------------------

-- a source and a target below `★` of the same shape predict the same
-- ground
injSame : ∀ d n {Δ Δ′} {Ψ Ψ′ : Corr Δ Δ′} {A B} (p : Ψ ⊢ A ⊑ ★)
    (r : Ψ′ ⊢ B ⊑ ★) → shapeOf A ≡ shapeOf B → ∀ w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Vl Vr}
  → Value Vr → 𝒱 d (tickR d n) p w δ Vl Vr → injOf r Vr
injSame d n {A = A} p r eq w vr a = go (shapeOf A) refl eq
  where
  go : ∀ s → shapeOf A ≡ s → s ≡ _ → injOf r _
  go (sb ι) ea eb = injOf-none r (subst NoGround eb ng-b)
  go (sv X) ea eb = injOf-none r (subst NoGround eb ng-v)
  go sn ea eb = injOf-none r (subst NoGround eb ng-n)
  go sf ea eb =
    injOf-sf r (sym eb) (injTopOf (proj₂ (lift⇒ p ea)) d n w vr a)
  go sa ea eb =
    injOf-sa r (sym eb) (injTopOf (proj₂ (lift∀ p ea)) d n w vr a)

------------------------------------------------------------------------
-- The base cases at the new variable
------------------------------------------------------------------------

-- X left-only on both sides, read as a store variable β whose tag is
-- X's leaf, an entry E: its world casts `id β`, `？β`, `β!`
module NewVar (d : Dir) (w : World) {Δ Δ′} {Ψs Ψt : Corr Δ Δ′}
    {X : TyVar Δ} (os : Ψs ∋ X only) (ot : Ψt ∋ X only)
    {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} (gs : GoodI δs) (gt : GoodI δt)
    {β : TyVar (ΔL w)} {E : Entry (ΔL w) (ΔR w)}
    (eqT : tag w β ≡ (nothing , E))
    (eqs : leaf δs X ≡ syn E) (eqt : leaf δt X ≡ syn E) where

  private
    fromS : ∀ {k V V′} → 𝒱 d k (X⊑★ os) w δs V V′ → entry d k w E V V′
    fromS {k} {V} {V′} a =
      subst (λ l → leafRel d k w l V V′) eqs (from (𝒱-X★ d k os w) a)

    toT : ∀ {k V V′} → entry d k w E V V′ → 𝒱 d k (X⊑★ ot) w δt V V′
    toT {k} {V} {V′} a =
      to (𝒱-X★ d k ot w) (subst (λ l → leafRel d k w l V V′) (sym eqt) a)

    tagE : ∀ {k W V′} → entry d k w E W V′
      → tagRel d k w (tag w β) W V′
    tagE {k} {W} {V′} a =
      subst (λ t → tagRel d k w t W V′) (sym eqT) a

    eTag : ∀ {k W V′} → tagRel d k w (tag w β) W V′
      → entry d k w E W V′
    eTag {k} {W} {V′} a = subst (λ t → tagRel d k w t W V′) eqT a

  -- `id β`: the left's identity step
  newSelf : ∀ k {μ : Env∼ (ΔL w)}
    → CastRel d k (X⊑★ os) (X⊑★ ot) w δs δt
        (λ V → V ⟨ ⌈ id {μ = μ} (＇ β) ⌉ ⟩) (λ V → V)
  newSelf k vl vr a =
    ℰ-steps? d k (X⊑★ ot) w gt (step (β-id vl)) stay vl vr (toT (fromS a))

  -- `β!`: a value, related at `★` through β's tag
  newTo : ∀ k {μ : Env∼ (ΔL w)} (s : μ ⊢ ＇ β ∼★)
    → CastRel d k (X⊑★ os) (★⊑★ {Φ = Ψt}) w δs δt
        (λ V → V ⟨ ⌈ _! ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩)
        (λ V → V)
  newTo k s {Vl} {Vr} vl vr a =
    ℰ-value d k ★⊑★ w (vl 《 inj ⦃ ＇ β ⦄ ⦃ s ⦄ ⦃ nonstar-X ⦄ 》) vr
      (star′ d k (tagE (fromS a)))
    where
    star′ : ∀ d k → tagRel d k w (tag w β) Vl Vr
      → 𝒱 d k (★⊑★ {Φ = Ψt}) w δt
          (Vl ⟨ ⌈ _! ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩) Vr
    star′ ≺ k r = r
    star′ ≻ zero r = tt
    star′ ≻ (suc j) r = r

  -- `？β`: the left's untag at β, or blame at another ground
  untag : ∀ j {μ : Env∼ (ΔL w)} (s : μ ⊢★∼ ＇ β) {Vl Vr}
    → Value Vr → StarView d (suc j) w Vl Vr
    → ℰ d (suc j) (X⊑★ ot) w δt
        (Vl ⟨ ⌈ ？_ ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩) Vr
  untag j s vr (tagged {Hᵍ = ＇ γ} {H∼★ = g} {Hns = nonstar-X} wv a)
      with γ ≟ β
  untag j s vr (tagged {Hᵍ = ＇ γ} {H∼★ = g} {Hns = nonstar-X} wv a)
      | no ne =
    ℰ-blameStep d (suc j) (X⊑★ ot) w (untagBad wv (λ { refl → ne refl }))
  untag j s vr (tagged {Hᵍ = ＇ .β} {H∼★ = g} {Hns = nonstar-X} wv a)
      | yes refl =
    ℰ-steps? d (suc j) (X⊑★ ot) w gt
      (step (tag-untag ⦃ Gᵍ = ＇ β ⦄ ⦃ G∼★ = g ⦄ ⦃ ★∼G = s ⦄
        ⦃ Gns = nonstar-X ⦄ wv))
      stay wv vr (toT (eTag a))
  untag j s vr (tagged {Hᵍ = ‵ ι} wv a) =
    ℰ-blameStep d (suc j) (X⊑★ ot) w (untagBad wv (λ ()))
  untag j s vr (tagged {Hᵍ = ★⇒★} wv a) =
    ℰ-blameStep d (suc j) (X⊑★ ot) w (untagBad wv (λ ()))
  untag j s vr (tagged {Hᵍ = ∀★} wv a) =
    ℰ-blameStep d (suc j) (X⊑★ ot) w (untagBad wv (λ ()))

  newFrom : ∀ k {μ : Env∼ (ΔL w)} (s : μ ⊢★∼ ＇ β)
    → CastRel d k (★⊑★ {Φ = Ψs}) (X⊑★ ot) w δs δt
        (λ V → V ⟨ ⌈ ？_ ⦃ ＇ β ⦄ ⦃ s ⦄ (id (＇ β)) ⦃ nonstar-X ⦄ ⌉ ⟩)
        (λ V → V)
  newFrom zero s vl vr a = ℰ-zero d (X⊑★ ot) w
  newFrom (suc j) s vl vr a =
    untag j s vr (starView d (suc j) w vl (star★ d a))
    where
    star★ : ∀ d′ {V V′} → 𝒱 d′ (suc j) (★⊑★ {Φ = Ψs}) w δs V V′
      → star d′ (suc j) w V V′
    star★ ≺ r = r
    star★ ≻ r = r

------------------------------------------------------------------------
-- Case 5: the left-only clause, with slack g
------------------------------------------------------------------------

module MainGL {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (ih : CastCaseL c)
    (d : Dir) (g n : ℕ) {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′}
    {Φs Φt : Corr Δ Δ′} (p : Φs ⊢ A ⊑ C′) (r₁ : only Φt ⊢ B ⊑ C′)
    (RV : RevL d g both r₁)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
    (h : CastHyp Φs Φt d w δ ν ν′) (preC : PreB w (δr δ) (σR h) C′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (t : Typedᴿ w (substᵗ (δr (srcI h)) C′) Vr)
    (a : 𝒱 d n p w (srcI h) Vl Vr)
    (ne : substᵗ (δl δ) A ≢ ★)
  where

  cg : genᵐ (νL h) ⊢ ⇑ᵗ (substᵗ (δl δ) A) ∼ substᵗ (extsᵗ (δl δ)) B
  cg = subst-left-∼ (substᵗ-shift (δl δ) A) (subst∼ (gen-SubstEnv∼ (sL h)) c)

  safe₀ : GenSafe ⌈ cg ⌉
  safe₀ = gen-safe cg ne (substNonVar (extsᵗ (δl δ)) Bnv) (subst-∈ᵗ zB var-∈)

  cw : νL h ⊢ substᵗ (δl δ) A ∼ `∀ (substᵗ (extsᵗ (δl δ)) B)
  cw = cwG (sL h) c ne

  -- at a clause of the target, at the descriptor `sdesc Xs Ys c₀`
  module Clause {w′} (e : w′ ⊒ w) {n′} (le : n′ ≤′ n)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′)) where

    ρ : ΔL w ↪ᵗ ΔL w′
    ρ = ρL e

    ρv = toRenameᵗ ρ

    ρs : storeR w ↪ᵗ storeR w′
    ρs = ρS e

    T : Ty (ΔL w′)
    T = repL Xs c₀

    δe : Interp Δ Δ′ (ΔL w′) (ΔR w′)
    δe = δ ↑ᴵ e

    Vl′ : Term (ΔL w′)
    Vl′ = renameᵗᵐ ρ Vl

    Vr′ : Term (storeR w′)
    Vr′ = renameᵗᵐ ρs Vr

    -- the left's `β-gen` at T: the body cast renamed into w′
    prsL : ∀ X → renameEnv∼ ρ (νL h) ‼ ρv X ≡ νL h ‼ X
    prsL = renameEnv∼-preserves ρ (νL h)

    eg : ∀ X → genᵐ (renameEnv∼ ρ (νL h)) ‼ extᵗ ρv X ≡ genᵐ (νL h) ‼ X
    eg = genᵐ-rename ρv prsL

    Bt : Ty (suc (ΔL w′))
    Bt = renameᵗ (extᵗ ρv) (substᵗ (extsᵗ (δl δ)) B)

    eBg : substᵗ (extsᵗ (δl δe)) B ≡ Bt
    eBg = sym (∀-inj (renameᵗ-subst ρv (δl δ) (`∀ B)))

    eSh : renameᵗ (extᵗ ρv) (⇑ᵗ (substᵗ (δl δ) A))
      ≡ ⇑ᵗ (renameᵗ ρv (substᵗ (δl δ) A))
    eSh = renameᵗ-shift ρv (substᵗ (δl δ) A)

    cgρ : genᵐ (renameEnv∼ ρ (νL h))
      ⊢ ⇑ᵗ (renameᵗ ρv (substᵗ (δl δ) A)) ∼ Bt
    cgρ = subst-left-∼ eSh (rename∼ (extᵗ ρv) eg cg)

    -- the renamed `gen`'s body is `⌈ cgρ ⌉`
    cgρ≡ : subst-left-⇝ eSh (rename⇝ (extᵗ ρv) eg ⌈ cg ⌉) ≡ ⌈ cgρ ⌉
    cgρ≡ = trans (cong (subst-left-⇝ eSh) (⌈⌉-rename _ _ eg cg))
      (sym (⌈⌉-subst-left eSh (rename∼ (extᵗ ρv) eg cg)))

    Ml₁ : Term (suc (ΔL w′))
    Ml₁ = ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩

    stepL : renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]
      —→[ bind T ] Ml₁
    stepL =
      subst₂ (λ X c₀ → renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ X [ T ] —→[ bind T ]
                         ⇑ᵗᵐ Vl′ ⟨ c₀ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ Bt 〗♯ ⟩)
        (sym eBg) cgρ≡
        (β-gen′ (renameᵗᵐ-preserves-Value ρ vl)
          (subst-left-gen-safe eSh (renameGenSafe (extᵗ ρv) eg safe₀)))

    -- α's tag is its entry: the clause's descriptor sealed by α
    ρ₁ : ΔL w′ ↪ᵗ suc (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    E₁ : Entry (suc (ΔL w′)) (ΔR w′)
    E₁ = seals zero (map (renameVar ρ₁) Xs) (map (renameWrap id↪ᵗ) Ys)
      (renameDesc ρ₁ id↪ᵗ c₀)

    tg : Tag (suc (ΔL w′)) (ΔR w′)
    tg = nothing , E₁

    -- the target's leaves are closed under conversions
    fδ : FreshI Φt d (n′ ∸ g) both w′ δe (σR h ↑ˢ e)
    fgood fδ = GoodI-↑ {δ = δ} (good h) e
    fP fδ {Z} x = FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)
    fO fδ {Z} o = FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o)
    forc fδ = oracle-all d (n′ ∸ g)

    module L = LamOnly d g {N = n′ ∸ g} ≤-refl (leafLe g le) r₁ RV w′
      {δ = δe} {σ = σR h ↑ˢ e} fδ Xs Ys c₀ tg

    w₁ = L.w₁
    e₁ = L.e₁

    -- the body's interpretation, X read as α, and its source
    δ′ δS′ : Interp (suc Δ) Δ′ (ΔL w₁) (ΔR w₁)
    δ′ = interp (extsᵗ (δl δe)) (δr L.δβ) (leaf L.δβ)
    δS′ = extOnlyI (＇ zero) L.Ls ((srcI h ↑ᴵ e) ↑ᴵ e₁)

    δ′≈ : δ′ ≈ᴵ L.δβ
    δl≡ δ′≈ zero = refl
    δl≡ δ′≈ (suc X) = sym (shift-ty T (δl δe X))
    δr≡ δ′≈ Y = refl
    leaf≈ δ′≈ X = ≈ˡ-refl

    gt′ : GoodI δ′
    gt′ = GoodI-extOnlyI {T = ＇ zero} {δ = δe ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = δe} (GoodI-↑ {δ = δ} (good h) e) e₁)

    gs′ : GoodI δS′
    gs′ = GoodI-extOnlyI {T = ＇ zero} {δ = (srcI h ↑ᴵ e) ↑ᴵ e₁} good-syn
      (GoodI-↑ {δ = srcI h ↑ᴵ e} (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)

    sL₂ : SubstEnv∼ (genᵐ ν) (genᵐ (renameEnv∼ ρ (νL h))) (δl δ′)
    sL₂ = gen-SubstEnv∼ (renSE ρ (sL h))

    sR₂ = renSE (ρS e₁) (renSE ρs (sR h))

    νe : Env∼ (storeR w′)
    νe = renameEnv∼ ρs (νR h)

    -- an old variable's left type, after α
    shL : ∀ Z → renameᵗ (toRenameᵗ (ρL e₁)) (δl δe Z) ≡ δl δ′ (suc Z)
    shL Z = shift-ty T (δl δe Z)

    module Var {w‴} (e‴ : w‴ ⊒ w₁) {νL′ : Env∼ (ΔL w‴)}
        (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e‴) X
          ≡ genᵐ (renameEnv∼ ρ (νL h)) ‼ X)
        {νR′ : Env∼ (storeR w‴)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e‴) Y
          ≡ renameEnv∼ (ρS e₁) νe ‼ Y) where

      e₃ : w‴ ⊒ w′
      e₃ = ⊒-trans e‴ e₁

      E′ : w‴ ⊒ w
      E′ = ⊒-trans e₃ e

      δ₂t δ₂s : Interp (suc Δ) Δ′ (ΔL w‴) (ΔR w‴)
      δ₂t = δ′ ↑ᴵ e‴
      δ₂s = (δ′ ⟪ leaf δS′ ⟫) ↑ᴵ e‴

      lv : ∀ Z → leaf (δ ↑ᴵ E′) Z ≈ˡ leaf δ₂t (suc Z)
      lv Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans δe e‴ e₁) Z)
        (leaf≈ (↑ᴵ-trans δ e₃ e) Z))

      lvs : ∀ Z → leaf (srcI h ↑ᴵ E′) Z ≈ˡ leaf δ₂s (suc Z)
      lvs Z = ≈ˡ-sym (≈ˡ-trans (leaf≈ (↑ᴵ-trans (srcI h ↑ᴵ e) e‴ e₁) Z)
        (leaf≈ (↑ᴵ-trans (srcI h) e₃ e) Z))

      -- the left's old variables: the `gen` body's environment has the
      -- cast's, shifted past α
      π₁ : ΔL w ⇒ʳ suc (ΔL w′)
      π₁ X = suc (ρv X)

      e₁′ : ∀ X → genᵐ (renameEnv∼ ρ (νL h)) ‼ π₁ X ≡ νL h ‼ X
      e₁′ = prsL

      sh : ∀ {A′ B′} (c₁ : νL h ⊢ A′ ∼ B′)
        → rename∼ {μ = renameEnv∼ ρ (νL h)}
            {genᵐ (renameEnv∼ ρ (νL h))} suc (λ Y → refl)
            (rename∼ {μ = νL h} {renameEnv∼ ρ (νL h)} ρv prsL c₁)
          ≅ᶜ rename∼ {μ = νL h} {genᵐ (renameEnv∼ ρ (νL h))} π₁ e₁′ c₁
      sh c₁ = ren-ren prsL (λ Y → refl) e₁′ (λ X → refl) c₁

      a₀ : Agree suc
        (renAfter {ν′ = genᵐ (renameEnv∼ ρ (νL h))} π₁ e₁′ (sL h)) sL₂
      aself a₀ X = sh (SubstEnv∼.self (sL h) X)
      ato a₀ X q q′ = sh (SubstEnv∼.to-★ (sL h) X q)
        ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.to-★ (sL h) X) q q′)
      afrom a₀ X q q′ = sh (SubstEnv∼.from-★ (sL h) X q)
        ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.from-★ (sL h) X) q q′)
      acto a₀ X q q′ = sh (SubstEnv∼.cross-to-★ (sL h) X q)
        ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-to-★ (sL h) X) q q′)
      acfrom a₀ X q q′ = sh (SubstEnv∼.cross-from-★ (sL h) X q)
        ⟫ ren-≅ e₁′ e₁′ (irr (SubstEnv∼.cross-from-★ (sL h) X) q q′)

      pwL : ∀ X → toRenameᵗ (ρL e‴) (π₁ X) ≡ toRenameᵗ (ρL E′) X
      pwL X = trans (cong (toRenameᵗ (ρL e‴)) (sym (embed-var T (ρv X))))
        (to-∘∘ (ρL e‴) (ρL e₁) ρ X)

      -- the old variables keep their modes in νL′
      eνL′ : ∀ X → νL′ ‼ toRenameᵗ (ρL E′) X ≡ νL h ‼ X
      eνL′ X = trans (cong (νL′ ‼_) (sym (pwL X)))
        (trans (eνL (π₁ X)) (e₁′ X))

      sL‴ = renAfter {ν′ = νL′} (toRenameᵗ (ρL e‴)) eνL sL₂

      aL : Agree suc
        (renAfter {ν′ = νL′} (toRenameᵗ (ρL E′)) eνL′ (sL h)) sL‴
      aL = agree-ren {ν₂ = νL′} {νL′} π₁ (toRenameᵗ (ρL e‴))
        (toRenameᵗ (ρL E′)) e₁′ eνL eνL′ refl pwL a₀

      -- the right's old variables
      prs = renameEnv∼-preserves ρs (νR h)

      π₃ : storeR w ⇒ʳ storeR w₁
      π₃ X = toRenameᵗ (ρS e₁) (toRenameᵗ ρs X)

      e₃′ : ∀ X → renameEnv∼ (ρS e₁) νe ‼ π₃ X ≡ νR h ‼ X
      e₃′ X = trans (renameEnv∼-preserves (ρS e₁) νe (toRenameᵗ ρs X))
        (prs X)

      a₁ : Agree (λ Y → Y) (renAfter {ν′ = renameEnv∼ (ρS e₁) νe} π₃ e₃′
             (sR h)) sR₂
      a₁ = agree-ren {ν₂ = renameEnv∼ (ρS e₁) νe}
        {renameEnv∼ (ρS e₁) νe} (toRenameᵗ ρs) (toRenameᵗ (ρS e₁)) π₃
        prs (renameEnv∼-preserves (ρS e₁) νe) e₃′ refl (λ X → refl)
        (agree-refl (renSE ρs (sR h)))

      pw₂ : ∀ X → toRenameᵗ (ρS e‴) (π₃ X) ≡ toRenameᵗ (ρS E′) X
      pw₂ = to-∘∘ (ρS e‴) (ρS e₁) ρs

      eν′ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν′ Y = trans (cong (νR′ ‼_) (sym (pw₂ Y)))
        (trans (eν (π₃ Y)) (e₃′ Y))

      aR : Agree (λ Y → Y)
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν′ (sR h))
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
      aR = agree-ren {ν₂ = νR′} {νR′} π₃ (toRenameᵗ (ρS e‴))
        (toRenameᵗ (ρS E′)) e₃′ eν eν′ refl pw₂ a₁

      -- X: the store variable α, its tag its leaf
      gt₂ : GoodI δ₂t
      gt₂ = GoodI-↑ {δ = δ′} gt′ e‴

      gs₂ : GoodI δ₂s
      gs₂ = GoodI-↑ {δ = δS′} gs′ e‴

      module N = NewVar d w‴ (only-here {Φ = Φs}) (only-here {Φ = Φt})
        {δs = δ₂s} {δt = δ₂t} gs₂ gt₂ {β = toRenameᵗ (ρL e‴) zero}
        (tags≡ e‴ zero) refl refl
      module NF = NewVar d w‴ (only-here {Φ = Φt}) (only-here {Φ = Φs})
        {δs = δ₂t} {δt = δ₂s} gt₂ gs₂ {β = toRenameᵗ (ρL e‴) zero}
        (tags≡ e‴ zero) refl refl

      var₂ : VarI (only Φs) (only Φt) d w‴ δ₂s δ₂t sL‴
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂)
      var₂ = VarI-ext d w‴ lvs lv aL aR (CastHyp.var h E′ eνL′ eν′)
        (λ k → N.newSelf k) (λ k → λ { refl () })
        (λ { k refl from★-dynamic → N.newFrom k _ })

      varF₂ : VarI (only Φt) (only Φs) d w‴ δ₂t δ₂s
        (flip-SubstEnv∼ sL‴)
        (flip-SubstEnv∼
          (renAfter {ν′ = νR′} (toRenameᵗ (ρS e‴)) eν sR₂))
      varF₂ = VarI-ext d w‴ lv lvs (agree-flip aL) (agree-flip aR)
        (CastHyp.varF h E′ eνL′ eν′) (λ k → NF.newSelf k)
        (λ { k refl to★-dynamic → NF.newTo k _ })
        (λ k → λ { refl () })

    hyp₂ : CastHyp (only Φs) (only Φt) d w₁ δ′ (genᵐ ν) ν′
    hyp₂ = record
      { sL = sL₂
      ; σR = (σR h ↑ˢ e) ↑ˢ e₁
      ; sR = sR₂
      ; ls = leaf δS′
      ; good = gt′
      ; goodS = gs′
      ; freshP = λ
          { (↔-only {X = Z} {Y = Y′} x) →
              subst (λ U → FreshP d both w₁ (leaf δ′ (suc Z)) U
                       (((σR h ↑ˢ e) ↑ˢ e₁) Y′)) (shL Z)
              (FreshP-↑ {d = d} e₁ {L = leaf δe Z} {rk = both}
                (FreshP-↑ {d = d} e {L = leaf δ Z} {rk = both} (freshP h x)))
          }
      ; freshO = λ
          { only-here → storeFreshO {d = d} {w = w₁} {L = L.Ls} good-syn
              {γ = zero}
          ; (only-only {X = Z} o) →
              subst (FreshO d w₁ (leaf δ′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf δe Z}
                (FreshO-↑ {d = d} e {L = leaf δ Z} (freshO h o))) }
      ; freshR = λ
          { (↔-only {X = Z} x) → FreshR-↑ {d = d} e₁ {L = leaf δe Z}
              (FreshR-↑ {d = d} e {L = leaf δ Z} (freshR h x)) }
      ; freshPS = λ
          { (↔-only {X = Z} {Y = Y′} x) →
              subst (λ U → FreshP d both w₁ (leaf δS′ (suc Z)) U
                       (((σR h ↑ˢ e) ↑ˢ e₁) Y′)) (shL Z)
              (FreshP-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z} {rk = both}
                (FreshP-↑ {d = d} e {L = ls h Z} {rk = both}
                  (freshPS h x))) }
      ; freshOS = λ
          { only-here → storeFreshO {d = d} {w = w₁} {L = L.Ls} good-syn
              {γ = zero}
          ; (only-only {X = Z} o) →
              subst (FreshO d w₁ (leaf δS′ (suc Z))) (shL Z)
              (FreshO-↑ {d = d} e₁ {L = leaf (srcI h ↑ᴵ e) Z}
                (FreshO-↑ {d = d} e {L = ls h Z} (freshOS h o))) }
      ; freshRS = λ
          { (↔-only {X = Z} x) → FreshR-↑ {d = d} e₁
              {L = leaf (srcI h ↑ᴵ e) Z}
              (FreshR-↑ {d = d} e {L = ls h Z} (freshRS h x)) }
      ; starFree = λ
          { zero ne′ ()
          ; (suc Z) ne′ eq → starFree h Z ne′ (ren≡★ ρv (ren≡★ suc eq)) }
      ; starFreeR = λ Y ne′ eq → starFreeR h Y ne′
          (ren≡★ (toRenameᵗ ρs) (ren≡★ (toRenameᵗ (ρS e₁)) eq))
      ; var = λ e‴ eνL eν → Var.var₂ e‴ eνL eν
      ; varF = λ e‴ eνL eν → Var.varF₂ e‴ eνL eν
      }

    preC₂ : PreB w₁ (δr δ′) (σR hyp₂) C′
    preC₂ = PreB-↑ (PreB-↑ preC e) e₁

    -- the body cast, read through the hypotheses
    castL₂ : ∀ (Q : Term (ΔL w₁))
      → Q ⟨ ⌈ subst∼ (sL hyp₂) c ⌉ ⟩ ≡ Q ⟨ ⌈ cgρ ⌉ ⟩
    castL₂ Q =
      ≅ᶜ-⟨⟩ Q
        (≅-sym (rns (extᵗ ρv) eg (rq-gen (ren-after ρv prsL (sL h))) c)
        ⟫ ≅-sym (sl-≅ (renameᵗ-shift ρv (substᵗ (δl δ) A)) _
          ⟫ ren-sl (extᵗ ρv) eg (substᵗ-shift (δl δ) A)
              (subst∼ (gen-SubstEnv∼ (sL h)) c)))

    -- the source, weakened past X, at the body's source
    renI : RenI (wk-onlyᴿ {Ψ = Φs}) ((srcI h ↑ᴵ e) ↑ᴵ e₁) (srcI hyp₂)
    rl≡ renI X = shL X
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    p₁ : only Φs ⊢ ⇑ᵗ A ⊑ C′
    p₁ = wk-onlyᵖ p

    srcH : ∀ {s} → s ≤ n → 𝒱 d s p₁ w₁ (srcI hyp₂) (⇑ᵗᵐ Vl′) Vr′
    srcH {s} s≤ =
      to (𝒱-substR d s (renameᵗ-id C′) (renᵖ wk-onlyᴿ p) w₁)
        (to (𝒱-ren d s (wk-onlyᴿ {Ψ = Φs}) p w₁ renI)
          (subst₂ (𝒱 d s p w₁ ((srcI h ↑ᴵ e) ↑ᴵ e₁)) (shift-term T Vl′)
            (renameᵗᵐ-id Vr′)
            (𝒱-down d s≤ p w₁
              (GoodI-↑ {δ = srcI h ↑ᴵ e}
                (GoodI-↑ {δ = srcI h} (goodS h) e) e₁)
              (𝒱-mono d n p e₁ (GoodI-↑ {δ = srcI h} (goodS h) e)
                (𝒱-mono d n p e (goodS h) a)))))

    typed₁ : Typedᴿ w₁ (substᵗ (δr (srcI hyp₂)) C′) Vr′
    typed₁ = subst (Typedᴿ w₁ _) (renameᵗᵐ-id Vr′)
      (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e₁)) (δr δe) C′)
        (Typedᴿ-mono e₁
          (Typedᴿ-≡ (renameᵗ-subst (toRenameᵗ (ρR e)) (δr δ) C′)
            (Typedᴿ-mono e t))))

    vl₁ : Value (⇑ᵗᵐ Vl′)
    vl₁ = renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl)

    vr₁ : Value Vr′
    vr₁ = renameᵗᵐ-preserves-Value ρs vr

    -- the body, by the induction hypothesis
    inner : ∀ {s} → s ≤ n → ℰ d s r₁ w₁ L.δβ (⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩) Vr′
    inner {s} s≤ =
      ℰ-resp d s r₁ w₁ δ′≈
        (ℰᵍ-≡ (castL₂ (⇑ᵗᵐ Vl′)) refl
          (ih d s p₁ r₁ w₁ hyp₂ preC₂ vl₁ vr₁ (typed₁ , srcH s≤)))

    out : ℰ d n′ r₁ w′ (extOnlyI T L.Lt δe)
      (renameᵗᵐ ρ (Vl ⟨ ⌈ cw ⌉ ⟩) ⦂∀ substᵗ (extsᵗ (δl δe)) B [ T ]) Vr′
    out = allocL d r₁ stepL (tagsLE w′ tg) (okBindLE w′ T tg)
      (λ {s} ls₀ →
        ℰᵍ-≡ (cong (λ X → ⇑ᵗᵐ Vl′ ⟨ ⌈ cgρ ⌉ ⟩ ⟨ 〖 zero , ⇑ᵗ T ↑ X 〗♯ ⟩) eBg)
          refl
          (L.lamOnly (≤-trans (LStage-≤ d ls₀) (m≤n+m∸n n′ g))
            (inner (≤-trans (LStage-≤ d ls₀) (≤′⇒≤ le)))))

  goal : OnlyCl d g n r₁ w δ (Vl ⟨ ⌈ cw ⌉ ⟩) Vr
  goal e le (sdesc Xs Ys c₀) oc =
    ℰᵍ-map d _ _
      (λ l w″ e′ V V′ a′ → 𝒱≤-cast d l (≤′-trans l le) r₁ w″ a′)
      (Clause.out e le Xs Ys c₀)

-- the left's `gen` cast at a value is a value
genValueL : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄ {Θ} {μ : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ ν μ σ) (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (ne : substᵗ σ A ≢ ★)
    {V : Term Θ} → Value V → Value (V ⟨ ⌈ cwG s c ne ⌉ ⟩)
genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ {σ = σ} s c ne v =
  v 《 CT.genᵥ ⦃ Bnv = substNonVar (extsᵗ σ) Bnv ⦄
         ⦃ z∈B = subst-∈ᵗ zB var-∈ ⦄ ne
         (gen-safe _ ne (substNonVar (extsᵗ σ) Bnv) (subst-∈ᵗ zB var-∈)) 》

-- a `gen` keeps the shape
shapeG : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → shapeOf A ≡ shapeOf (`∀ B)
shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ =
  shape-cast ((gen_ ⦃ Bnv ⦄ ⦃ zB ⦄ c) A≢★) A≢★ (λ ())

-- by the right type: into `★` the source's injection carries over, and
-- in `≻` the clause is the guarded one, read with slack 1
caseLGenNo : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (p : Φs ⊢ A ⊑ C′) (b : NonVar B) (z : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → (ne : substᵗ (δl δ) A ≢ ★)
  → ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ cwG (sL h) c ne ⌉ ⟩) Vr
caseLGenNo ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih {C′ = ★} ≺ n p b z r₁ w h pC vl vr
    (t , a) ne =
  ℰ-value ≺ n (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl) vr
    (injSame ≺ n p (∀⊑ b z r₁) (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★) w vr a ,
     MainGL.goal ⦃ Bnv ⦄ ⦃ zB ⦄ c ih ≺ 0 n p r₁ (revL₀ ≺ both r₁) w h pC
       vl vr t a ne)
caseLGenNo ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih {C′ = ★} ≻ zero p b z r₁ w h pC vl vr
    hyp ne =
  ℰ-value ≻ zero (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl)
    vr tt
caseLGenNo ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih {C′ = ★} ≻ (suc k) p b z r₁ w h pC
    {Vl} {Vr} vl vr (t , a) ne =
  ℰ-value ≻ (suc k) (∀⊑ b z r₁) w
    (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl) vr
    (injSame ≻ k p (∀⊑ b z r₁) (shapeG ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★) w vr a ,
     Cl→allOnlyG b z r₁ k w
       {Vl = Vl ⟨ ⌈ cwG ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne ⌉ ⟩}
       {Vr = Vr}
       (MainGL.goal ⦃ Bnv ⦄ ⦃ zB ⦄ c ih ≻ 1 (suc k) p r₁ (revL₁ both b r₁)
         w h pC vl vr t a ne))
caseLGenNo c A≢★ ih {C′ = ＇ Y} d n p b z r₁ w h pC vl vr hyp ne =
  ⊥-elim (nv⊑var r₁ b)
caseLGenNo c A≢★ ih {C′ = ‵ ι} d n p b z r₁ w h pC vl vr hyp ne =
  ⊥-elim (⊑ι-closed r₁ z)
caseLGenNo ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih {C′ = C₁ ⇒ C₂} d n p b z r₁ w h pC vl
    vr (t , a) ne =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl) vr
    (only→𝒱 d n b z r₁ (λ ()) w
      (MainGL.goal ⦃ Bnv ⦄ ⦃ zB ⦄ c ih d 0 n p r₁ (revL₀ d both r₁) w h pC
        vl vr t a ne))
caseLGenNo ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih {C′ = `∀ C₁} d n p b z r₁ w h pC vl
    vr (t , a) ne =
  ℰ-value d n (∀⊑ b z r₁) w (genValueL ⦃ Bnv ⦄ ⦃ zB ⦄ (sL h) c ne vl) vr
    (only→𝒱 d n b z r₁ (λ ()) w
      (MainGL.goal ⦃ Bnv ⦄ ⦃ zB ⦄ c ih d 0 n p r₁ (revL₀ d both r₁) w h pC
        vl vr t a ne))

-- case 5: a left `gen` alone, into a target `∀⊑` (X left-only)
caseLGen : ∀ {Δ} {ν : Env∼ Δ} {A : Ty Δ} {B : Ty (suc Δ)}
    ⦃ Bnv : NonVar B ⦄ ⦃ zB : zero ∈ᵗ B ⦄
    (c : genᵐ ν ⊢ ⇑ᵗ A ∼ B) (A≢★ : A ≢ ★) → CastCaseL c
  → ∀ {Δ′} {ν′ : Env∼ Δ′} {C′ : Ty Δ′} d n {Φs Φt : Corr Δ Δ′}
      (p : Φs ⊢ A ⊑ C′) (b : NonVar B) (z : zero ∈ᵗ B)
      (r₁ : only Φt ⊢ B ⊑ C′) w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)}
      (h : CastHyp Φs Φt d w δ ν ν′)
  → PreB w (δr δ) (σR h) C′
  → ∀ {Vl Vr} → Value Vl → Value Vr → 𝒱ᵀ d n p w (srcI h) Vl Vr
  → ℰ d n (∀⊑ b z r₁) w δ (Vl ⟨ ⌈ subst∼ (sL h) ((gen c) A≢★) ⌉ ⟩) Vr
caseLGen {A = A} c A≢★ ih d n p b z r₁ w {δ} h pC vl vr hyp
    with substᵗ (δl δ) A ≟Ty ★
caseLGen {A = A} ⦃ Bnv ⦄ ⦃ zB ⦄ c A≢★ ih d n p b z r₁ w {δ} h pC vl vr
    hyp | yes eq = ⊥-elim (genSrc★ Bnv zB c A≢★ (δl δ) eq)
caseLGen {A = A} c A≢★ ih d n p b z r₁ w {δ} h pC vl vr hyp | no ne =
  caseLGenNo c A≢★ ih d n p b z r₁ w h pC vl vr hyp ne
