module proof.LR.CaseBClose where

-- File Charter:
--   * A right `inst` against any left cast, by closing the right's
--     instantiation at `★` first (notes/outer-replay.md).  The right
--     allocates α′ := ★ and runs its instantiation, revealed, to a value
--     P; the source hypothesis then relates the left value to P at the
--     closed source (`closeQ`, from the value-level case 6, `V6`), and
--     the induction hypothesis at the left cast against `c′ [ ★/0 ]ᶜ`
--     finishes (`RightInst.goal`).
--   * `closeQ`: the source with the right's binder closed at `★`; its
--     partner becomes left-only, the leading left-only binders stay.
--   * `V6`: the statement of the value-level case 6, proved in
--     `proof.LR.CaseBV6`.
--   * `irRun`: the right's instantiation, revealed, runs to a value.

open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _≤?_; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≤; n≤1+n;
  m+[n∸m]≡n)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import Data.Nat.Properties using (≰⇒>)

open import Types
open import Consistency
open import Coercion using (⌈_⌉; 〖_,_↑_〗♯; ↑⇝_; renameᵐ⇝)
open import CastTerms using (Term; Value; _⟨_⟩; _⦂∀_[_]; ⇑ᵗᵐ;
  renameᵗᵐ; _⊢_⦂_; ⟨_,_,_⟩; _《_》)
open import Reduction using (StoreChanges; []; _∷_; bind; applyBody;
  _—→[_]_; β-inst)
open import proof.Coercion using (⌈⌉-close-inst; ⌈⌉-↑; ⌈⌉-renameᵐ)
open import proof.LR.Precision
open import proof.LR.World
open import proof.LR.Steps using (_—→^_[_]_; steps→↠; embedᶜˢ; none)
open import proof.LR.Relation
open import proof.LR.Frame using (cast)
open import proof.LR.Positions using (∈→at; at→∈; pair←)
open import proof.LR.Monotone using (GoodI; 𝒱-down)
open import proof.LR.ConvLemma using (PreB; pre-typed)
open import proof.LR.ConvRight using (FreshR; worldR; extR; tagsR;
  okBindR)
open import proof.LR.ConvLemma using (stᴬ)
open import proof.LR.CastLemma using (pairStarᵖ; arrW; arrE; arrTags;
  arrOk; antiR₁⁺; AllocB; CastHyp; CastCase; sL; sR; σR; srcI; goodS;
  freshRS)
open import proof.LR.Expression using (ℰ-anti-≺; ℰ-anti-≻; runs-prefix)
open import proof.LR.FrameProps using (frame-steps)
open import proof.TypeSafety.InstValue using (inst-value; conv-rv♯;
  wrap-inert; wrap-apply; run-⟨⟩)
open import TyStore using (TyStore)
import Data.List as L
open import proof.TypeInTermSubst using (typing-shiftᵗ-bind;
  renameᵗᵐ-preserves-Value)
open import TypeRenaming
  using (rename-occurs; ext-injective; fin-suc-injective)
open import Data.Sum using (inj₁; inj₂)
open import Data.Nat.Properties using (≤-reflexive)
open import Reduction using (↠-refl)
open import CastTerms using (⊢•)
open import proof.LR.CastLemma using (RunB; CastHyp-↑; VarI-≅; renSE;
  agree-refl; νL; νR; ls)
open import proof.LR.CastSubst using (module CastR; Agree; renAfter;
  agree-ren; agree-flip; rns; ren-after; ≅ᶜ-⟨⟩; ≅-sym)
open import proof.TermRename using (toRenameᵗ-∘′)
open import proof.LR.CastLemma using (ren-refl)
open import proof.TypeInTermSubst using (toRename-id-eq; toRename-wk-eq)
open import proof.LR.WorldProps using (⊒-trans; ∘↪-idʳ; steps)
open import proof.LR.InterpProps using (↑ᴵ-trans; ≈ᴵ-sym; 𝒱-resp; ℰ-resp;
  ℰᵍ-≡; Typedᴿ-≡)
open import proof.LR.Expression using (arriveTyped)
open import proof.LR.ConvLemma using (PreB-↑; pre≡; _↑ˢ_)
open import proof.LR.Case6 using (PreB-open; retype)
open import proof.TypeSafety.Preservation using (reveal-zero-typing;
  applyBody-open-zero)
open import proof.LR.SubstLemma using (substᵗ-∘)
open import proof.LR.CastCases using (subst∼-inst)

------------------------------------------------------------------------
-- The source, closed at `★`
------------------------------------------------------------------------

-- a body above a non-variable right type that has its variable is not
-- a variable
nonVarL : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C : Ty Δ} {C′ : Ty Δ′}
  → Φ ⊢ C ⊑ C′ → NonVar C′ → ∀ {Y} → Y ∈ᵗ C′ → NonVar C
nonVarL (X⊑Y x) () y
nonVarL (X⊑★ o) nv ()
nonVarL ★⊑★ nv y = nonvar-star
nonVarL ι⊑ι nv y = nonvar-base
nonVarL (⇒⊑⇒ p q) nv y = nonvar-fun
nonVarL (∀⊑∀ p) nv y = nonvar-all
nonVarL (⇒⊑★ p q) nv y = nonvar-fun
nonVarL ι⊑★ nv y = nonvar-base
nonVarL (∀⊑ a z p) nv y = nonvar-all
nonVarL (∀⊑★ p) nv y = nonvar-all
nonVarL bot-elim nv y = nonvar-all
nonVarL bot⊑★ nv y = nonvar-all

-- the right's binder closed at `★`
closeQ : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C : Ty Δ} {C′ : Ty (suc Δ′)}
  → NonVar C′ → zero ∈ᵗ C′ → Φ ⊢ C ⊑ `∀ C′ → Φ ⊢ C ⊑ C′ [ ★ ]ᵗ
closeQ nv z (∀⊑∀ q′) with ∈→at z
closeQ nv z (∀⊑∀ q′) | π , y =
  ∀⊑ (nonVarL q′ nv z) (at→∈ (pair← q′ ↔-here y)) (pairStarᵖ q′)
closeQ nv z (∀⊑ a z₀ q′) = ∀⊑ a z₀ (closeQ nv z q′)
closeQ nv () bot-elim

------------------------------------------------------------------------
-- The right's instantiation at α′, revealed
------------------------------------------------------------------------

Ir : ∀ {Θ} → Term Θ → Ty (suc Θ) → Term (suc Θ)
Ir V A₀ = ⇑ᵗᵐ V ⦂∀ (bind ★ ▷ᵇ A₀) [ ＇ 0 ] ⟨ 〖 0 , ★ ↑ A₀ 〗♯ ⟩

-- the right's revealed instantiation runs to a value
irRun : ∀ {Θ} {Σ : TyStore Θ} {V : Term Θ} {A₀ : Ty (suc Θ)}
  → NonVar A₀ → zero ∈ᵗ A₀ → Value V → ⟨ Θ , Σ , L.[] ⟩ ⊢ V ⦂ `∀ A₀
  → Σ[ K₀ ∈ ℕ ] Σ[ Θ₂ ∈ TyCtx ] Σ[ χs₀ ∈ StoreChanges (suc Θ) Θ₂ ]
      Σ[ P ∈ Term Θ₂ ] ((Ir V A₀ —→^ K₀ [ χs₀ ] P) × Value P)
irRun {A₀ = A₀} nv z v t
    with inst-value (renameᵗᵐ-preserves-Value wk↪ᵗ v)
           (typing-shiftᵗ-bind {C = ★} t)
           (renameNonVar (extᵗ suc) nv) (rename-occurs (extᵗ suc)
             (ext-injective fin-suc-injective) z) zero
irRun {A₀ = A₀} nv z v t | K₀ , Θ₂ , χs₀ , U , r , vU =
  K₀ , Θ₂ , χs₀ , _ , run-⟨⟩ 〖 0 , ★ ↑ A₀ 〗♯ r ,
  vU 《 wrap-inert (wrap-apply χs₀ (conv-rv♯ zero ★ nv z)) 》

------------------------------------------------------------------------
-- The statement of the value-level case 6
------------------------------------------------------------------------

-- the hypothesis's stage: in `≻` the right's allocation and its run
-- are counted
vst : Dir → ℕ → ℕ → ℕ
vst ≺ K m = m
vst ≻ K m = suc (K + m)

V6 : Dir → Set₁
V6 d = ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {C : Ty Δ} {C′ : Ty (suc Δ′)}
    (nv : NonVar C′) (z′ : zero ∈ᵗ C′) (q : Φ ⊢ C ⊑ `∀ C′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (σ : Δ′ ⇒ˢ storeR w)
  → GoodI δ → (∀ {Z Y} → Φ ∋ Z ↔ Y → FreshR d w (leaf δ Z) (σ Y))
  → PreB w (δr δ) σ (`∀ C′)
  → ∀ {Q V} → Value Q → Value V → Typedᴿ w (substᵗ (δr δ) (`∀ C′)) V
  → ∀ {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂} {P : Term Θ₂}
  → Ir V (substᵗ (extsᵗ σ) C′) —→^ K₀ [ χs₀ ] P → Value P
  → ∀ {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂}
    (st : Steps (pre (worldR w ★)) χs₀ p₂ ρ₂)
  → ∀ {m} → 𝒱 d (vst d K₀ m) q w δ Q V
  → 𝒱 d m (closeQ nv z′ q) (arrW (worldR w ★) st)
      ((δ ↑ᴵ extR w ★) ↑ᴵ arrE (worldR w ★) st) Q P

------------------------------------------------------------------------
-- Runs on the right, to a term that is not yet a value
------------------------------------------------------------------------

-- the left does not move; the right runs to N, where the rest is read
ℰ-runTo : ∀ d {s} {Δ Δ′} {Φ : Corr Δ Δ′} {A A′} (r : Φ ⊢ A ⊑ A′)
    (w : World) {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {K Θ′} {χs : StoreChanges (storeR w) Θ′}
    {N : Term Θ′}
  → Mr —→^ K [ χs ] N
  → (∀ {Δ₁} {p₁ : Prefix Θ′ Δ₁} {ρ} (st : Steps (pre w) χs p₁ ρ) {m}
       → RunB d K m s → ℰ d m r (arrW w st) (δ ↑ᴵ arrE w st) Ml N)
  → ℰ d s r w δ Ml Mr
ℰ-runTo ≺ {s} r w {χs = χs} run H with steps (pre w) χs
ℰ-runTo ≺ {s} r w {χs = χs} run H | Δ₁ , p₁ , ρ , st =
  ℰ-anti-≺ r none (steps→↠ run) st (arrTags w ρ) (arrOk w ρ)
    (H st ≤-refl)
ℰ-runTo ≻ {s} r w {K = K} run H with K ≤? s
ℰ-runTo ≻ {s} r w {K = K} run H | no k≰s =
  inj₁ (runs-prefix run (<⇒≤ (≰⇒> k≰s)))
ℰ-runTo ≻ {s} r w {δ = δ} {Ml} {Mr} {K = K} {χs = χs} run H
    | yes k≤s with steps (pre w) χs
ℰ-runTo ≻ {s} r w {δ = δ} {Ml} {Mr} {K = K} {χs = χs} run H
    | yes k≤s | Δ₁ , p₁ , ρ , st =
  subst (λ m → ℰ ≻ m r w δ Ml Mr) (m+[n∸m]≡n k≤s)
    (ℰ-anti-≻ r ↠-refl run st (arrTags w ρ) (arrOk w ρ)
      (H st (≤-reflexive (m+[n∸m]≡n k≤s))))

-- the hypothesis's stage covers the run's arrival
vstB : ∀ d {K m s n} → RunB d K m s → s ≤ n → AllocB d s n
  → vst d K m ≤ n
vstB ≺ b s≤n up = ≤-trans b s≤n
vstB ≻ b s≤n up = ≤-trans (s≤s b) up

------------------------------------------------------------------------
-- A cast renamed along the identity embedding
------------------------------------------------------------------------

renId : ∀ {Δ Θ} {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ} (ρ : Θ ↪ᵗ Θ)
  → ρ ≡ id↪ᵗ → (s : SubstEnv∼ μ ν σ) → ∀ {A B} (c : μ ⊢ A ∼ B)
  → (M : Term Θ)
  → M ⟨ ⌈ subst∼ (renSE ρ s) c ⌉ ⟩ ≡ M ⟨ ⌈ subst∼ s c ⌉ ⟩
renId {ν = ν} ρ refl s c M =
  trans (≅ᶜ-⟨⟩ M (≅-sym (rns (toRenameᵗ id↪ᵗ) e (ren-after (toRenameᵗ id↪ᵗ)
          e s) c)))
    (ren-refl (subst∼ s c) M)
  where
  e = renameEnv∼-preserves id↪ᵗ ν

-- the composite renaming keeps the store's modes (as `CastHyp-↑`)
eT : ∀ {Θ₀ Θ₁ Θ₂} (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (ν₀ : Env∼ Θ₀)
    (ν₂ : Env∼ Θ₂)
  → (∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
  → ∀ Y → ν₂ ‼ toRenameᵗ (π₂ ∘↪ π₁) Y ≡ ν₀ ‼ Y
eT π₂ π₁ ν₀ ν₂ eν Y =
  trans (cong (ν₂ ‼_) (sym (toRenameᵗ-∘′ π₂ π₁ Y)))
    (trans (eν (toRenameᵗ π₁ Y)) (renameEnv∼-preserves π₁ ν₀ Y))

aT : ∀ {Δ₀ Θ₀ Θ₁ Θ₂} {μ₀ : Env∼ Δ₀} {ν₀ : Env∼ Θ₀} {σ₀ : Δ₀ ⇒ˢ Θ₀}
    (π₂ : Θ₁ ↪ᵗ Θ₂) (π₁ : Θ₀ ↪ᵗ Θ₁) (s : SubstEnv∼ μ₀ ν₀ σ₀)
    (ν₂ : Env∼ Θ₂)
  → (eν : ∀ Y → ν₂ ‼ toRenameᵗ π₂ Y ≡ renameEnv∼ π₁ ν₀ ‼ Y)
  → Agree (λ Y → Y)
      (renAfter {ν′ = ν₂} (toRenameᵗ (π₂ ∘↪ π₁)) (eT π₂ π₁ ν₀ ν₂ eν) s)
      (renAfter {ν′ = ν₂} (toRenameᵗ π₂) eν (renSE π₁ s))
aT {ν₀ = ν₀} π₂ π₁ s ν₂ eν =
  agree-ren {ν₂ = ν₂} {ν₂} (toRenameᵗ π₁) (toRenameᵗ π₂)
    (toRenameᵗ (π₂ ∘↪ π₁))
    (renameEnv∼-preserves π₁ ν₀) eν (eT π₂ π₁ ν₀ ν₂ eν) refl
    (toRenameᵗ-∘′ π₂ π₁) (agree-refl (renSE π₁ s))

------------------------------------------------------------------------
-- The right's `inst` against any left cast
------------------------------------------------------------------------

module RightInst {Δ Δ′} {ν : Env∼ Δ} {ν′ : Env∼ Δ′} {C A : Ty Δ}
    {C₁′ : Ty (suc Δ′)} {B′ : Ty Δ′} (L : ν ⊢ C ∼ A)
    ⦃ Anv′ : NonVar C₁′ ⦄ ⦃ z′ : zero ∈ᵗ C₁′ ⦄
    (c₁′ : instᵐ ν′ ⊢ C₁′ ∼ ⇑ᵗ B′) (B≢★ : B′ ≢ ★)
    (ih : CastCase L (c₁′ [ ★/0 ]ᶜ))
    (d : Dir) (v6 : V6 d) (n : ℕ) {Φs Φt : Corr Δ Δ′}
    (q : Φs ⊢ C ⊑ `∀ C₁′) (r : Φt ⊢ A ⊑ B′) (w : World)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (h : CastHyp Φs Φt d w δ ν ν′)
    (preC : PreB w (δr δ) (σR h) (`∀ C₁′))
    (preA : PreB w (δr δ) (σR h) B′)
    {Vl : Term (ΔL w)} {Vr : Term (storeR w)} (vl : Value Vl)
    (vr : Value Vr) (hyp : 𝒱ᵀ d n q w (srcI h) Vl Vr)
  where

  σ₀ : Δ′ ⇒ˢ storeR w
  σ₀ = σR h

  A₀ : Ty (suc (storeR w))
  A₀ = substᵗ (extsᵗ σ₀) C₁′

  Anv₀ : NonVar A₀
  Anv₀ = substNonVar (extsᵗ σ₀) Anv′

  z₀ : zero ∈ᵗ A₀
  z₀ = subst-∈ᵗ z′ var-∈

  cwI : instᵐ (νR h) ⊢ A₀ ∼ ⇑ᵗ (substᵗ σ₀ B′)
  cwI = subst-right-∼ (substᵗ-shift σ₀ B′)
    (subst∼ (inst-SubstEnv∼ (sR h)) c₁′)

  cl : νL h ⊢ substᵗ (δl δ) C ∼ substᵗ (δl δ) A
  cl = subst∼ (sL h) L

  w₁ : World
  w₁ = worldR w ★

  e₁ : w₁ ⊒ w
  e₁ = extR w ★

  G₀ = ↑ᶜ (cwI [ ★/0 ]ᶜ)

  Mr₁ : Term (suc (storeR w))
  Mr₁ = Ir Vr A₀ ⟨ ⌈ G₀ ⌉ ⟩

  -- the right's instantiation is typed in the store binding α′ to `★`
  typedIr : Typedᴿ w₁ (substᵗ (δr (δ ↑ᴵ e₁)) (C₁′ [ ★ ]ᵗ)) (Ir Vr A₀)
  typedIr = typedᴿ (⇑ᵗ (A₀ [ ★ ]ᵗ))
    (trans (pre≡ PB) (cong (renameᵗ (toRenameᵗ (ιʷ w₁))) eqT))
    (reveal-zero-typing A₀ ★
      (retype (applyBody-open-zero A₀)
        (⊢• (typing-shiftᵗ-bind (pre-typed preC (proj₁ hyp))))))
    where
    PB : PreB w₁ (δr (δ ↑ᴵ e₁)) (σ₀ ↑ˢ e₁) (C₁′ [ ★ ]ᵗ)
    PB = PreB-open (PreB-↑ preC e₁)

    pwS : ∀ X → toRenameᵗ (ρS e₁) X ≡ suc X
    pwS X = trans (toRenameᵗ-∘ id↪ᵗ wk↪ᵗ X)
      (trans (toRename-id-eq _) (toRename-wk-eq X))

    pw : ∀ X → substᵗ (σ₀ ↑ˢ e₁) (singleSubᵗ ★ X)
      ≡ ⇑ᵗ (substᵗ (singleSubᵗ ★) (extsᵗ σ₀ X))
    pw zero = refl
    pw (suc Y) = trans (renameᵗ-cong (σ₀ Y) pwS)
      (cong ⇑ᵗ (sym (shift-openᵗ (σ₀ Y) ★)))

    eqT : substᵗ (σ₀ ↑ˢ e₁) (C₁′ [ ★ ]ᵗ) ≡ ⇑ᵗ (A₀ [ ★ ]ᵗ)
    eqT = trans (substᵗ-∘ (σ₀ ↑ˢ e₁) (singleSubᵗ ★) C₁′)
      (trans (substᵗ-cong C₁′ pw)
        (trans (sym (renameᵗ-subst suc
                       (λ X → substᵗ (singleSubᵗ ★) (extsᵗ σ₀ X)) C₁′))
          (cong ⇑ᵗ (sym (substᵗ-∘ (singleSubᵗ ★) (extsᵗ σ₀) C₁′)))))

  -- at the arrival of the right's run: the induction hypothesis
  module Arr {K₀ Θ₂} {χs₀ : StoreChanges (suc (storeR w)) Θ₂}
      {P : Term Θ₂} (run : Ir Vr A₀ —→^ K₀ [ χs₀ ] P) (vP : Value P)
      {Δ₂} {p₂ : Prefix Θ₂ Δ₂} {ρ₂} (st : Steps (pre w₁) χs₀ p₂ ρ₂)
    where

    a : World
    a = arrW w₁ st

    E : a ⊒ w
    E = ⊒-trans (arrE w₁ st) e₁

    ρ″ : suc (storeR w) ↪ᵗ Θ₂
    ρ″ = embedᶜˢ χs₀

    module CR = CastR (sR h) ρ″

    ρSE : ∀ Y → toRenameᵗ (ρS E) Y ≡ CR.ρC Y
    ρSE Y = trans (toRenameᵗ-∘ ρ″ (id↪ᵗ ∘↪ wk↪ᵗ) Y)
      (cong (toRenameᵗ ρ″)
        (trans (toRenameᵗ-∘ id↪ᵗ wk↪ᵗ Y) (toRename-id-eq _)))

    hσ : ∀ X → CR.σC X ≡ (σ₀ ↑ˢ E) X
    hσ X = trans (CR.σC-eq X)
      (renameᵗ-cong (σ₀ X) (λ Y → sym (ρSE Y)))

    h↑ : CastHyp Φs Φt d a (δ ↑ᴵ E) ν ν′
    h↑ = CastHyp-↑ h E

    module Var {w″} (e″ : w″ ⊒ a) {νL′ : Env∼ (ΔL w″)}
        (eνL : ∀ X → νL′ ‼ toRenameᵗ (ρL e″) X
          ≡ renameEnv∼ (ρL E) (νL h) ‼ X)
        {νR′ : Env∼ (storeR w″)}
        (eν : ∀ Y → νR′ ‼ toRenameᵗ (ρS e″) Y ≡ CR.νC ‼ Y) where

      E′ : w″ ⊒ w
      E′ = ⊒-trans e″ E

      eνL₀ = eT (ρL e″) (ρL E) (νL h) νL′ eνL

      aL = aT (ρL e″) (ρL E) (sL h) νL′ eνL

      ρSeq : ∀ X → toRenameᵗ (ρS e″) (CR.ρC X) ≡ toRenameᵗ (ρS E′) X
      ρSeq X = trans (cong (toRenameᵗ (ρS e″)) (sym (ρSE X)))
        (sym (toRenameᵗ-∘ (ρS e″) (ρS E) X))

      eν₀ : ∀ Y → νR′ ‼ toRenameᵗ (ρS E′) Y ≡ νR h ‼ Y
      eν₀ Y = trans (cong (νR′ ‼_) (sym (ρSeq Y)))
        (trans (eν (CR.ρC Y)) (CR.eC Y))

      aR : Agree (λ Y → Y)
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS E′)) eν₀ (sR h))
        (renAfter {ν′ = νR′} (toRenameᵗ (ρS e″)) eν (CR.envR hσ))
      aR = agree-ren {ν₂ = νR′} {νR′} CR.ρC (toRenameᵗ (ρS e″))
        (toRenameᵗ (ρS E′)) CR.eC eν eν₀ refl ρSeq (CR.envR-old hσ)

      var₂ = VarI-≅ d w″ (≈ᴵ-sym (↑ᴵ-trans (srcI h) e″ E))
        (≈ᴵ-sym (↑ᴵ-trans δ e″ E)) (λ Z → refl) (λ Y → refl) aL aR
        (CastHyp.var h E′ eνL₀ eν₀)

      varF₂ = VarI-≅ d w″ (≈ᴵ-sym (↑ᴵ-trans δ e″ E))
        (≈ᴵ-sym (↑ᴵ-trans (srcI h) e″ E)) (λ Z → refl) (λ Y → refl)
        (agree-flip aL) (agree-flip aR) (CastHyp.varF h E′ eνL₀ eν₀)

    -- the hypotheses at the arrival, the right's casts those of the run
    hA : CastHyp Φs Φt d a (δ ↑ᴵ E) ν ν′
    hA = record h↑
      { νR = CR.νC
      ; sR = CR.envR hσ
      ; var = λ e″ eνL eν → Var.var₂ e″ eνL eν
      ; varF = λ e″ eνL eν → Var.varF₂ e″ eνL eν
      }

    preCa : PreB a (δr (δ ↑ᴵ E)) (σ₀ ↑ˢ E) (C₁′ [ ★ ]ᵗ)
    preCa = PreB-open (PreB-↑ preC E)

    preAa : PreB a (δr (δ ↑ᴵ E)) (σ₀ ↑ˢ E) B′
    preAa = PreB-↑ preA E

    typedP : Typedᴿ a (substᵗ (δr (δ ↑ᴵ E)) (C₁′ [ ★ ]ᵗ)) P
    typedP = Typedᴿ-≡ eqTy
      (arriveTyped w₁ _ {tags = arrTags w₁ ρ₂} typedIr (steps→↠ run) st)
      where
      eqTy : renameᵗ (toRenameᵗ ρ₂) (substᵗ (δr (δ ↑ᴵ e₁)) (C₁′ [ ★ ]ᵗ))
        ≡ substᵗ (δr (δ ↑ᴵ E)) (C₁′ [ ★ ]ᵗ)
      eqTy = trans (renameᵗ-subst (toRenameᵗ ρ₂) _ (C₁′ [ ★ ]ᵗ))
        (substᵗ-cong (C₁′ [ ★ ]ᵗ) (λ Y →
          trans (renameᵗ-comp (toRenameᵗ (ρR e₁)) (toRenameᵗ ρ₂) (δr δ Y))
            (renameᵗ-cong (δr δ Y)
              (λ X → sym (toRenameᵗ-∘ ρ₂ (ρR e₁) X)))))

    -- the source relates the left value to P at the closed source
    hypA : ∀ {m} → 𝒱 d (vst d K₀ m) q w (srcI h) Vl Vr
      → 𝒱 d m (closeQ Anv′ z′ q) a (srcI hA) Vl P
    hypA a₀ = 𝒱-resp d _ (closeQ Anv′ z′ q) a
      (↑ᴵ-trans (srcI h) (arrE w₁ st) e₁)
      (v6 Anv′ z′ q w σ₀ (goodS h) (freshRS h) preC vl vr (proj₁ hyp) run vP
        st a₀)

    atArr : ∀ {m} → 𝒱 d (vst d K₀ m) q w (srcI h) Vl Vr
      → ℰ d m r a ((δ ↑ᴵ e₁) ↑ᴵ arrE w₁ st) (Vl ⟨ ⌈ cl ⌉ ⟩)
          (P ⟨ renameᵐ⇝ ρ″ ⌈ G₀ ⌉ ⟩)
    atArr a₀ =
      ℰ-resp d _ r a (≈ᴵ-sym (↑ᴵ-trans δ (arrE w₁ st) e₁))
        (ℰᵍ-≡ (renId (ρL E) (∘↪-idʳ id↪ᵗ) (sL h) L Vl)
          (trans (CR.castR hσ c₁′ P)
            (cong (λ cc → P ⟨ cc ⟩) (sym (⌈⌉-renameᵐ ρ″ G₀))))
          (ih d _ (closeQ Anv′ z′ q) r a hA preCa preAa vl vP
            (typedP , hypA a₀)))

  -- after the right's allocation
  after : ∀ {s} → s ≤ n → AllocB d s n
    → ℰ d s r w₁ (δ ↑ᴵ e₁) (Vl ⟨ ⌈ cl ⌉ ⟩) Mr₁
  after s≤n up with irRun Anv₀ z₀ vr (pre-typed preC (proj₁ hyp))
  after s≤n up | K₀ , Θ₂ , χs₀ , P , run , vP =
    ℰ-runTo d r w₁ (frame-steps (cast ⌈ G₀ ⌉) run)
      (λ st b → Arr.atArr run vP st
        (𝒱-down d (vstB d b s≤n up) q w (goodS h) (proj₂ hyp)))

  goal : ℰ d n r w δ (Vl ⟨ ⌈ cl ⌉ ⟩)
    (Vr ⟨ ⌈ subst∼ (sR h) ((inst c₁′) B≢★) ⌉ ⟩)
  goal with subst∼-inst (sR h) c₁′ B≢★
  goal | ne , eq =
    subst (λ cc → ℰ d n r w δ (Vl ⟨ ⌈ cl ⌉ ⟩) (Vr ⟨ ⌈ cc ⌉ ⟩)) (sym eq)
      (antiR₁⁺ d r stepR (stᴬ w ★) (tagsR w ★) (okBindR w ★) after)
    where
    stepR : Vr ⟨ ⌈ (inst_ ⦃ Anv₀ ⦄ ⦃ z₀ ⦄ cwI) ne ⌉ ⟩ —→[ bind ★ ] Mr₁
    stepR = β-inst ⦃ Anv = Anv₀ ⦄ ⦃ z∈A = z₀ ⦄ vr ne
      (sym (trans (cong ↑⇝_ (⌈⌉-close-inst cwI)) (⌈⌉-↑ (cwI [ ★/0 ]ᶜ))))
