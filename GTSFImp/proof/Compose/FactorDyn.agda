{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Compose.FactorDyn (res : Resizing) where

-- File Charter:
--   * The composite with the middle copied from the left, over any
--     precision context of the reflexive correspondence whose entries
--     are not rooted at a left-only `∀` (notes/merged-relation.md,
--     Sections 14, 19 and 21).
--   * The copy of an entry `x : A ⊑ A′` is the left value upcast along
--     the entry's own derivation (`proof.Compose.Upcast`), by its root:
--       `★⊑★`, `ι⊑ι`, `X⊑Y`        the value itself;
--       `⇒⊑⇒`, `∀⊑∀`, `ι⊑★`, `∀★⊑★` the value cast by the upcast, whose
--                                  head is `↦`, `∀ᶜ` or an injection
--                                  of a ground;
--       `⇒⊑★`, `∀⊑★`              cast into the ground `★⇒★` or `∀★`,
--                                  then injected;
--       `bot-elim`, `bot⊑★`       vacuous: no value has type `∀X.X`.
--     E.g. `x : ℕ⇒ℕ ⊑ ★` with the left value F: the middle holds
--     `F ⟨ ？ℕ ↦ ℕ! ⟩ ⟨ (★⇒★)! ⟩`.
--   * A left-only `∀` root (`x : ∀X. X⇒X ⊑ ★⇒★`) is excluded
--     (`NotOnlyRoot`): its upcast `inst c` allocates before it is a
--     value, and a copy that instantiates at each use is not related
--     (notes/merged-relation.md, Section 21, the counterexample).
--   * Each copy is related to the left value by reflexivity
--     (`fundamentalRT`, `valInv∀`), then once per cast by the general
--     right cast alone (`proof.LR.CompatCastR`, `castAtR`) and value
--     inversion (`oneCast`, `twoCasts`).
--   * `forward₃`, `backward₃`: as `forward₂`, `backward₂` over such
--     contexts.

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; ∃-syntax; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Types
open import TyStore using (TyStore)
open import Consistency using (_↪ᵗ_; _⊢_∼_; id; _↦_; ∀ᶜ_; _!; idᶜ;
  renameᵐᶜ; toRenameᵗ; subst-right-∼)
open import proof.LR.EagerCast using (Eager; e-id; e-↦; e-∀; e-!;
  eager-subst-right)
open import proof.LR.CompatCastR using (castAtR)
open import CastTerms using (Term; Subst; Value; blame; `_; _⟨_⟩;
  ⟨_,_,_⟩; _⊢_⦂_; ⊢⟨⟩; _《_》; Inert)
open import Reduction using (StoreChanges; _—↠[_]_)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value;
  renameᵗ-pointwise-id)
open import proof.TypeSafety.Progress using (no-bot-value)
open import proof.LR.Precision
open import proof.LR.CastPrecision using (PrecCtx; PrecEntry; ⟪_,_,_⟫;
  leftTy; precTy; _∋ᵖ_⦂_; Zᵖ; Sᵖ; _∣_⊢_⊑_⦂_⊑_∶_)
open import proof.LR.World using (World; ΔL; ΔR; storeR)
open import proof.LR.Relation using (≺; ≻; Dir; Interp; δr; 𝒱; 𝒱ᵀ;
  Typedᴿ)
open import proof.LR.Semantic using (FundI; close; rightCtx)
import proof.LR.Semantic as LS
open import proof.LR.CompatBase using (goodF; closeTypedΣ)
open import proof.LR.ConvRT using (BoundI; ΣB)
open import proof.LR.FundamentalRT using (Eagerᵗ; fundamentalRT; runRT)
open import Resizing hiding (Resizing)
import ParamWorld as PW
open import proof.Param.Compat res using (Paired; ρᴺ)
import proof.Param.Compat res as PC
open import proof.Compose.Adequacy res using (ArrivesG)
open import proof.Compose.Open res using (open-forward; open-backward)
open import proof.Compose.ValInv using (valInv∀)
open import proof.Compose.Upcast using (UpEnv; upEnv; up; upG; eagerUp;
  eagerUpG; ⌊_⌋)

open Inert

------------------------------------------------------------------------
-- The reflexive correspondence
------------------------------------------------------------------------

diag-no-only : ∀ {Δ} {X : TyVar Δ} → diag Δ ∋ X only → ⊥
diag-no-only {Δ = suc Δ} (only-pair o) = diag-no-only o

diag-↔ : ∀ {Δ} {X Y : TyVar Δ} → diag Δ ∋ X ↔ Y → Y ≡ X
diag-↔ ↔-here = refl
diag-↔ (↔-pair x) = cong fsuc (diag-↔ x)

diagUp : ∀ {Δ} → UpEnv (diag Δ) (idᶜ {Δ})
diagUp = upEnv (λ o → ⊥-elim (diag-no-only o))

embed-diag : ∀ {Δ} (X : TyVar Δ) → embed (diag Δ) X ≡ X
embed-diag {suc Δ} fzero = refl
embed-diag {suc Δ} (fsuc X) = cong fsuc (embed-diag X)

⌊diag⌋ : ∀ {Δ} (B : Ty Δ) → ⌊ diag Δ ⌋ B ≡ B
⌊diag⌋ B = renameᵗ-pointwise-id (embed (diag _)) B embed-diag

-- the upcast of a derivation of the reflexive correspondence
upD : ∀ {Δ} {A A′ : Ty Δ} → diag Δ ⊢ A ⊑ A′ → idᶜ ⊢ A ∼ A′
upD {A′ = A′} r = subst-right-∼ (⌊diag⌋ A′) (up diagUp r)

eagerUpD : ∀ {Δ} {A A′ : Ty Δ} (r : diag Δ ⊢ A ⊑ A′) → Eager (upD r)
eagerUpD {A′ = A′} r = eager-subst-right (⌊diag⌋ A′) (eagerUp diagUp r)

-- a value cast stays one along an equation of its target
inertSubst : ∀ {Δ Θ} {μ} {A B B′ : Ty Δ} (e : B ≡ B′) {c : μ ⊢ A ∼ B}
  (η : Δ ↪ᵗ Θ) → Inert (renameᵐᶜ η c)
  → Inert (renameᵐᶜ η (subst-right-∼ e c))
inertSubst refl η i = i

-- a `∀` over a dead variable into `★` is a `∀` over a paired one
retarget★ : ∀ {Δ Δ′ Δ″} {Φ : Corr Δ Δ′} {Ψ : Corr Δ Δ″}
  → (∀ {X} → Φ ∋ X only → Ψ ∋ X only)
  → ∀ {A} → Φ ⊢ A ⊑ ★ → Ψ ⊢ A ⊑ ★
retarget★ f ★⊑★ = ★⊑★
retarget★ f (⇒⊑★ p q) = ⇒⊑★ (retarget★ f p) (retarget★ f q)
retarget★ f ι⊑★ = ι⊑★
retarget★ f (X⊑★ x) = X⊑★ (f x)
retarget★ f (∀⊑ Anv z p) = ∀⊑ Anv z (retarget★ g p)
  where
  g : ∀ {X} → only _ ∋ X only → only _ ∋ X only
  g only-here = only-here
  g (only-only o) = only-only (f o)
retarget★ f ∀★⊑★ = ∀★⊑★
retarget★ f (∀⊑★ ns p) = ∀⊑★ ns (retarget★ g p)
  where
  g : ∀ {X} → dead _ ∋ X only → dead _ ∋ X only
  g (only-dead o) = only-dead (f o)
retarget★ f bot⊑★ = bot⊑★

deadToPair : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A}
  → dead Φ ⊢ A ⊑ ★ → pair Φ ⊢ A ⊑ ★
deadToPair = retarget★ λ { (only-dead o) → only-pair o }

------------------------------------------------------------------------
-- Contexts, left environments, and the copy
------------------------------------------------------------------------

-- the roots whose copy is a value of the middle store: all but a
-- left-only `∀`
NotOnlyRoot : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} {A B} → Φ ⊢ A ⊑ B → Set
NotOnlyRoot ★⊑★ = ⊤
NotOnlyRoot ι⊑ι = ⊤
NotOnlyRoot (X⊑Y x) = ⊤
NotOnlyRoot (⇒⊑⇒ p q) = ⊤
NotOnlyRoot (∀⊑∀ p) = ⊤
NotOnlyRoot (⇒⊑★ p q) = ⊤
NotOnlyRoot ι⊑★ = ⊤
NotOnlyRoot (X⊑★ x) = ⊤
NotOnlyRoot (∀⊑ Anv z p) = ⊥
NotOnlyRoot ∀★⊑★ = ⊤
NotOnlyRoot (∀⊑★ ns p) = ⊤
NotOnlyRoot bot-elim = ⊤
NotOnlyRoot bot⊑★ = ⊤

Copyable : ∀ {Δ Δ′} {Φ : Corr Δ Δ′} → PrecCtx Φ → Set
Copyable γ = ∀ {x e} → γ ∋ᵖ x ⦂ e → NotOnlyRoot (precTy e)

-- what the left holds at a variable of type A
Good : ∀ {Δ} → TyStore Δ → Ty Δ → Term Δ → Set
Good {Δ} Σ A V = Value V × Eagerᵗ V × (⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ A)

LeftEnv : ∀ {Δ} → TyStore Δ → PrecCtx (diag Δ) → (ℕ → Term Δ) → Set
LeftEnv Σ γ V = ∀ {x e} → γ ∋ᵖ x ⦂ e → Good Σ (leftTy e) (V x)

-- the injections of the grounds `★⇒★` and `∀★`
injFun : ∀ {Δ} → idᶜ {Δ} ⊢ ★ ⇒ ★ ∼ ★
injFun = (id ★ ↦ id ★) !

injAll : ∀ {Δ} → idᶜ {Δ} ⊢ `∀ ★ ∼ ★
injAll = (∀ᶜ (id ★)) !

-- the middle's copy of a left value at an entry, by the entry's root
copyTm : ∀ {Δ} {A A′ : Ty Δ} → diag Δ ⊢ A ⊑ A′ → Term Δ → Term Δ
copyTm ★⊑★ V = V
copyTm ι⊑ι V = V
copyTm (X⊑Y x) V = V
copyTm r@(⇒⊑⇒ p q) V = V ⟨ upD r ⟩
copyTm r@(∀⊑∀ p) V = V ⟨ upD r ⟩
copyTm r@(⇒⊑★ p q) V = V ⟨ upG diagUp r nonstar-⇒ nonvar-fun ⟩ ⟨ injFun ⟩
copyTm r@ι⊑★ V = V ⟨ upD r ⟩
copyTm (X⊑★ x) V = V
copyTm (∀⊑ Anv z p) V = V
copyTm r@∀★⊑★ V = V ⟨ upD r ⟩
copyTm r@(∀⊑★ ns p) V = V ⟨ upG diagUp r nonstar-∀ nonvar-all ⟩ ⟨ injAll ⟩
copyTm bot-elim V = V
copyTm bot⊑★ V = V

copy : ∀ {Δ Θ} → PrecCtx (diag Δ) → (Δ ↪ᵗ Θ) → (ℕ → Term Δ) → Subst Θ
copy [] η V x = ` x
copy (e ∷ γ) η V zero = close η `_ (copyTm (precTy e) (V zero))
copy (e ∷ γ) η V (suc x) = copy γ η (λ y → V (suc y)) x

copy-∋ : ∀ {Δ Θ} {γ : PrecCtx (diag Δ)} {η : Δ ↪ᵗ Θ} {V x A B p}
  → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫ → copy γ η V x ≡ close η `_ (copyTm p (V x))
copy-∋ Zᵖ = refl
copy-∋ (Sᵖ x∈) = copy-∋ x∈

------------------------------------------------------------------------
-- One entry: the left value against its copy
------------------------------------------------------------------------

module Entry {Δ} {Σ : TyStore Δ} {V : Term Δ} {A : Ty Δ}
    (s : Value V) (ea : Eagerᵗ V) (t : ⟨ Δ , Σ , [] ⟩ ⊢ V ⦂ A)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ) where

  L : Term (ΔL w)
  L = close ηL `_ V

  vc : ∀ {Θ} (η : Δ ↪ᵗ Θ) → Value (close η `_ V)
  vc η = subst-preserves-Value `_ (renameᵗᵐ-preserves-Value η s)

  typedM : ∀ {B W} → ⟨ Δ , Σ , [] ⟩ ⊢ W ⦂ B → ∀ d n
    → Typedᴿ w (substᵗ (δr δ) B) (close ηM `_ W)
  typedM t′ d n =
    closeTypedΣ d n {γ = []} {σL = `_} {σR = `_} t′ (ΣB bi) fi (λ ())

  -- the left value against itself
  refl𝒱 : ∀ d m → 𝒱 d m (reflᵖ A) w δ L (close ηM `_ V)
  refl𝒱 d = valInv∀ (reflᵖ _) w (goodF fi) d (vc ηL) (vc ηM)
    (λ m → runRT (fundamentalRT ea t) d m w ηL ηM δ fi bi `_ `_ (λ ()))

  same : ∀ d n → Value L × Value (close ηM `_ V)
    × 𝒱ᵀ d n (reflᵖ A) w δ L (close ηM `_ V)
  same d n = vc ηL , vc ηM , typedM t d n , refl𝒱 d n

  -- the left value against the copy cast by c, a value cast at ηM
  oneCast : ∀ d {A′} (r : diag Δ ⊢ A ⊑ A′) (c : idᶜ ⊢ A ∼ A′)
    → Eager c → Inert (renameᵐᶜ ηM c)
    → ∀ n → Value L × Value (close ηM `_ (V ⟨ c ⟩))
      × 𝒱ᵀ d n r w δ L (close ηM `_ (V ⟨ c ⟩))
  oneCast d r c ec ic n =
    vc ηL , vM , typedM (⊢⟨⟩ t c) d n ,
    valInv∀ r w (goodF fi) d (vc ηL) vM
      (λ m → castAtR d m c ec (reflᵖ _) r fi (vc ηL) (vc ηM) (refl𝒱 d m)
               (typedM t d m))
      n
    where
    vM : Value (close ηM `_ (V ⟨ c ⟩))
    vM = vc ηM 《 ic 》

  -- the same with a second value cast c₁ after c₀, at r₀ in between
  twoCasts : ∀ d {G A′} (r₀ : diag Δ ⊢ A ⊑ G) (r : diag Δ ⊢ A ⊑ A′)
    (c₀ : idᶜ ⊢ A ∼ G) → Eager c₀ → Inert (renameᵐᶜ ηM c₀)
    → (c₁ : idᶜ ⊢ G ∼ A′) → Eager c₁ → Inert (renameᵐᶜ ηM c₁)
    → ∀ n → Value L × Value (close ηM `_ (V ⟨ c₀ ⟩ ⟨ c₁ ⟩))
      × 𝒱ᵀ d n r w δ L (close ηM `_ (V ⟨ c₀ ⟩ ⟨ c₁ ⟩))
  twoCasts d r₀ r c₀ ec₀ ic₀ c₁ ec₁ ic₁ n =
    vc ηL , vM , typedM (⊢⟨⟩ (⊢⟨⟩ t c₀) c₁) d n ,
    valInv∀ r w (goodF fi) d (vc ηL) vM
      (λ m → castAtR d m c₁ ec₁ r₀ r fi (vc ηL) v₀ (mid m)
               (typedM (⊢⟨⟩ t c₀) d m))
      n
    where
    v₀ : Value (close ηM `_ (V ⟨ c₀ ⟩))
    v₀ = vc ηM 《 ic₀ 》

    vM : Value (close ηM `_ (V ⟨ c₀ ⟩ ⟨ c₁ ⟩))
    vM = v₀ 《 ic₁ 》

    mid : ∀ m → 𝒱 d m r₀ w δ L (close ηM `_ (V ⟨ c₀ ⟩))
    mid = valInv∀ r₀ w (goodF fi) d (vc ηL) v₀
      (λ m → castAtR d m c₀ ec₀ (reflᵖ _) r₀ fi (vc ηL) (vc ηM)
               (refl𝒱 d m) (typedM t d m))

  -- by the entry's root
  at : ∀ d {A′} (r : diag Δ ⊢ A ⊑ A′) → NotOnlyRoot r → ∀ n
    → Value L × Value (close ηM `_ (copyTm r V))
      × 𝒱ᵀ d n r w δ L (close ηM `_ (copyTm r V))
  at d ★⊑★ tt n = same d n
  at d ι⊑ι tt n = same d n
  at ≺ (X⊑Y x) tt n with diag-↔ x
  ... | refl = same ≺ n
  at ≻ (X⊑Y x) tt n with diag-↔ x
  ... | refl = same ≻ n
  at d r@(⇒⊑⇒ p q) tt =
    oneCast d r (upD r) (eagerUpD r)
      (inertSubst (⌊diag⌋ _) ηM fun)
  at d r@(∀⊑∀ p) tt =
    oneCast d r (upD r) (eagerUpD r)
      (inertSubst (⌊diag⌋ _) ηM all)
  at d r@(⇒⊑★ p q) tt =
    twoCasts d (⇒⊑⇒ p q) r (upG diagUp r nonstar-⇒ nonvar-fun)
      (eagerUpG diagUp r nonstar-⇒ nonvar-fun) fun
      injFun (e-! (e-↦ e-id e-id)) inj
  at d r@ι⊑★ tt = oneCast d r (upD r) (eagerUpD r) inj
  at d (X⊑★ x) tt n = ⊥-elim (diag-no-only x)
  at d r@∀★⊑★ tt = oneCast d r (upD r) (eagerUpD r) inj
  at d r@(∀⊑★ ns p) tt =
    twoCasts d (∀⊑∀ (deadToPair p)) r
      (upG diagUp r nonstar-∀ nonvar-all)
      (eagerUpG diagUp r nonstar-∀ nonvar-all) all
      injAll (e-! (e-∀ e-id)) inj
  at d bot-elim tt n = ⊥-elim (no-bot-value s t)
  at d bot⊑★ tt n = ⊥-elim (no-bot-value s t)

------------------------------------------------------------------------
-- Graduality relates the left environment to its copy
------------------------------------------------------------------------

module _ {Δ} {Σ : TyStore Δ} {γ : PrecCtx (diag Δ)} (cp : Copyable γ)
    {V : ℕ → Term Δ} (env : LeftEnv Σ γ V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ) where

  copy𝒢 : ∀ d n
    → LS.𝒢 d n γ w δ (λ x → close ηL `_ (V x)) (copy γ ηM V)
  copy𝒢 d n {x} {p = p} x∈ rewrite copy-∋ {η = ηM} {V = V} x∈
      with env x∈
  ... | s , ea , t = Entry.at s ea t w ηL ηM δ fi bi d p (cp x∈) n

------------------------------------------------------------------------
-- The composite over such contexts
------------------------------------------------------------------------

module _ {Δ} {γ : PrecCtx (diag Δ)} (cp : Copyable γ)
    {M M′ : Term Δ} {A B : Ty Δ} {p : diag Δ ⊢ A ⊑ B}
    (d : diag Δ ∣ γ ⊢ M ⊑ M′ ⦂ A ⊑ B ∶ p)
    {Σ : TyStore Δ} {V : ℕ → Term Δ} (env : LeftEnv Σ γ V)
    (w : World) (ηL : Δ ↪ᵗ ΔL w) (ηM : Δ ↪ᵗ storeR w)
    (δ : Interp Δ Δ (ΔL w) (ΔR w)) (fi : FundI (diag Δ) w ηL ηM δ)
    (bi : BoundI Σ w ηL ηM δ)
    {n₀ : ℕ} (ηN : Δ ↪ᵗ n₀) (σN : Subst n₀) where

  private
    σL : Subst (ΔL w)
    σL = λ x → close ηL `_ (V x)
    σM : Subst (storeR w)
    σM = copy γ ηM V

  forward₃ : (wP : ∀ k → PW.World k (storeR w) n₀)
    → (∀ k → Paired (wP k) ηM ηN)
    → (∀ k → PC.𝒢 k (wP k) (ρᴺ ηM ηN) (rightCtx γ) σM σN)
    → ∀ {Θ} {χs : StoreChanges (ΔL w) Θ} {W : Term Θ}
    → close ηL σL M —↠[ χs ] W → Value W
    → ∃ₚ[ Θ′ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges (storeR w) Θ′ ]
        ∃ₚ[ V′ ∈ Term Θ′ ]
          (∥ close ηM σM M′ —↠[ χs′ ] V′ ∥ ∧ ∥ Value V′ ∥
           ∧ (∀ k → ArrivesG k (ρᴺ ηM ηN) B V′ (close ηN σN M′)))
  forward₃ wP pr gP =
    open-forward d w ηL ηM δ fi σL σM wP ηN σN
      (copy𝒢 cp env w ηL ηM δ fi bi ≺) pr gP

  backward₃ : (wQ : ∀ k → PW.World k n₀ (storeR w))
    → (∀ k → Paired (wQ k) ηN ηM)
    → (∀ k → PC.𝒢 k (wQ k) (ρᴺ ηN ηM) (rightCtx γ) σN σM)
    → ∀ {Θ} {χs : StoreChanges n₀ Θ} {W : Term Θ}
    → close ηN σN M′ —↠[ χs ] W → Value W
    → (∀ k → ArrivesG k (ρᴺ ηN ηM) B W (close ηM σM M′))
      ∧ ∥ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ] ∃[ U ]
             ((close ηL σL M —↠[ χsᴸ ] U) × Value U))
          ⊎ (∃[ Θ₁ ] Σ[ χsᴸ ∈ StoreChanges (ΔL w) Θ₁ ]
               (close ηL σL M —↠[ χsᴸ ] blame)) ∥
  backward₃ wQ pr gP =
    open-backward d w ηL ηM δ fi σL σM
      (λ k → PW.world [] PW.wf-[] PW.bnd-[]) ηN σN
      (copy𝒢 cp env w ηL ηM δ fi bi ≻) wQ pr gP
