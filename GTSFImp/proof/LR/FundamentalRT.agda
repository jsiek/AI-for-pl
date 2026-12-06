module proof.LR.FundamentalRT where

-- File Charter:
--   * The fundamental theorem of the graduality relation over runtime
--     typing (notes/merged-relation.md, Sections 13.2 and 16.2): a
--     term typed in a runtime store Σ, with eager casts only
--     (`Eagerᵗ`), is related to itself at the reflexive precision of
--     its type, in both directions and at every stage, in every world
--     and interpretation satisfying the fundamental lemma's `FundI` and
--     the conversion lemma's `BoundI` for Σ (`_∣_⊨ᴿ_⦂_`,
--     `fundamentalRT`).
--   * By induction on the typing.  The cases of `proof.LR.CompatTerm`
--     (variables, constants, `ƛ`, `·`, `⊕`), `proof.LR.CompatLam`
--     (`Λ`), `proof.LR.CompatTyApp` (`•`, by `tyAppPair`) and
--     `proof.LR.CompatCast` (`⟨⟩`, by `castAt`) are restated over the
--     runtime typing, carrying `BoundI` along; the right term is typed in
--     Σ (`closeTypedΣ`).  New: `↑` and `↓` (the conversion lemma
--     `convRT↑`, `convRT↓` of `proof.LR.ConvRT`) and `blame` (the left
--     blames).
--   * `BoundI-lifts`: in a store of lifts `BoundI` is `FundI`, so the
--     theorem covers the source-shaped terms too.
--   * `closedRT`: a closed term typed in Σ is related to itself in the
--     runtime world of Σ (`proof.LR.WorldRT`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl)
open import Data.Nat.Properties using (≤⇒≤′; ≤′⇒≤; n≤1+n; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Types
open import TyStore using (TyStore; store-lift)
open import TermCtx using (TermCtx; ⇑ᶜ) renaming (_∋_⦂_ to _∋ᶜ_⦂_)
open import Primitives
open import Consistency using (_↪ᵗ_; toRenameᵗ; id↪ᵗ; keep; wk↪ᵗ; Env∼;
  renameᵐᶜ;
  _⊢_∼_)
open import Conversion using (Conv↑; Conv↓; _⊢↑_; _⊢↓_; rename↑; rename↓;
  〖_,_↑_〗)
open import proof.LR.CastSubst using (≅ᶜ-⟨⟩)
open import proof.LR.WorldProps using (renameTy-∘)
open import CastTerms hiding (subst)
import CastTerms as CT
open import Reduction using (β; δ-⊕; _—→[_]_; β-Λ; bind; []; _∷_)
open import proof.LR.Steps using (embedᶜˢ)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.TermInTermSubst using (subst-preserves-Value)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.LR.EagerCast using (Eager)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Frame using (app₁; app₂; prim₁; prim₂; tyApp; cast;
  reveal; conceal)
open import proof.LR.Semantic
open import proof.LR.Monotone using (GoodI-↑; 𝒱≤-cast; 𝒱-down; 𝒱-mono;
  good-syn)
open import proof.LR.InterpProps using (ℰᵍ-map; ℰᵍ-≡; Typedᴿ-≡; ≈ˡ-refl)
open import proof.LR.Expression using (ℰ-value; ℰ-stepL; ℰ-stepR;
  ℰ-bind₂; ℰ-bind₂ᵀ; ℰᵍ-blame)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; step)
open import proof.LR.CompatSubst using (close-ren; close-β; close-Λ; _•ᵗ_;
  subst-id)
open import proof.LR.CompatBase
open import proof.LR.CompatTerm using (appβ; argOf; substᵗ-prim; primStep;
  argRel; resRel)
open import proof.LR.CompatTyApp using (tyAppPair; tyapp-≡; 𝒱∀)
open import proof.LR.CompatCast using (castAt; cast-comp)
open import proof.LR.CompatLam using (storeIF; liftPair-∋)
open import proof.LR.PrecisionSubst using (wk-pairᴿ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.SubstLemma using (to; 𝒱-ren; RenI; rl≡; rr≡; rleaf)
open import proof.LR.ConvLemma using (ιT; ΔRᴬ; preᴬ; ρᴬ; stᴬ; anti₁₁;
  shift-term; embed-var)
open import proof.LR.ConvMain using (allPair-from; ℰ-pairI; pre∀)
open import proof.LR.ConvLambda using (preI; σI; FreshI-store; tagsLRT;
  okBindLRT; module LamPair)
open import proof.LR.Case7 using (pair→𝒱)
open import proof.LR.ConvRT using (BoundI; goodB; lB; rB; ΣB; sealB;
  BoundI-↑; BoundI-lift; convRT↑; convRT↓; ren↑; ren↓; renR↑; renR↓)
open import proof.LR.WorldRT using (natW; δΣ; natFund; natBound)

private
  variable
    Δ : TyCtx

------------------------------------------------------------------------
-- The terms: eager casts
------------------------------------------------------------------------

-- every cast of the term is eager (notes/merged-relation.md, 13.2:
-- the casts a compiled program reaches)
data Eagerᵗ {Δ} : Term Δ → Set where
  e-var : ∀ {x} → Eagerᵗ (` x)
  e-ƛ : ∀ {N} → Eagerᵗ N → Eagerᵗ (ƛ N)
  e-· : ∀ {L M} → Eagerᵗ L → Eagerᵗ M → Eagerᵗ (L · M)
  e-Λ : ∀ {V} → Eagerᵗ V → Eagerᵗ (Λ V)
  e-• : ∀ {M B T} → Eagerᵗ M → Eagerᵗ (M ⦂∀ B [ T ])
  e-$ : ∀ {κ} → Eagerᵗ ($ κ)
  e-⊕ : ∀ {L M op} → Eagerᵗ L → Eagerᵗ M → Eagerᵗ (L ⊕[ op ] M)
  e-⟨⟩ : ∀ {M} {μ} {A B : Ty Δ} {c : μ ⊢ A ∼ B}
    → Eagerᵗ M → Eager c → Eagerᵗ (M ⟨ c ⟩)
  e-↑ : ∀ {M} {A B : Ty Δ} {c : Conv↑ Δ A B} → Eagerᵗ M → Eagerᵗ (M ↑ c)
  e-↓ : ∀ {M} {A B : Ty Δ} {c : Conv↓ Δ A B} → Eagerᵗ M → Eagerᵗ (M ↓ c)
  e-blame : Eagerᵗ blame

------------------------------------------------------------------------
-- The semantic judgment over a runtime store
------------------------------------------------------------------------

infix 4 _∣_⊨ᴿ_⦂_

record _∣_⊨ᴿ_⦂_ (Σ : TyStore Δ) (Γ : TermCtx Δ) (M : Term Δ) (A : Ty Δ)
    : Set₁ where
  field
    typedRT : ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A
    runRT : ∀ d n w (ηL : Δ ↪ᵗ ΔL w) (ηR : Δ ↪ᵗ storeR w)
        (δ : Interp Δ Δ (ΔL w) (ΔR w))
      → FundI (diag Δ) w ηL ηR δ → BoundI Σ w ηL ηR δ
      → ∀ σL σR → 𝒢 d n (reflCtx Γ) w δ σL σR
      → ℰ d n (reflᵖ A) w δ (close ηL σL M) (close ηR σR M)

open _∣_⊨ᴿ_⦂_ public

-- the closed right term, typed in the world's right store
closeTypedRT : ∀ d n {Σ : TyStore Δ} {Γ : TermCtx Δ} {w ηL ηR}
    {δ : Interp Δ Δ (ΔL w) (ΔR w)} {σL σR} {M A}
  → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → FundI (diag Δ) w ηL ηR δ
  → BoundI Σ w ηL ηR δ → 𝒢 d n (reflCtx Γ) w δ σL σR
  → Typedᴿ w (substᵗ (δr δ) A) (close ηR σR M)
closeTypedRT {Δ} d n {Σ} {Γ} {M = M} {A} t f b G =
  closeTypedΣ d n
    (subst (λ Γ′ → ⟨ Δ , Σ , Γ′ ⟩ ⊢ M ⦂ A) (sym (rightCtx-refl Γ)) t)
    (ΣB b) f G

------------------------------------------------------------------------
-- Variables, constants, blame
------------------------------------------------------------------------

rt-var : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {x A}
  → Γ ∋ᶜ x ⦂ A → Σ ∣ Γ ⊨ᴿ ` x ⦂ A
typedRT (rt-var x∈) = ⊢` x∈
runRT (rt-var {A = A} x∈) d n w ηL ηR δ f b σL σR G = go (G (refl∋ x∈))
  where
  go : Value (σL _) × Value (σR _) × 𝒱ᵀ d n (reflᵖ A) w δ (σL _) (σR _)
    → ℰ d n (reflᵖ A) w δ (σL _) (σR _)
  go (vl , vr , t , r) = ℰ-value d n (reflᵖ A) w vl vr r

rt-$ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} (κ : Const)
  → Σ ∣ Γ ⊨ᴿ $ κ ⦂ constTy κ
typedRT (rt-$ κ) = ⊢$ κ
runRT (rt-$ κ) d n w ηL ηR δ f b σL σR G =
  ℰ-value d n (reflᵖ (constTy κ)) w ($ κ) ($ κ) (go κ)
  where
  go : ∀ κ → 𝒱 d n (reflᵖ (constTy κ)) w δ ($ κ) ($ κ)
  go (κℕ m) = ι𝒱 d n w (κℕ m)
  go (κ𝔹 b) = ι𝒱 d n w (κ𝔹 b)

rt-blame : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {A}
  → Σ ∣ Γ ⊨ᴿ blame ⦂ A
typedRT rt-blame = ⊢blame
runRT rt-blame d n w ηL ηR δ f b σL σR G = ℰᵍ-blame d n w

------------------------------------------------------------------------
-- ƛ and application
------------------------------------------------------------------------

rt-ƛ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {N A B}
  → Σ ∣ A ∷ Γ ⊨ᴿ N ⦂ B → Σ ∣ Γ ⊨ᴿ ƛ N ⦂ A ⇒ B
typedRT (rt-ƛ h) = ⊢ƛ (typedRT h)
runRT (rt-ƛ {Γ = Γ} {N} {A} {B} h) d n w ηL ηR δ f b σL σR G =
  ℰ-value d n (reflᵖ (A ⇒ B)) w (ƛ _) (ƛ _)
    (⇒𝒱 d n (reflᵖ A) (reflᵖ B) w funR)
  where
  funR : funRel d n (reflᵖ A) (reflᵖ B) w δ (close ηL σL (ƛ N))
    (close ηR σR (ƛ N))
  funR {w′} e {n′} le Wl Wr wl wr a t =
    ℰᵍ-map d n′ w′
      (λ le₁ w″ e′ V V′ r → 𝒱≤-cast d le₁ (≤′-trans le₁ le) (reflᵖ B) w″ r)
      (appβ d n′ (reflᵖ B) w′ wl wr (λ m eq → ih m
        (subst (_≤ _) eq (≤′⇒≤ le))
        (subst (λ k → 𝒱 d k (reflᵖ A) w′ (δ ↑ᴵ e) Wl Wr) eq
          (𝒱≤-cast d le ≤′-refl (reflᵖ A) w′ a))))
    where
    f′ = FundI-↑ f e
    b′ = BoundI-↑ b e
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)
    ML = renameᵗᵐ (ρL e) (CT.subst (exts σL) (renameᵗᵐ ηL N))
    MR = renameᵗᵐ (ρS e) (CT.subst (exts σR) (renameᵗᵐ ηR N))

    ih : ∀ m → suc m ≤ n → 𝒱 d (suc m) (reflᵖ A) w′ (δ ↑ᴵ e) Wl Wr
      → ℰ d m (reflᵖ B) w′ (δ ↑ᴵ e) (ML [ Wl ]) (MR [ Wr ])
    ih m le₁ a₁ =
      ℰᵍ-≡ (sym (close-β (ρL e) ηL σL N Wl))
        (sym (close-β (ρS e) ηR σR N Wr))
        (runRT h d m w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) f′ b′
          (Wl •ᵗ σL′) (Wr •ᵗ σR′) G′)
      where
      G′ : 𝒢 d m (reflCtx (A ∷ Γ)) w′ (δ ↑ᴵ e) (Wl •ᵗ σL′) (Wr •ᵗ σR′)
      G′ Zᵖ = wl , wr , t , 𝒱-down d (n≤1+n m) (reflᵖ A) w′ (goodF f′) a₁
      G′ (Sᵖ x∈) =
        𝒢-down d (≤-trans (n≤1+n m) le₁) (goodF f′)
          (𝒢-mono d n (goodF f) e G) x∈

rt-· : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {L M A B}
  → Σ ∣ Γ ⊨ᴿ L ⦂ A ⇒ B → Σ ∣ Γ ⊨ᴿ M ⦂ A → Σ ∣ Γ ⊨ᴿ L · M ⦂ B
typedRT (rt-· hL hM) = ⊢· (typedRT hL) (typedRT hM)
runRT (rt-· {M = M} {A} {B} hL hM) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ᵀ d n (reflᵖ (A ⇒ B)) (reflᵖ B) w (just (app₁ (close ηL σL M)))
    (just (app₁ (close ηR σR M))) (closeTypedRT d n (typedRT hL) f b G)
    (runRT hL d n w ηL ηR δ f b σL σR G) K₁
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (reflᵖ (A ⇒ B)) w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) (A ⇒ B)) Vr
    → ℰ d n′ (reflᵖ B) w′ (δ ↑ᴵ e) (Vl · renameᵗᵐ (ρL e) (close ηL σL M))
        (Vr · renameᵗᵐ (ρS e) (close ηR σR M))
  K₁ {w′} e {n′} le {Vl} {Vr} vl vr a tF =
    ℰᵍ-≡ (cong (Vl ·_) (sym (close-ren (ρL e) ηL σL M)))
      (cong (Vr ·_) (sym (close-ren (ρS e) ηR σR M)))
      (ℰ-bind₂ᵀ d n′ (reflᵖ A) (reflᵖ B) w′ (just (app₂ Vl vl))
        (just (app₂ Vr vr))
        (closeTypedRT d n′ (typedRT hM) f′ b′ G′)
        (runRT hM d n′ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) f′ b′ σL′ σR′
          G′)
        K₂)
    where
    f′ = FundI-↑ f e
    b′ = BoundI-↑ b e
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)
    G′ = 𝒢-down d le (goodF f′) (𝒢-mono d n (goodF f) e G)

    K₂ : ∀ {w″} (e₂ : w″ ⊒ w′) {n″} → n″ ≤ n′ → ∀ {Wl Wr}
      → Value Wl → Value Wr → 𝒱 d n″ (reflᵖ A) w″ ((δ ↑ᴵ e) ↑ᴵ e₂) Wl Wr
      → Typedᴿ w″ (substᵗ (δr ((δ ↑ᴵ e) ↑ᴵ e₂)) A) Wr
      → ℰ d n″ (reflᵖ B) w″ ((δ ↑ᴵ e) ↑ᴵ e₂) (renameᵗᵐ (ρL e₂) Vl · Wl)
          (renameᵗᵐ (ρS e₂) Vr · Wr)
    K₂ {w″} e₂ {n″} le₂ {Wl} {Wr} wl wr a₂ t₂ =
      ℰᵍ-map d n″ w″
        (λ le₁ w‴ e′ V V′ r →
          𝒱≤-cast d (≤′-trans le₁ (≤⇒≤′ le₂)) le₁ (reflᵖ B) w‴ r)
        (𝒱⇒ d n′ (reflᵖ A) (reflᵖ B) w′ a e₂ (≤⇒≤′ le₂) Wl Wr wl wr
          (𝒱≤-cast d ≤′-refl (≤⇒≤′ le₂) (reflᵖ A) w″ a₂) t₂)

------------------------------------------------------------------------
-- Primitive operators
------------------------------------------------------------------------

-- values related at an argument type are one constant
argRelR : ∀ d k op w {δ : Interp Δ Δ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d k (reflᵖ (primArgTy op)) w δ V V′
  → Σ[ κ ∈ Const ] (V ≡ $ κ × V′ ≡ $ κ)
argRelR d k addℕ w r = 𝒱ι d k w r
argRelR d k and𝔹 w r = 𝒱ι d k w r

resRelR : ∀ d k op w {δ : Interp Δ Δ (ΔL w) (ΔR w)} κ
  → 𝒱 d k (reflᵖ (primResultTy op)) w δ ($ κ) ($ κ)
resRelR d k addℕ w κ = ι𝒱 d k w κ
resRelR d k and𝔹 w κ = ι𝒱 d k w κ

rt-⊕ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {L M} (op : Prim)
  → Σ ∣ Γ ⊨ᴿ L ⦂ primArgTy op → Σ ∣ Γ ⊨ᴿ M ⦂ primArgTy op
  → Σ ∣ Γ ⊨ᴿ L ⊕[ op ] M ⦂ primResultTy op
typedRT (rt-⊕ op hL hM) = ⊢⊕ op (typedRT hL) (typedRT hM)
runRT (rt-⊕ {M = M} op hL hM) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ᵀ d n (reflᵖ (primArgTy op)) (reflᵖ (primResultTy op)) w
    (just (prim₁ op (close ηL σL M))) (just (prim₁ op (close ηR σR M)))
    (closeTypedRT d n (typedRT hL) f b G)
    (runRT hL d n w ηL ηR δ f b σL σR G) K₁
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr
    → 𝒱 d n′ (reflᵖ (primArgTy op)) w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) (primArgTy op)) Vr
    → ℰ d n′ (reflᵖ (primResultTy op)) w′ (δ ↑ᴵ e)
        (Vl ⊕[ op ] renameᵗᵐ (ρL e) (close ηL σL M))
        (Vr ⊕[ op ] renameᵗᵐ (ρS e) (close ηR σR M))
  K₁ {w′} e {n′} le vl vr a tV with argRelR d n′ op w′ a
  K₁ {w′} e {n′} le vl vr a tV | κ , refl , refl =
    ℰᵍ-≡ (cong ($ κ ⊕[ op ]_) (sym (close-ren (ρL e) ηL σL M)))
      (cong ($ κ ⊕[ op ]_) (sym (close-ren (ρS e) ηR σR M)))
      (ℰ-bind₂ᵀ d n′ (reflᵖ (primArgTy op)) (reflᵖ (primResultTy op)) w′
        (just (prim₂ ($ κ) vl op)) (just (prim₂ ($ κ) vr op))
        (closeTypedRT d n′ (typedRT hM) f′ b′ G′)
        (runRT hM d n′ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) f′ b′ σL′ σR′
          G′)
        K₂)
    where
    f′ = FundI-↑ f e
    b′ = BoundI-↑ b e
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)
    G′ = 𝒢-down d le (goodF f′) (𝒢-mono d n (goodF f) e G)
    aκ = argOf op κ (substᵗ-prim op) tV

    K₂ : ∀ {w″} (e₂ : w″ ⊒ w′) {n″} → n″ ≤ n′ → ∀ {Wl Wr}
      → Value Wl → Value Wr
      → 𝒱 d n″ (reflᵖ (primArgTy op)) w″ ((δ ↑ᴵ e) ↑ᴵ e₂) Wl Wr
      → Typedᴿ w″ (substᵗ (δr ((δ ↑ᴵ e) ↑ᴵ e₂)) (primArgTy op)) Wr
      → ℰ d n″ (reflᵖ (primResultTy op)) w″ ((δ ↑ᴵ e) ↑ᴵ e₂)
          ($ κ ⊕[ op ] Wl) ($ κ ⊕[ op ] Wr)
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ with argRelR d n″ op w″ a₂
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ | κ′ , refl , refl
        with primStep op κ κ′ aκ (argOf op κ′ (substᵗ-prim op) t₂)
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ | κ′ , refl , refl | κ″ , dk =
      ℰ-steps? d n″ (reflᵖ (primResultTy op)) w″
        (GoodI-↑ {δ = δ ↑ᴵ e} (goodF f′) e₂) (step (δ-⊕ dk))
        (step (δ-⊕ dk)) ($ κ″) ($ κ″) (resRelR d n″ op w″ κ″)

------------------------------------------------------------------------
-- Type application
------------------------------------------------------------------------

rt-• : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {L C T}
  → Σ ∣ Γ ⊨ᴿ L ⦂ `∀ C → Σ ∣ Γ ⊨ᴿ L ⦂∀ C [ T ] ⦂ C [ T ]ᵗ
typedRT (rt-• h) = ⊢• (typedRT h)
runRT (rt-• {C = C} {T} h) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ d n (reflᵖ (`∀ C)) (reflᵖ (C [ T ]ᵗ)) w
    (just (tyApp (renameᵗ (toRenameᵗ (keep ηL)) C)
      (renameᵗ (toRenameᵗ ηL) T)))
    (just (tyApp (renameᵗ (toRenameᵗ (keep ηR)) C)
      (renameᵗ (toRenameᵗ ηR) T)))
    (runRT h d n w ηL ηR δ f b σL σR G) K
  where
  K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (reflᵖ (`∀ C)) w′ (δ ↑ᴵ e) Vl Vr
    → ℰ d n′ (reflᵖ (C [ T ]ᵗ)) w′ (δ ↑ᴵ e)
        (Vl ⦂∀ renameᵗ (toRenameᵗ (keep (ρL e)))
                 (renameᵗ (toRenameᵗ (keep ηL)) C)
           [ renameᵗ (toRenameᵗ (ρL e)) (renameᵗ (toRenameᵗ ηL) T) ])
        (Vr ⦂∀ renameᵗ (toRenameᵗ (keep (ρS e)))
                 (renameᵗ (toRenameᵗ (keep ηR)) C)
           [ renameᵗ (toRenameᵗ (ρS e)) (renameᵗ (toRenameᵗ ηR) T) ])
  K {w′} e {n′} le vl vr a =
    ℰᵍ-≡
      (tyapp-≡ refl (sym (renameTy-∘ (keep (ρL e)) (keep ηL) C))
        (sym (renameTy-∘ (ρL e) ηL T)))
      (tyapp-≡ refl (sym (renameTy-∘ (keep (ρS e)) (keep ηR) C))
        (sym (renameTy-∘ (ρS e) ηR T)))
      (tyAppPair d n′ (reflᵖ T) (reflᵖ C) (reflᵖ (C [ T ]ᵗ)) (FundI-↑ f e)
        (𝒱∀ d n′ (reflᵖ C) w′ a))

------------------------------------------------------------------------
-- Casts
------------------------------------------------------------------------

rt-⟨⟩ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {μ : Env∼ Δ}
  → Σ ∣ Γ ⊨ᴿ M ⦂ A → (c : μ ⊢ A ∼ B) → Eager c
  → Σ ∣ Γ ⊨ᴿ M ⟨ c ⟩ ⦂ B
typedRT (rt-⟨⟩ h c ec) = ⊢⟨⟩ (typedRT h) c
runRT (rt-⟨⟩ {A = A} {B} h c ec) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ᵀ d n (reflᵖ A) (reflᵖ B) w (just (cast (renameᵐᶜ ηL c)))
    (just (cast (renameᵐᶜ ηR c))) (closeTypedRT d n (typedRT h) f b G)
    (runRT h d n w ηL ηR δ f b σL σR G) K
  where
  K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (reflᵖ A) w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) A) Vr
    → ℰ d n′ (reflᵖ B) w′ (δ ↑ᴵ e)
        (Vl ⟨ renameᵐᶜ (ρL e) (renameᵐᶜ ηL c) ⟩)
        (Vr ⟨ renameᵐᶜ (ρS e) (renameᵐᶜ ηR c) ⟩)
  K e {n′} le {Vl} {Vr} vl vr a t =
    ℰᵍ-≡ (sym (≅ᶜ-⟨⟩ Vl (cast-comp (ρL e) ηL c)))
      (sym (≅ᶜ-⟨⟩ Vr (cast-comp (ρS e) ηR c)))
      (castAt d n′ c c ec ec (reflᵖ A) (reflᵖ B) (FundI-↑ f e) vl vr a t)

------------------------------------------------------------------------
-- Conversions
------------------------------------------------------------------------

rt-↑ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {c : Conv↑ Δ A B}
  → Σ ∣ Γ ⊨ᴿ M ⦂ A → Σ ⊢↑ c → Σ ∣ Γ ⊨ᴿ M ↑ c ⦂ B
typedRT (rt-↑ h dc) = ⊢reveal dc (typedRT h)
runRT (rt-↑ {A = A} {B} {c} h dc) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ d n (reflᵖ A) (reflᵖ B) w {δ₁ = δ} {δ₂ = δ}
    (just (reveal (rename↑ (toRenameᵗ ηL) c)))
    (just (reveal (rename↑ (toRenameᵗ ηR) c)))
    (runRT h d n w ηL ηR δ f b σL σR G)
    (λ e {n′} le {Vl} {Vr} vl vr a →
      ℰᵍ-≡ (ren↑ e ηL c Vl) (renR↑ e ηR c Vr)
        (convRT↑ d n′ dc (BoundI-↑ b e) vl vr a))

rt-↓ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A B} {c : Conv↓ Δ A B}
  → Σ ∣ Γ ⊨ᴿ M ⦂ A → Σ ⊢↓ c → Σ ∣ Γ ⊨ᴿ M ↓ c ⦂ B
typedRT (rt-↓ h dc) = ⊢conceal dc (typedRT h)
runRT (rt-↓ {A = A} {B} {c} h dc) d n w ηL ηR δ f b σL σR G =
  ℰ-bind₂ d n (reflᵖ A) (reflᵖ B) w {δ₁ = δ} {δ₂ = δ}
    (just (conceal (rename↓ (toRenameᵗ ηL) c)))
    (just (conceal (rename↓ (toRenameᵗ ηR) c)))
    (runRT h d n w ηL ηR δ f b σL σR G)
    (λ e {n′} le {Vl} {Vr} vl vr a →
      ℰᵍ-≡ (ren↓ e ηL c Vl) (renR↓ e ηR c Vr)
        (convRT↓ d n′ dc (BoundI-↑ b e) vl vr a))

------------------------------------------------------------------------
-- Λ
------------------------------------------------------------------------

-- the clause of `∀⊑∀` at a sealed descriptor: both sides take `β-Λ`,
-- the body is related with the bound variable's store entry
-- (`LamPair`, as in `proof.LR.CompatLam`), whose names Σ does not bind
rt-Λ : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {V A}
  → Value V → store-lift Σ ∣ ⇑ᶜ Γ ⊨ᴿ V ⦂ A → Σ ∣ Γ ⊨ᴿ Λ V ⦂ `∀ A
typedRT (rt-Λ v h) = ⊢Λ v (typedRT h)
runRT (rt-Λ {Δ} {Σ} {Γ} {V} {A} v h) d n w ηL ηR δ f b σL σR G =
  ℰ-value d n (reflᵖ (`∀ A)) w (Λ vL) (Λ vR)
    (pair→𝒱 d n (reflᵖ A) w (allPair-from d n (reflᵖ A) w clause))
  where
  bodyL = CT.subst (liftˢ σL) (renameᵗᵐ (keep ηL) V)
  bodyR = CT.subst (liftˢ σR) (renameᵗᵐ (keep ηR) V)

  vL : Value bodyL
  vL = subst-preserves-Value (liftˢ σL)
    (renameᵗᵐ-preserves-Value (keep ηL) v)

  vR : Value bodyR
  vR = subst-preserves-Value (liftˢ σR)
    (renameᵗᵐ-preserves-Value (keep ηR) v)

  module Clause {w′} (e : w′ ⊒ w) (s : ℕ) (le : suc s ≤ n)
      (Xs : List (TyVar (ΔL w′))) (Ys : List (Wrap (ΔR w′)))
      (c₀ : Desc (ΔL w′) (ΔR w′)) (wf : WFDesc c₀) (T₀ : Ty (storeR w′))
      (eqT : repR Ys c₀ ≡ ιT w′ T₀) where

    ρ = ρL e
    ρs = ρS e
    ηL′ = ρ ∘↪ ηL
    ηR′ = ρs ∘↪ ηR
    T = repL Xs c₀
    δe = δ ↑ᴵ e
    fe = FundI-↑ f e
    be = BoundI-↑ b e
    sv = storeIF fe

    bL = renameᵗᵐ (keep ρ) bodyL
    bR = renameᵗᵐ (keep ρs) bodyR

    vbL : Value bL
    vbL = renameᵗᵐ-preserves-Value (keep ρ) vL

    vbR : Value bR
    vbR = renameᵗᵐ-preserves-Value (keep ρs) vR

    BtL = substᵗ (extsᵗ (δl δe)) A
    BtR = substᵗ (extsᵗ (σI sv)) A

    stepL : renameᵗᵐ ρ (Λ bodyL) ⦂∀ BtL [ T ]
      —→[ bind T ] bL ↑ 〖 zero , ⇑ᵗ T ↑ BtL 〗
    stepL = β-Λ vbL

    stepR : renameᵗᵐ ρs (Λ bodyR) ⦂∀ BtR [ T₀ ]
      —→[ bind T₀ ] bR ↑ 〖 zero , ⇑ᵗ T₀ ↑ BtR 〗
    stepR = β-Λ vbR

    -- β's tag: its entry, tagged by β′
    ρ₁ : ΔL w′ ↪ᵗ suc (ΔL w′)
    ρ₁ = embedᶜˢ (bind T ∷ [])

    β′ˢ : TyVar (ΔRᴬ w′ T₀)
    β′ˢ = toRenameᵗ (ιᴾ (preᴬ w′ T₀)) zero

    E₁ : Entry (suc (ΔL w′)) (ΔRᴬ w′ T₀)
    E₁ = seals zero (map (renameVar ρ₁) Xs)
      (rseal β′ˢ ∷ map (renameWrap (ρᴬ w′ T₀)) Ys)
      (renameDesc ρ₁ (ρᴬ w′ T₀) c₀)

    tg : Tag (suc (ΔL w′)) (ΔRᴬ w′ T₀)
    tg = just β′ˢ , E₁

    module L = LamPair d s (reflᵖ A) w′
      (FreshI-store d s _ (goodF fe) sv) (preI sv (`∀ A)) Xs Ys c₀ wf eqT tg

    w₁ = L.w₁
    e₁ = L.e₁

    hL : ∀ X → toRenameᵗ (keep ηL′) (suc X) ≡ toRenameᵗ (ρL e₁ ∘↪ ηL′) X
    hL X = sym (trans (toRenameᵗ-∘ (ρL e₁) ηL′ X)
             (embed-var T (toRenameᵗ ηL′ X)))

    hR : ∀ Y → toRenameᵗ (keep ηR′) (suc Y) ≡ toRenameᵗ (ρS e₁ ∘↪ ηR′) Y
    hR Y = sym (trans (toRenameᵗ-∘ (ρS e₁) ηR′ Y)
             (embed-var T₀ (toRenameᵗ ηR′ Y)))

    -- the body's interpretation
    f₁ : FundI (diag (suc Δ)) w₁ (keep ηL′) (keep ηR′) L.δβ
    f₁ = FundI-pair (FundI-↑ fe e₁) (keep ηL′) (keep ηR′) hL hR
      E₁ refl refl rsealed

    b₁ : BoundI (store-lift Σ) w₁ (keep ηL′) (keep ηR′) L.δβ
    b₁ = BoundI-lift (BoundI-↑ be e₁) good-syn hL hR

    σL₁ = λ x → ⇑ᵗᵐ (renameᵗᵐ ρ (σL x))
    σR₁ = λ x → ⇑ᵗᵐ (renameᵗᵐ ρs (σR x))

    renI : RenI (wk-pairᴿ {Ψ = diag Δ}) (δe ↑ᴵ e₁) L.δβ
    rl≡ renI X = refl
    rr≡ renI Y = refl
    rleaf renI X = ≈ˡ-refl

    -- the closing substitutions, after the allocations
    G₁ : 𝒢 d s (reflCtx (⇑ᶜ Γ)) w₁ L.δβ σL₁ σR₁
    G₁ {x} {p = q′} x∈′ with liftPair-∋ (refl-lift Γ) x∈′
    G₁ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl with G x∈
    G₁ {x} {p = q′} x∈′ | A₀ , B₀ , q , x∈ , refl , refl
        | vl , vr , t , a =
      renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρ vl) ,
      renameᵗᵐ-preserves-Value wk↪ᵗ (renameᵗᵐ-preserves-Value ρs vr) ,
      Typedᴿ-≡ (sym (substᵗ-rename (δr L.δβ) suc B₀))
        (subst (Typedᴿ w₁ _) (shift-term T₀ (renameᵗᵐ ρs (σR x)))
          (typed-↑ e₁ {δ = δe} B₀ (typed-↑ e {δ = δ} B₀ t))) ,
      subst (λ q₁ → 𝒱 d s q₁ w₁ L.δβ _ _) (⊑-unique _ q′)
        (to (𝒱-ren d s (wk-pairᴿ {Ψ = diag Δ}) q w₁ renI)
          (subst₂ (𝒱 d s q w₁ (δe ↑ᴵ e₁))
            (shift-term T (renameᵗᵐ ρ (σL x)))
            (shift-term T₀ (renameᵗᵐ ρs (σR x)))
            (𝒱-down d (≤-trans (n≤1+n s) le) q w₁
              (GoodI-↑ {δ = δe} (goodF fe) e₁)
              (𝒱-mono d n q e₁ (goodF fe) (𝒱-mono d n q e (goodF f) a)))))

    -- the bodies, by the premise
    inner : ℰ d s (reflᵖ A) w₁ L.δβ bL bR
    inner =
      ℰᵍ-≡ (sym (close-Λ ρ ηL σL V)) (sym (close-Λ ρs ηR σR V))
        (runRT h d s w₁ (keep ηL′) (keep ηR′) L.δβ f₁ b₁ σL₁ σR₁ G₁)

    -- both type applications, then both reveals
    out : ℰ d (suc s) (reflᵖ A) w′ (extPairI T (ιT w′ T₀) L.Lt δe)
      (renameᵗᵐ ρ (Λ bodyL) ⦂∀ BtL [ T ])
      (renameᵗᵐ ρs (Λ bodyR) ⦂∀ BtR [ T₀ ])
    out =
      anti₁₁ d (reflᵖ A) stepL stepR (stᴬ w′ T₀) (tagsLRT w′ T₀ tg)
        (okBindLRT w′ T T₀ tg) (L.lamPair inner)

  clause : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n
    → (cd : SDesc (ΔL w′) (ΔR w′)) → WFS cd
    → ∀ T₀ → rightTyS cd ≡ renameᵗ (toRenameᵗ (ιʷ w′)) T₀
    → ∀ B₀ → substᵗ (extsᵗ (δr (δ ↑ᴵ e))) A
        ≡ renameᵗ (toRenameᵗ (keep (ιʷ w′))) B₀
    → ℰ d n′ (reflᵖ A) w′ (extPairI (leftTyS cd) (rightTyS cd)
          (sem (leafBelowS d (≤′-refl {n′}) cd)) (δ ↑ᴵ e))
        (renameᵗᵐ (ρL e) (Λ bodyL)
          ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ leftTyS cd ])
        (renameᵗᵐ (ρS e) (Λ bodyR) ⦂∀ B₀ [ T₀ ])
  clause e {zero} le cd wf T₀ eqT B₀ eqB = ℰ-zero d (reflᵖ A) _
  clause {w′} e {suc s} le (sdesc Xs Ys c₀) wf T₀ eqT B₀ eqB =
    ℰ-pairI (sym eqT)
      (subst (λ X → ℰ d (suc s) (reflᵖ A) w′
                      (extPairI (repL Xs c₀) (ιT w′ T₀)
                        (sem (leafBelowS d (≤′-refl {suc s})
                          (sdesc Xs Ys c₀))) (δ ↑ᴵ e))
                      (renameᵗᵐ (ρL e) (Λ bodyL)
                        ⦂∀ substᵗ (extsᵗ (δl (δ ↑ᴵ e))) A [ repL Xs c₀ ])
                      (renameᵗᵐ (ρS e) (Λ bodyR) ⦂∀ X [ T₀ ]))
        (pre∀ A (preI C.sv (`∀ A)) eqB) C.out)
    where
    module C = Clause e s le Xs Ys c₀ wf T₀ eqT

------------------------------------------------------------------------
-- The fundamental theorem
------------------------------------------------------------------------

fundamentalRT : ∀ {Σ : TyStore Δ} {Γ : TermCtx Δ} {M A}
  → Eagerᵗ M → ⟨ Δ , Σ , Γ ⟩ ⊢ M ⦂ A → Σ ∣ Γ ⊨ᴿ M ⦂ A
fundamentalRT e-var (⊢` x∈) = rt-var x∈
fundamentalRT (e-ƛ eN) (⊢ƛ tN) = rt-ƛ (fundamentalRT eN tN)
fundamentalRT (e-· eL eM) (⊢· tL tM) =
  rt-· (fundamentalRT eL tL) (fundamentalRT eM tM)
fundamentalRT (e-Λ eV) (⊢Λ v tV) = rt-Λ v (fundamentalRT eV tV)
fundamentalRT (e-• eM) (⊢• tM) = rt-• (fundamentalRT eM tM)
fundamentalRT e-$ (⊢$ κ) = rt-$ κ
fundamentalRT (e-⊕ eL eM) (⊢⊕ op tL tM) =
  rt-⊕ op (fundamentalRT eL tL) (fundamentalRT eM tM)
fundamentalRT (e-⟨⟩ eM ec) (⊢⟨⟩ tM c) = rt-⟨⟩ (fundamentalRT eM tM) c ec
fundamentalRT (e-↑ eM) (⊢reveal dc tM) = rt-↑ (fundamentalRT eM tM) dc
fundamentalRT (e-↓ eM) (⊢conceal dc tM) = rt-↓ (fundamentalRT eM tM) dc
fundamentalRT e-blame ⊢blame = rt-blame

-- a closed term typed in a runtime store Σ, related to itself in the
-- runtime world of Σ
closedRT : ∀ {m} {Σ : TyStore m} {M A}
  → Eagerᵗ M → ⟨ m , Σ , [] ⟩ ⊢ M ⦂ A
  → ∀ d n → ℰ d n (reflᵖ A) (natW Σ) (δΣ Σ) M M
closedRT {Σ = Σ} {M} {A} eM tM d n =
  subst (λ N → ℰ d n (reflᵖ A) (natW Σ) (δΣ Σ) N N) close-id
    (runRT (fundamentalRT eM tM) d n (natW Σ) id↪ᵗ id↪ᵗ (δΣ Σ) (natFund Σ)
      (natBound Σ) `_ `_ G₀)
  where
  G₀ : 𝒢 d n (reflCtx []) (natW Σ) (δΣ Σ) `_ `_
  G₀ ()

  close-id : close id↪ᵗ `_ M ≡ M
  close-id = trans (subst-id `_ (λ x → refl) (renameᵗᵐ id↪ᵗ M))
    (renameᵗᵐ-id M)

-- a store of lifts binds no name: the fundamental lemma's
-- interpretations satisfy BoundI there, so `fundamentalRT` covers the
-- source-shaped judgments too
BoundI-lifts : ∀ {w ηL ηR} {δ : Interp Δ Δ (ΔL w) (ΔR w)}
  → FundI (diag Δ) w ηL ηR δ → BoundI (liftsᵗ Δ) w ηL ηR δ
goodB (BoundI-lifts f) = goodF f
lB (BoundI-lifts f) = δl≡ f
rB (BoundI-lifts f) = δr≡ f
ΣB (BoundI-lifts {w = w} {ηR = ηR} f) = lifts-ren (toRenameᵗ ηR) (ΣR w)
sealB (BoundI-lifts f) x e = ⊥-elim (lifts-empty x)
