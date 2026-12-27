module experimental.RuntimeImprecision.Extrinsic.CompatTerm where

-- File Charter:
--   * `proof.LR.CompatTerm` over runtime imprecision: the compatibility
--     lemmas for the rules that neither cast nor bind a type variable.
--   * `ƛ⊑ƛ`: the function clause gives arguments at a stage k below n and
--     asks for the results at k + 1; both sides take `β`, which leaves
--     the bodies at k.
--   * `·⊑·`: two binds; at stage k + 1 the clause takes the arguments at
--     stage k.

open import Level using (lift)
open import Data.List using (_∷_)
open import Data.Maybe using (just)
open import Data.Nat using (zero; suc; _≤_; _<_)
open import Data.Nat.Properties using (n≤1+n; <⇒≤)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

open import Types
open import Primitives
open import Consistency using (_∘↪_)
open import CastTerms hiding (subst)
import CastTerms
open import Reduction using (β; δ-⊕)
open import proof.LR.Precision
open import proof.LR.CastPrecision
open import proof.LR.Relation using (≺; ≻)
open import proof.LR.Frame using (app₁; app₂; prim₁; prim₂)
open import proof.LR.ConvBase using (step)
open import proof.LR.CompatSubst using (close-ren; close-β; _•ᵗ_)
open import proof.LR.CompatBase using (rightCtx-∋)
open import proof.LR.CompatTerm using (ArgOf; substᵗ-prim; primStep)
open import proof.LR.Semantic using (close)
open import experimental.RuntimeImprecision.Extrinsic.Syntax
open import experimental.RuntimeImprecision.Extrinsic.World
open import experimental.RuntimeImprecision.Extrinsic.Relation
open import Data.Unit using (tt)
open import experimental.RuntimeImprecision.Extrinsic.Clauses using (Fun; fun⇔;
  ℰ-zero)
open import experimental.RuntimeImprecision.Extrinsic.Semantic
open import experimental.RuntimeImprecision.Extrinsic.Monotone using (𝒱-down)
open import experimental.RuntimeImprecision.Extrinsic.InterpProps using (ℰᵍ-≡)
open import experimental.RuntimeImprecision.Extrinsic.Expression using (
  ℰ-value; ℰ-stepL; ℰ-stepR; ℰ-bind₂ᵀ)
open import experimental.RuntimeImprecision.Extrinsic.ConvBase using (ℰ-steps?)
open import experimental.RuntimeImprecision.Extrinsic.CompatBase
open import proof.LR.SubstLemma using (to; from)

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- x ⊑ x
------------------------------------------------------------------------

compat-x : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {x A B p}
  → γ ∋ᵖ x ⦂ ⟪ A , B , p ⟫ → Φ ∣ γ ⊨ ` x ⊑ ` x ⦂ A ⊑ B ∶ p
typedR (compat-x x∈) = ⊢` (rightCtx-∋ x∈)
run (compat-x {p = p} x∈) d n w ηL ηR δ f σL σR G = go (G x∈)
  where
  go : Value (σL _) × Value (σR _) × 𝒱ᵀ d n p w δ (σL _) (σR _)
    → ℰ d n p w δ (σL _) (σR _)
  go (vl , vr , t , r) = ℰ-value d n p w vl vr r

------------------------------------------------------------------------
-- κ ⊑ κ
------------------------------------------------------------------------

compat-κ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} (κ : Const)
  → Φ ∣ γ ⊨ $ κ ⊑ $ κ ⦂ constTy κ ⊑ constTy κ ∶ constTy-⊑ κ
typedR (compat-κ κ) = ⊢$ κ
run (compat-κ κ) d n w ηL ηR δ f σL σR G =
  ℰ-value d n (constTy-⊑ κ) w ($ κ) ($ κ) (go κ)
  where
  go : ∀ κ → 𝒱 d n (constTy-⊑ κ) w δ ($ κ) ($ κ)
  go (κℕ m) = lift (κℕ m , refl , refl)
  go (κ𝔹 b) = lift (κ𝔹 b , refl , refl)

------------------------------------------------------------------------
-- ƛ ⊑ ƛ
------------------------------------------------------------------------

-- both sides take β; the bodies are related one stage down
appβ : ∀ d k {Φ : Corr Δ Δ′} {B B′} (q : Φ ⊢ B ⊑ B′) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {ML MR Wl Wr}
  → Value Wl → Value Wr → ℰ d k q w δ (ML [ Wl ]) (MR [ Wr ])
  → ℰ d (suc k) q w δ ((ƛ ML) · Wl) ((ƛ MR) · Wr)
appβ ≺ k q w wl wr r =
  ℰ-stepL ≺ k q w (β wl) (ℰ-stepR ≺ k q w (β wr) r)
appβ ≻ k q w wl wr r =
  ℰ-stepR ≻ k q w (β wr) (ℰ-stepL ≻ k q w (β wl) r)

compat-ƛ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {N N′ A A′ B B′ pA pB}
  → Φ ∣ ⟪ A , A′ , pA ⟫ ∷ γ ⊨ N ⊑ N′ ⦂ B ⊑ B′ ∶ pB
  → Φ ∣ γ ⊨ ƛ N ⊑ ƛ N′ ⦂ A ⇒ B ⊑ A′ ⇒ B′ ∶ ⇒⊑⇒ pA pB
typedR (compat-ƛ h) = ⊢ƛ (typedR h)
run (compat-ƛ {γ = γ} {N} {N′} {A} {A′} {pA = pA} {pB} h)
    d n w ηL ηR δ f σL σR G =
  ℰ-value d n (⇒⊑⇒ pA pB) w (ƛ _) (ƛ _) (from (fun⇔ d n pA pB w) clause)
  where
  clause : Fun d n pA pB w δ (close ηL σL (ƛ N)) (close ηR σR (ƛ N′))
  clause {w′} e {k} lt Wl Wr wl wr a t =
    appβ d k pB w′ wl wr
      (ℰᵍ-≡ (sym (close-β (ρL e) ηL σL N Wl))
        (sym (close-β (ρS e) ηR σR N′ Wr))
        (run h d k w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) (FundI-↑ f e)
          (Wl •ᵗ σL′) (Wr •ᵗ σR′) G′))
    where
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)

    G′ : 𝒢 d k (⟪ A , A′ , pA ⟫ ∷ γ) w′ (δ ↑ᴵ e) (Wl •ᵗ σL′) (Wr •ᵗ σR′)
    G′ Zᵖ = wl , wr , t , a
    G′ (Sᵖ x∈) = 𝒢-down d (<⇒≤ lt) (𝒢-mono d n e G) x∈

------------------------------------------------------------------------
-- · ⊑ ·
------------------------------------------------------------------------

compat-· : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {L L′ M M′ A A′ B B′ pA pB}
  → Φ ∣ γ ⊨ L ⊑ L′ ⦂ A ⇒ B ⊑ A′ ⇒ B′ ∶ ⇒⊑⇒ pA pB
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ A ⊑ A′ ∶ pA
  → Φ ∣ γ ⊨ L · M ⊑ L′ · M′ ⦂ B ⊑ B′ ∶ pB
typedR (compat-· hL hM) = ⊢· (typedR hL) (typedR hM)
run (compat-· {M = M} {M′} {A′ = A′} {B′ = B′} {pA = pA} {pB} hL hM)
    d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ᵀ d n (⇒⊑⇒ pA pB) pB w (just (app₁ (close ηL σL M)))
    (just (app₁ (close ηR σR M′))) (closeTyped d n (typedR hL) f G)
    (run hL d n w ηL ηR δ f σL σR G) K₁
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (⇒⊑⇒ pA pB) w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) (A′ ⇒ B′)) Vr
    → ℰ d n′ pB w′ (δ ↑ᴵ e) (Vl · renameᵗᵐ (ρL e) (close ηL σL M))
        (Vr · renameᵗᵐ (ρS e) (close ηR σR M′))
  K₁ {w′} e {n′} le {Vl} {Vr} vl vr a tF =
    ℰᵍ-≡ (cong (Vl ·_) (sym (close-ren (ρL e) ηL σL M)))
      (cong (Vr ·_) (sym (close-ren (ρS e) ηR σR M′)))
      (ℰ-bind₂ᵀ d n′ pA pB w′ (just (app₂ Vl vl)) (just (app₂ Vr vr))
        (closeTyped d n′ (typedR hM) f′ G′)
        (run hM d n′ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) f′ σL′ σR′ G′)
        K₂)
    where
    f′ = FundI-↑ f e
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)
    G′ = 𝒢-down d le (𝒢-mono d n e G)

    K₂ : ∀ {w″} (e₂ : w″ ⊒ w′) {n″} → n″ ≤ n′ → ∀ {Wl Wr}
      → Value Wl → Value Wr → 𝒱 d n″ pA w″ ((δ ↑ᴵ e) ↑ᴵ e₂) Wl Wr
      → Typedᴿ w″ (substᵗ (δr ((δ ↑ᴵ e) ↑ᴵ e₂)) A′) Wr
      → ℰ d n″ pB w″ ((δ ↑ᴵ e) ↑ᴵ e₂) (renameᵗᵐ (ρL e₂) Vl · Wl)
          (renameᵗᵐ (ρS e₂) Vr · Wr)
    K₂ {w″} e₂ {zero} le₂ wl wr a₂ t₂ = ℰ-zero d pB w″
    K₂ {w″} e₂ {suc k} lt {Wl} {Wr} wl wr a₂ t₂ =
      to (fun⇔ d n′ pA pB w′) a e₂ lt Wl Wr wl wr
        (𝒱-down d (n≤1+n k) pA w″ a₂) t₂

------------------------------------------------------------------------
-- ⊕ ⊑ ⊕
------------------------------------------------------------------------

-- a typed constant at the argument type
argOf : ∀ op {w : World} {T : Ty (ΔR w)} (κ : Const)
  → T ≡ primArgTy op → Typedᴿ w T ($ κ) → ArgOf op κ
argOf addℕ (κℕ m) refl (typedᴿ T₀ eq (⊢$ _)) = tt
argOf addℕ (κ𝔹 b) refl (typedᴿ T₀ () (⊢$ _))
argOf and𝔹 (κℕ m) refl (typedᴿ T₀ () (⊢$ _))
argOf and𝔹 (κ𝔹 b) refl (typedᴿ T₀ eq (⊢$ _)) = tt

-- values related at an argument type are one constant
argRel : ∀ d k op {Φ : Corr Δ Δ′} w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d k (primArgTy-⊑ {Φ = Φ} op) w δ V V′
  → Σ[ κ ∈ Const ] (V ≡ $ κ × V′ ≡ $ κ)
argRel d k addℕ w (lift r) = r
argRel d k and𝔹 w (lift r) = r

resRel : ∀ d k op {Φ : Corr Δ Δ′} w {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} κ
  → 𝒱 d k (primResultTy-⊑ {Φ = Φ} op) w δ ($ κ) ($ κ)
resRel d k addℕ w κ = lift (κ , refl , refl)
resRel d k and𝔹 w κ = lift (κ , refl , refl)

compat-⊕ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {L L′ M M′} (op : Prim)
  → Φ ∣ γ ⊨ L ⊑ L′ ⦂ primArgTy op ⊑ primArgTy op ∶ primArgTy-⊑ op
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ primArgTy op ⊑ primArgTy op ∶ primArgTy-⊑ op
  → Φ ∣ γ ⊨ L ⊕[ op ] M ⊑ L′ ⊕[ op ] M′
      ⦂ primResultTy op ⊑ primResultTy op ∶ primResultTy-⊑ op
typedR (compat-⊕ op hL hM) = ⊢⊕ op (typedR hL) (typedR hM)
run (compat-⊕ {M = M} {M′} op hL hM) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ᵀ d n (primArgTy-⊑ op) (primResultTy-⊑ op) w
    (just (prim₁ op (close ηL σL M))) (just (prim₁ op (close ηR σR M′)))
    (closeTyped d n (typedR hL) f G) (run hL d n w ηL ηR δ f σL σR G) K₁
  where
  K₁ : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (primArgTy-⊑ op) w′ (δ ↑ᴵ e) Vl Vr
    → Typedᴿ w′ (substᵗ (δr (δ ↑ᴵ e)) (primArgTy op)) Vr
    → ℰ d n′ (primResultTy-⊑ op) w′ (δ ↑ᴵ e)
        (Vl ⊕[ op ] renameᵗᵐ (ρL e) (close ηL σL M))
        (Vr ⊕[ op ] renameᵗᵐ (ρS e) (close ηR σR M′))
  K₁ {w′} e {n′} le vl vr a tV with argRel d n′ op w′ a
  K₁ {w′} e {n′} le vl vr a tV | κ , refl , refl =
    ℰᵍ-≡ (cong ($ κ ⊕[ op ]_) (sym (close-ren (ρL e) ηL σL M)))
      (cong ($ κ ⊕[ op ]_) (sym (close-ren (ρS e) ηR σR M′)))
      (ℰ-bind₂ᵀ d n′ (primArgTy-⊑ op) (primResultTy-⊑ op) w′
        (just (prim₂ ($ κ) vl op)) (just (prim₂ ($ κ) vr op))
        (closeTyped d n′ (typedR hM) f′ G′)
        (run hM d n′ w′ (ρL e ∘↪ ηL) (ρS e ∘↪ ηR) (δ ↑ᴵ e) f′ σL′ σR′ G′)
        K₂)
    where
    f′ = FundI-↑ f e
    σL′ = λ x → renameᵗᵐ (ρL e) (σL x)
    σR′ = λ x → renameᵗᵐ (ρS e) (σR x)
    G′ = 𝒢-down d le (𝒢-mono d n e G)
    aκ = argOf op κ (substᵗ-prim op) tV

    K₂ : ∀ {w″} (e₂ : w″ ⊒ w′) {n″} → n″ ≤ n′ → ∀ {Wl Wr}
      → Value Wl → Value Wr → 𝒱 d n″ (primArgTy-⊑ op) w″ ((δ ↑ᴵ e) ↑ᴵ e₂)
          Wl Wr
      → Typedᴿ w″ (substᵗ (δr ((δ ↑ᴵ e) ↑ᴵ e₂)) (primArgTy op)) Wr
      → ℰ d n″ (primResultTy-⊑ op) w″ ((δ ↑ᴵ e) ↑ᴵ e₂)
          ($ κ ⊕[ op ] Wl) ($ κ ⊕[ op ] Wr)
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ with argRel d n″ op w″ a₂
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ | κ′ , refl , refl
        with primStep op κ κ′ aκ (argOf op κ′ (substᵗ-prim op) t₂)
    K₂ {w″} e₂ {n″} le₂ wl wr a₂ t₂ | κ′ , refl , refl | κ″ , dk =
      ℰ-steps? d n″ (primResultTy-⊑ op) w″
        (step (δ-⊕ dk)) (step (δ-⊕ dk))
        ($ κ″) ($ κ″) (resRel d n″ op w″ κ″)
