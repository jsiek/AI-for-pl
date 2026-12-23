open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Types
open import CastTerms hiding (subst)
open import Consistency
open import proof.Contextual.Related
open import proof.Contextual.Advance

module proof.Contextual.Simulation (H : Holes) (tyᴴ : Typedᴴ H)
  -- a program in a hole is not finished
  (active : ∀ {Q Q′} → H Q Q′
    → ∀ {Δ} → Final (renameᵗᵐ (ε↪ᵗ {Δ}) Q) → ⊥)
  -- two programs in a hole run to related terms, the left in at least
  -- one step
  (openᴴ : ∀ {Q Q′} → H Q Q′ → ∀ {Δ Δ′} (η : Nm Δ Δ′)
    → Adv⁺ H η (renameᵗᵐ ε↪ᵗ Q) (renameᵗᵐ ε↪ᵗ Q′)) where

-- File Charter:
--   * Two related typed programs run in step (`sim`): if the left ends
--     in a value, then the right ends in a related value; if the left
--     ends in blame, then so does the right.
--   * `prog`: the left is finished, or both advance to related terms.  By
--     recursion on the relation, from the lemmas of
--     `proof.Contextual.Values`.

open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; suc; _+_; _≤_; s≤s)
open import Data.Nat.Properties using (m≤n+m; ≤-trans; ≤-refl)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; subst)

open import TyStore hiding (_∋_⦂_)
open import Primitives using (Const; δ-add; δ-and; addℕ; and𝔹;
  primArgTy)
open import Reduction hiding (keep)
import Reduction as R
open import proof.ReflexiveProxy using (Refl-ren; reflStep)
open import proof.Reduction.Determinism using (det; blame-no-step)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TypeSafety.Progress using (canonical-ℕ; canonical-𝔹;
  nv-const; bv-const)
open import proof.TypeSafety.Preservation using (preservation;
  multi-preservation)
open import proof.LR.Frame using (app₁; app₂; bodyν; cast; prim₁; prim₂)
open import proof.LR.Steps
open import proof.Contextual.Values H tyᴴ active

private
  variable
    Δ Δ′ : TyCtx
    Σ₁ : TyStore Δ
    Σ₂ : TyStore Δ′

preserveᵏ : ∀ {M N : Term Δ} {A} → ⟨ Δ , Σ₁ , [] ⟩ ⊢ M ⦂ A → M ↠ᵏ N
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ N ⦂ A
preserveᵏ t [] = t
preserveᵏ t (s ◅ r) = preserveᵏ (preservation t s) r

const-inv : ∀ {η : Nm Δ Δ′} {κ κ′ : Const}
  → H ∣ η ⊢ $ κ ≍ $ κ′ → κ ≡ κ′
const-inv ≍-$ = refl
const-inv (≍-hole q e e′) = not-hole q e (inj₁ ($ _))

compute : ∀ op {η : Nm Δ Δ′} {V V₁ : Term Δ} {W W₁ : Term Δ′}
  → Value V → Value W → Value V₁ → Value W₁
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ V ⦂ primArgTy op → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ W ⦂ primArgTy op
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ V₁ ⦂ primArgTy op
  → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ W₁ ⦂ primArgTy op
  → H ∣ η ⊢ V ≍ W → H ∣ η ⊢ V₁ ≍ W₁
  → Adv (Rel≍ H) 1 η (V ⊕[ op ] V₁) (W ⊕[ op ] W₁)
compute addℕ v w v₁ w₁ t t′ u u′ l m
    with canonical-ℕ v t | canonical-ℕ w t′ | canonical-ℕ v₁ u
      | canonical-ℕ w₁ u′
compute addℕ v w v₁ w₁ t t′ u u′ l m | nv-const refl | nv-const refl
    | nv-const refl | nv-const refl with const-inv l | const-inv m
compute addℕ v w v₁ w₁ t t′ u u′ l m | nv-const refl | nv-const refl
    | nv-const refl | nv-const refl | refl | refl =
  stepˡ (pure-step (δ-⊕ δ-add)) (stepʳ (pure-step (δ-⊕ δ-add)) (now ≍-$))
compute and𝔹 v w v₁ w₁ t t′ u u′ l m
    with canonical-𝔹 v t | canonical-𝔹 w t′ | canonical-𝔹 v₁ u
      | canonical-𝔹 w₁ u′
compute and𝔹 v w v₁ w₁ t t′ u u′ l m | bv-const refl | bv-const refl
    | bv-const refl | bv-const refl with const-inv l | const-inv m
compute and𝔹 v w v₁ w₁ t t′ u u′ l m | bv-const refl | bv-const refl
    | bv-const refl | bv-const refl | refl | refl =
  stepˡ (pure-step (δ-⊕ δ-and)) (stepʳ (pure-step (δ-⊕ δ-and)) (now ≍-$))

------------------------------------------------------------------------
-- Progress on both sides
------------------------------------------------------------------------

opened : ∀ {η : Nm Δ Δ′} {M N : Term Δ} {M′ N′ : Term Δ′}
  → M ≡ N → M′ ≡ N′ → Adv⁺ H η N N′ → Adv⁺ H η M M′
opened refl refl a = a

prog : ∀ {η : Nm Δ Δ′} {M : Term Δ} {M′ : Term Δ′} {A A′}
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ M ⦂ A → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ M′ ⦂ A′
  → H ∣ η ⊢ M ≍ M′ → Final M ⊎ Adv⁺ H η M M′
prog (⊢` ()) t′ ≍-`
prog t t′ (≍-ƛ n) = inj₁ (inj₁ (ƛ _))
prog (⊢Λ v t) t′ (≍-Λ m) = inj₁ (inj₁ (Λ v))
prog t t′ ≍-$ = inj₁ (inj₁ ($ _))
prog t t′ ≍-blame = inj₁ (inj₂ refl)
prog {η = η} t t′ (≍-hole q e e′) = inj₂ (opened e e′ (openᴴ q η))

prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ {r = r₀} m r) with prog t t′ m
prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ {r = r₀} m r) | inj₂ (j , a) =
  inj₂ (j , under (cast r₀ ∷ []) [] (λ h p → ≍-proxyˡ p (Refl-ren _ _ r)) a)
prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ m r) | inj₁ (inj₂ refl) =
  inj₂ (_ , stepˡ (pure-step blame-⟨⟩) (now m))
prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ m r) | inj₁ (inj₁ v) with reflStep r v
prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ m r) | inj₁ (inj₁ v) | inj₁ w =
  inj₁ (inj₁ w)
prog (⊢⟨⟩ t _ _) t′ (≍-proxyˡ m r) | inj₁ (inj₁ v) | inj₂ s =
  inj₂ (_ , stepˡ (pure-step s) (now m))

prog t (⊢⟨⟩ t′ _ _) (≍-proxyʳ {r = r₀} m r) with prog t t′ m
prog t (⊢⟨⟩ t′ _ _) (≍-proxyʳ {r = r₀} m r) | inj₁ f = inj₁ f
prog t (⊢⟨⟩ t′ _ _) (≍-proxyʳ {r = r₀} m r) | inj₂ (j , a) =
  inj₂ (j , under [] (cast r₀ ∷ []) (λ h p → ≍-proxyʳ p (Refl-ren _ _ r)) a)

prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) with prog t t′ m
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₂ (j , a) = inj₂ (j ,
  under (cast c ∷ []) (cast c′ ∷ []) (λ h p → ≍-⟨⟩ p (≈ᶜ-ren h e)) a)
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step blame-⟨⟩) (stepsʳ (under⟨⟩ c′ (settle-blame m))
    (stepʳ (pure-step blame-⟨⟩) (now ≍-blame))))
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₁ (inj₁ v)
    with settle v m t′
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₁ (inj₁ v)
    | settled r w m′ with castStep v w m′ t (preserveᵏ t′ r) k k′ e
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₁ (inj₁ v)
    | settled r w m′ | inj₁ u = inj₁ (inj₁ u)
prog (⊢⟨⟩ t c k) (⊢⟨⟩ t′ c′ k′) (≍-⟨⟩ m e) | inj₁ (inj₁ v)
    | settled r w m′ | inj₂ (j , a) = inj₂ (j , stepsʳ (under⟨⟩ c′ r) a)

prog (⊢· t u) (⊢· t′ u′) (≍-· {M = M} {M′ = M′} l m) with prog t t′ l
prog (⊢· t u) (⊢· t′ u′) (≍-· {M = M} {M′ = M′} l m) | inj₂ (j , a) =
  inj₂ (j , under (app₁ M ∷ []) (app₁ M′ ∷ [])
    (λ h p → ≍-· p (≍-ren h m)) a)
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step blame-·₁)
    (stepsʳ (mapᵏ (λ s → ξ-·₁ s refl) (settle-blame l))
      (stepʳ (pure-step blame-·₁) (now ≍-blame))))
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    with settle v l t′ | prog u u′ m
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₂ (j , a) = inj₂ (j ,
  stepsʳ (mapᵏ (λ s → ξ-·₁ s refl) r)
    (under (app₂ _ v ∷ []) (app₂ _ w ∷ [])
      (λ h p → ≍-· (≍-ren h l′) p) a))
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step (blame-·₂ v))
    (stepsʳ (mapᵏ (λ s → ξ-·₁ s refl) r
        ◅◅ mapᵏ (λ s → ξ-·₂ w s refl) (settle-blame m))
      (stepʳ (pure-step (blame-·₂ w)) (now ≍-blame))))
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₁ v₁) with settle v₁ m u′
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₁ v₁) | settled r₁ w₁ m′
    with apply v w v₁ w₁ l′ m′ t (preserveᵏ t′ r)
prog (⊢· t u) (⊢· t′ u′) (≍-· l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₁ v₁) | settled r₁ w₁ m′ | j , a =
  inj₂ (j , stepsʳ (mapᵏ (λ s → ξ-·₁ s refl) r
    ◅◅ mapᵏ (λ s → ξ-·₂ w s refl) r₁) a)

prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ {M = M} {M′ = M′} l m) with prog t t′ l
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ {M = M} {M′ = M′} l m)
    | inj₂ (j , a) = inj₂ (j , under (prim₁ op M ∷ []) (prim₁ op M′ ∷ [])
  (λ h p → ≍-⊕ p (≍-ren h m)) a)
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step blame-⊕₁)
    (stepsʳ (mapᵏ (λ s → ξ-⊕₁ s refl) (settle-blame l))
      (stepʳ (pure-step blame-⊕₁) (now ≍-blame))))
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₁ v)
    with settle v l t′ | prog u u′ m
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₂ (j , a) = inj₂ (j ,
  stepsʳ (mapᵏ (λ s → ξ-⊕₁ s refl) r)
    (under (prim₂ _ v op ∷ []) (prim₂ _ w op ∷ [])
      (λ h p → ≍-⊕ (≍-ren h l′) p) a))
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step (blame-⊕₂ v))
    (stepsʳ (mapᵏ (λ s → ξ-⊕₁ s refl) r
        ◅◅ mapᵏ (λ s → ξ-⊕₂ w s refl) (settle-blame m))
      (stepʳ (pure-step (blame-⊕₂ w)) (now ≍-blame))))
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₁ v)
    | settled r w l′ | inj₁ (inj₁ v₁) with settle v₁ m u′
prog (⊢⊕ op t u) (⊢⊕ _ t′ u′) (≍-⊕ l m) | inj₁ (inj₁ v)
    | settled {W} r w l′ | inj₁ (inj₁ v₁) | settled {W₁} r₁ w₁ m′ =
  inj₂ (_ , stepsʳ (mapᵏ (λ s → ξ-⊕₁ s refl) r
    ◅◅ mapᵏ (λ s → ξ-⊕₂ w s refl) r₁)
    (compute op v w v₁ w₁ t (preserveᵏ t′ r) u (preserveᵏ u′ r₁) l′ m′))

prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν {A = A} {A′} a l f) with prog t t′ l
prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν {A = A} {A′} a l f) | inj₂ (j , b) =
  inj₂ (j , under (bodyν A c ∷ []) (bodyν A′ c′ ∷ [])
    (λ {_} {_} {_} {ρ} {ρ′} h p → ≍-ν (≈-ren h a) p
      (≈ᶜ-ren (Carry-keep {ρ = ρ} {ρ′ = ρ′} h) f)) b)
prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν a l f) | inj₁ (inj₂ refl) = inj₂ (_ ,
  stepˡ (pure-step blame-ν)
    (stepsʳ (mapᵏ (λ s → ξ-ν s refl refl) (settle-blame l))
      (stepʳ (pure-step blame-ν) (now ≍-blame))))
prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν a l f) | inj₁ (inj₁ v)
    with settle v l t′
prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν a l f) | inj₁ (inj₁ v)
    | settled r w l′ with open• v w l′ t (preserveᵏ t′ r)
prog (⊢ν t c e k) (⊢ν t′ c′ e′ k′) (≍-ν a l f) | inj₁ (inj₁ v)
    | settled r w l′ | j , b = inj₂ (_ ,
  stepsʳ (mapᵏ (λ s → ξ-ν s refl refl) r)
    (alloc (ν-step v) (ν-step w)
      (under (cast c ∷ []) (cast c′ ∷ [])
        (λ h p → ≍-⟨⟩ p (≈ᶜ-ren h f)) b)))

------------------------------------------------------------------------
-- Whole runs
------------------------------------------------------------------------

-- both finished, in the same way
Fin≍ : Post
Fin≍ η N N′ =
  (H ∣ η ⊢ N ≍ N′)
  × ((Value N × Value N′) ⊎ (N ≡ blame × N′ ≡ blame))

final-no-step : ∀ {M : Term Δ} {χ : StoreChange Δ Δ′} {N}
  → Final M → M —→[ χ ] N → ⊥
final-no-step (inj₁ v) s = value-no-step v s
final-no-step (inj₂ refl) s = blame-no-step s

-- what is left of a finished run after a prefix of it
rest : ∀ {Δ Δ₁ Δ₂ j n} {M : Term Δ} {χs : StoreChanges Δ Δ₁} {P : Term Δ₁}
    {ψs : StoreChanges Δ Δ₂} {F : Term Δ₂}
  → M —→^ j [ χs ] P → M —→^ n [ ψs ] F → Final F
  → Σ[ b ∈ ℕ ] Σ[ θs ∈ StoreChanges Δ₁ Δ₂ ]
      (j + b ≡ n × (P —→^ b [ θs ] F))
rest none r f = _ , _ , refl , r
rest (more s ss) none f = ⊥-elim (final-no-step f s)
rest (more s ss) (more s′ ss′) f with det s s′
rest (more s ss) (more s′ ss′) f | refl with rest ss ss′ f
rest (more s ss) (more s′ ss′) f | refl | b , θs , e , r =
  b , θs , cong suc e , r

sim : ∀ {n Δ₁} {η : Nm Δ Δ′} {M : Term Δ} {M′ : Term Δ′} {A A′}
    {χs : StoreChanges Δ Δ₁} {F : Term Δ₁}
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ M ⦂ A → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ M′ ⦂ A′
  → H ∣ η ⊢ M ≍ M′ → M —→^ n [ χs ] F → Final F
  → Adv Fin≍ n η M M′
sim {n = n} t t′ m r f = go n ≤-refl t t′ m r f
  where
  finish : ∀ {Δ Δ′ Σ₂} {η : Nm Δ Δ′} {M : Term Δ} {M′ : Term Δ′} {A′}
    → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ M′ ⦂ A′ → H ∣ η ⊢ M ≍ M′ → Final M
    → Adv Fin≍ 0 η M M′
  finish t′ m (inj₁ v) with settle v m t′
  finish t′ m (inj₁ v) | settled r w m′ =
    stepsʳ r (now (m′ , inj₁ (v , w)))
  finish t′ m (inj₂ refl) =
    stepsʳ (settle-blame m) (now (≍-blame , inj₂ (refl , refl)))

  go : ∀ fuel {n Δ Δ′ Δ₁ Σ₁ Σ₂} {η : Nm Δ Δ′} {M : Term Δ} {M′ : Term Δ′}
      {A A′} {χs : StoreChanges Δ Δ₁} {F : Term Δ₁}
    → n ≤ fuel
    → ⟨ Δ , Σ₁ , [] ⟩ ⊢ M ⦂ A → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ M′ ⦂ A′
    → H ∣ η ⊢ M ≍ M′ → M —→^ n [ χs ] F → Final F
    → Adv Fin≍ n η M M′
  go fuel le t t′ m none f = finish t′ m f
  go (suc fuel) (s≤s le) t t′ m r@(more s ss) f with prog t t′ m
  go (suc fuel) (s≤s le) t t′ m r@(more s ss) f | inj₁ g =
    ⊥-elim (final-no-step g s)
  go (suc fuel) (s≤s le) t t′ m r@(more s ss) f | inj₂ (j , a)
      with rest (runˡ a) r f
  go (suc fuel) (s≤s le) t t′ m r@(more s ss) f | inj₂ (j , a)
      | b , θs , refl , r′ =
    andThen a (go fuel (≤-trans (m≤n+m b j) le)
      (multi-preservation t (steps→↠ (runˡ a)))
      (multi-preservation t′ (runʳ a)) (post a) r′ f)
