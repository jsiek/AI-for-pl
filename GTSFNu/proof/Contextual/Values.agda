open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Types
open import CastTerms hiding (subst)
open import Consistency
open import proof.Contextual.Related
open import proof.Contextual.Advance

module proof.Contextual.Values (H : Holes) (tyᴴ : Typedᴴ H)
  -- a program in a hole is not finished
  (active : ∀ {Q Q′} → H Q Q′
    → ∀ {Δ} → Final (renameᵗᵐ (ε↪ᵗ {Δ}) Q) → ⊥) where

-- File Charter:
--   * What related values do (`_≍_`): when the left is a value the right
--     reaches one (`settle`), and both sides advance to related terms at
--     an application (`apply`), at a type application, until no `V •` is
--     left (`open•`), and at a cast that is not a value (`castStep`).

open import Data.List using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym)
open import Relation.Nullary using (yes; no)

open import TyStore hiding (_∋_⦂_)
open import Coercion
open import Primitives using (κℕ; κ𝔹)
open import Reduction hiding (keep)
import Reduction as R
open import proof.ReflexiveProxy using (Refl⇝; r-↦; r-∀; Refl-ren; reflStep)
open import proof.TypeSafety.Progress
open import proof.LR.Frame using (cast)

private
  variable
    Δ Δ′ : TyCtx
    Σ₁ : TyStore Δ
    Σ₂ : TyStore Δ′

------------------------------------------------------------------------
-- Related coercions
------------------------------------------------------------------------

idᵍ≈ : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {G G′}
    (g : Ground G) (g′ : Ground G′)
  → η ⊢ G ≈ G′ → η ⊢ ⌈ idᵍ {μ = μ} g ⌉ ≈ᶜ ⌈ idᵍ {μ = μ′} g′ ⌉
idᵍ≈ (＇ X) (＇ Y) x = ≈-id x
idᵍ≈ (‵ ι) (‵ ι′) x = ≈-id x
idᵍ≈ ★⇒★ ★⇒★ x = ≈-↦ (≈-id ≈-★) (≈-id ≈-★)
idᵍ≈ ∀★ ∀★ x = ≈-∀ᶜ (≈-id ≈-★)
idᵍ≈ (＇ X) (‵ ι) ()
idᵍ≈ (＇ X) ★⇒★ ()
idᵍ≈ (＇ X) ∀★ ()
idᵍ≈ (‵ ι) (＇ X) ()
idᵍ≈ (‵ ι) ★⇒★ ()
idᵍ≈ (‵ ι) ∀★ ()
idᵍ≈ ★⇒★ (＇ X) ()
idᵍ≈ ★⇒★ (‵ ι) ()
idᵍ≈ ★⇒★ ∀★ ()
idᵍ≈ ∀★ (＇ X) ()
idᵍ≈ ∀★ (‵ ι) ()
idᵍ≈ ∀★ ★⇒★ ()

safe≈ : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
    {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
  → η ⊢ c ≈ᶜ c′ → GenSafe c → GenSafe c′
safe≈ (≈-↦ c d) safe-⇒ = safe-⇒
safe≈ (≈-∀ᶜ c) safe-∀ = safe-∀
safe≈ (≈-ν {v′ = v′} {z′ = z′} a c) (safe-ν s) =
  safe-ν ⦃ v′ ⦄ ⦃ z′ ⦄ (safe≈ c s)

-- a coercion related to the identity at a ground type is one
tag-same : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {G A′ G′}
    (g : Ground G) (g′ : Ground G′) (s′ : μ′ ⊢ G′ ∼★)
    {c′ : μ′ ⊢ A′ ⇝ G′}
  → η ⊢ ⌈ idᵍ {μ = μ} g ⌉ ≈ᶜ c′ → ToGround⇝ g′ c′ × A′ ≡ G′
tag-same g g′ s′ {c′} c with to-ground⇝ g′ s′ c′
tag-same g g′ s′ c | same = same , refl
tag-same g g′ s′ c | other ne = ⊥-elim (ne (≈-fun (≈-src c) (≈-tgt c)))

untag-same : ∀ {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {G B′ G′}
    (g : Ground G) (g′ : Ground G′) (s′ : μ′ ⊢★∼ G′)
    {c′ : μ′ ⊢ G′ ⇝ B′}
  → η ⊢ ⌈ idᵍ {μ = μ} g ⌉ ≈ᶜ c′ → FromGround⇝ g′ c′ × B′ ≡ G′
untag-same g g′ s′ {c′} c with from-ground⇝ g′ s′ c′
untag-same g g′ s′ c | same = same , refl
untag-same g g′ s′ c | other ne = ⊥-elim (ne (≈-fun (≈-tgt c) (≈-src c)))

------------------------------------------------------------------------
-- The right reaches a value when the left is one
------------------------------------------------------------------------

record Settled (η : Nm Δ Δ′) (V : Term Δ) (M′ : Term Δ′) : Set where
  constructor settled
  field
    {W} : Term Δ′
    runs : M′ ↠ᵏ W
    valued : Value W
    related : H ∣ η ⊢ V ≍ W

not-hole : ∀ {Q Q′} {M : Term Δ} {P : Set}
  → H Q Q′ → M ≡ renameᵗᵐ ε↪ᵗ Q → Final M → P
not-hole q refl f = ⊥-elim (active q f)

under⟨⟩ : ∀ {A B} {μ : Env∼ Δ} (c : μ ⊢ A ⇝ B) {M N : Term Δ}
  → M ↠ᵏ N → (M ⟨ c ⟩) ↠ᵏ (N ⟨ c ⟩)
under⟨⟩ c = mapᵏ (λ s → ξ-⟨⟩ s refl)

proxied : ∀ {η : Nm Δ Δ′} {V : Term Δ} {W : Term Δ′} {A B} {μ : Env∼ Δ′}
    {r : μ ⊢ A ⇝ B}
  → Refl⇝ r → Value W → H ∣ η ⊢ V ≍ W → Settled η V (W ⟨ r ⟩)
proxied r w v with reflStep r w
proxied r w v | inj₁ w′ = settled [] w′ (≍-proxyʳ v r)
proxied r w v | inj₂ s = settled (pure-step s ◅ []) w v

settle : ∀ {η : Nm Δ Δ′} {V : Term Δ} {M′ : Term Δ′} {A}
  → Value V → H ∣ η ⊢ V ≍ M′ → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ M′ ⦂ A
  → Settled η V M′
settle (ƛ N) (≍-ƛ n) t = settled [] (ƛ _) (≍-ƛ n)
settle (Λ v) (≍-Λ m) (⊢Λ w t) = settled [] (Λ w) (≍-Λ m)
settle ($ κ) ≍-$ t = settled [] ($ κ) ≍-$
settle (v 《 i 》) (≍-⟨⟩ {c′ = c′} m c) (⊢⟨⟩ t _ _) with settle v m t
settle (v 《 i 》) (≍-⟨⟩ {c′ = c′} m c) (⊢⟨⟩ t _ _) | settled r w m′ =
  settled (under⟨⟩ c′ r) (w 《 inert i c 》) (≍-⟨⟩ m′ c)
  where
  inert : ∀ {Δ Δ′} {η : Nm Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B A′ B′}
      {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
    → Inert c → η ⊢ c ≈ᶜ c′ → Inert c′
  inert (inj ⦃ Gᵍ = g ⦄) (≈-! {g′ = g′} {s′ = s′} {n′ = n′} c)
      with tag-same g g′ s′ c
  inert (inj ⦃ Gᵍ = g ⦄) (≈-! {g′ = g′} {s′ = s′} {n′ = n′} c) | same , e =
    inj ⦃ g′ ⦄ ⦃ s′ ⦄ ⦃ n′ ⦄
  inert (inj ⦃ Gᵍ = g ⦄) (≈-! {g′ = g′} {s′ = s′} {n′ = n′} c) | other ne , e =
    ⊥-elim (ne e)
  inert fun (≈-↦ c d) = fun
  inert all (≈-∀ᶜ c) = all
  inert (νᵥ ne s) (≈-ν {v′ = v′} {z′ = z′} {h′ = h′} a c) =
    νᵥ ⦃ v′ ⦄ ⦃ z′ ⦄ h′ (safe≈ c s)
  inert seal (≈-♯ {m′ = m′} x r) = seal ⦃ m′ ⦄
settle (v 《 i 》) (≍-proxyˡ m r) t with settle v m t
settle (v 《 i 》) (≍-proxyˡ m r) t | settled s w m′ =
  settled s w (≍-proxyˡ m′ r)
settle v (≍-proxyʳ {r = r₀} m r) (⊢⟨⟩ t _ _) with settle v m t
settle v (≍-proxyʳ {r = r₀} m r) (⊢⟨⟩ t _ _) | settled s w m′
    with proxied r w m′
settle v (≍-proxyʳ {r = r₀} m r) (⊢⟨⟩ t _ _) | settled s w m′
    | settled s′ w′ m″ = settled (under⟨⟩ r₀ s ◅◅ s′) w′ m″
settle v (≍-hole q e e′) t = not-hole q e (inj₁ v)

settle-blame : ∀ {η : Nm Δ Δ′} {M′ : Term Δ′}
  → H ∣ η ⊢ blame ≍ M′ → M′ ↠ᵏ blame
settle-blame ≍-blame = []
settle-blame (≍-proxyʳ {r = r₀} m r) =
  under⟨⟩ r₀ (settle-blame m) ◅◅ (pure-step blame-⟨⟩ ◅ [])
settle-blame (≍-hole q e e′) = not-hole q e (inj₂ refl)

------------------------------------------------------------------------
-- Application
------------------------------------------------------------------------

apply : ∀ {η : Nm Δ Δ′} {V W : Term Δ} {V′ W′ : Term Δ′} {A B A′ B′}
  → Value V → Value V′ → Value W → Value W′
  → H ∣ η ⊢ V ≍ V′ → H ∣ η ⊢ W ≍ W′
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ V ⦂ A ⇒ B → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ V′ ⦂ A′ ⇒ B′
  → Adv⁺ H η (V · W) (V′ · W′)
apply v v′ w w′ (≍-ƛ n) m t t′ =
  _ , stepˡ (pure-step (β w)) (stepʳ (pure-step (β w′)) (now (≍-[] tyᴴ n m)))
apply v v′ w w′ (≍-$ {κ = κℕ n}) m () t′
apply v v′ w w′ (≍-$ {κ = κ𝔹 b}) m () t′
apply (v 《 fun 》) (v′ 《 fun 》) w w′ (≍-⟨⟩ l (≈-↦ c d)) m t t′ =
  _ , stepˡ (pure-step (β-⇒ v w)) (stepʳ (pure-step (β-⇒ v′ w′))
    (now (≍-⟨⟩ (≍-· l (≍-⟨⟩ m c)) d)))
apply (v 《 fun 》) v′ w w′ (≍-proxyˡ l (r-↦ r s)) m t t′ =
  _ , stepˡ (pure-step (β-⇒ v w))
    (now (≍-proxyˡ (≍-· l (≍-proxyˡ m r)) s))
apply v (v′ 《 fun 》) w w′ (≍-proxyʳ l (r-↦ {d = d} r s)) m t
    (⊢⟨⟩ t′ _ _) with proxied r w′ m
apply v (v′ 《 fun 》) w w′ (≍-proxyʳ l (r-↦ {d = d} r s)) m t
    (⊢⟨⟩ t′ _ _) | settled q w″ m′ with apply v v′ w w″ l m′ t t′
apply v (v′ 《 fun 》) w w′ (≍-proxyʳ l (r-↦ {d = d} r s)) m t
    (⊢⟨⟩ t′ _ _) | settled q w″ m′ | j , a =
  j , stepʳ (pure-step (β-⇒ v′ w′))
    (stepsʳ (under⟨⟩ d (mapᵏ (λ u → ξ-·₂ v′ u refl) q))
      (under [] (cast d ∷ []) (λ h p → ≍-proxyʳ p (Refl-ren _ _ s)) a))
apply v v′ w w′ (≍-hole q e e′) m t t′ =
  not-hole q e (inj₁ v)

------------------------------------------------------------------------
-- Type application
------------------------------------------------------------------------

open• : ∀ {η : Nm Δ Δ′} {V : Term Δ} {V′ : Term Δ′} {A A′}
  → Value V → Value V′ → H ∣ η ⊢ V ≍ V′
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ V ⦂ `∀ A → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ V′ ⦂ `∀ A′
  → Adv⁺ H (both η) (V •) (V′ •)
open• v v′ (≍-Λ m) t t′ =
  _ , stepˡ (pure-step β-Λ•) (stepʳ (pure-step β-Λ•) (now m))
open• v v′ (≍-$ {κ = κℕ n}) () t′
open• v v′ (≍-$ {κ = κ𝔹 b}) () t′
open• (v 《 all 》) (v′ 《 all 》) (≍-⟨⟩ m (≈-∀ᶜ {c = c} {c′} e))
    (⊢⟨⟩ t _ _) (⊢⟨⟩ t′ _ _) with open• v v′ m t t′
open• (v 《 all 》) (v′ 《 all 》) (≍-⟨⟩ m (≈-∀ᶜ {c = c} {c′} e))
    (⊢⟨⟩ t _ _) (⊢⟨⟩ t′ _ _) | j , a =
  _ , stepˡ (pure-step (β-∀• v)) (stepʳ (pure-step (β-∀• v′))
    (under (cast c ∷ []) (cast c′ ∷ []) (λ h p → ≍-⟨⟩ p (≈ᶜ-ren h e)) a))
open• (v 《 νᵥ h s 》) (v′ 《 νᵥ h′ s′ 》) (≍-⟨⟩ m (≈-ν a c)) t t′ =
  _ , stepˡ (pure-step (β-ν• ⦃ _ ⦄ ⦃ _ ⦄ v h))
    (stepʳ (pure-step (β-ν• ⦃ _ ⦄ ⦃ _ ⦄ v′ h′))
    (now (≍-⟨⟩ (≍-⇑ m) c)))
open• (v 《 all 》) v′ (≍-proxyˡ m (r-∀ {c = c} r)) (⊢⟨⟩ t _ _) t′
    with open• v v′ m t t′
open• (v 《 all 》) v′ (≍-proxyˡ m (r-∀ {c = c} r)) (⊢⟨⟩ t _ _) t′
    | j , a = _ , stepˡ (pure-step (β-∀• v))
      (under (cast c ∷ []) [] (λ h p → ≍-proxyˡ p (Refl-ren _ _ r)) a)
open• v (v′ 《 all 》) (≍-proxyʳ m (r-∀ {c = c} r)) t (⊢⟨⟩ t′ _ _)
    with open• v v′ m t t′
open• v (v′ 《 all 》) (≍-proxyʳ m (r-∀ {c = c} r)) t (⊢⟨⟩ t′ _ _)
    | j , a = j , stepʳ (pure-step (β-∀• v′))
      (under [] (cast c ∷ []) (λ h p → ≍-proxyʳ p (Refl-ren _ _ r)) a)
open• v v′ (≍-hole q e e′) t t′ = not-hole q e (inj₁ v)

------------------------------------------------------------------------
-- A cast of a value
------------------------------------------------------------------------

-- `tag-untag` whatever the evidence that G is a ground type
untag : ∀ {V : Term Δ} {μ ν : Env∼ Δ} {G} (g g′ : Ground G)
    {s : μ ⊢ G ∼★} {s′ : ν ⊢★∼ G} {n n′ : NonStar G}
  → Value V
  → (V ⟨ _! ⦃ g ⦄ ⦃ s ⦄ ⌈ idᵍ g ⌉ ⦃ n ⦄ ⟩
      ⟨ ？_ ⦃ g′ ⦄ ⦃ s′ ⦄ ⌈ idᵍ g′ ⌉ ⦃ n′ ⦄ ⟩) —→[ R.keep ] V
untag g g′ {s} {s′} {n} {n′} v
    rewrite ground-unique g g′ | nonStar-unique n n′ =
  pure-step (tag-untag ⦃ g′ ⦄ ⦃ s ⦄ ⦃ s′ ⦄ ⦃ n′ ⦄ v)

-- the check of a tag G₁ against G
checkTag : ∀ {η : Nm Δ Δ′} {V : Term Δ} {W : Term Δ′} {G₁ G G₁′ G′}
    {μ ν : Env∼ Δ} {μ′ ν′ : Env∼ Δ′}
    (g₁ : Ground G₁) (g₁′ : Ground G₁′) (g : Ground G) (g′ : Ground G′)
    {s₁ : μ ⊢ G₁ ∼★} {s : ν ⊢★∼ G} {s₁′ : μ′ ⊢ G₁′ ∼★} {s′ : ν′ ⊢★∼ G′}
    {n₁ : NonStar G₁} {n : NonStar G} {n₁′ : NonStar G₁′} {n′ : NonStar G′}
  → Value V → Value W → η ⊢ G ≈ G′
  → H ∣ η ⊢ V ⟨ _! ⦃ g₁ ⦄ ⦃ s₁ ⦄ ⌈ idᵍ g₁ ⌉ ⦃ n₁ ⦄ ⟩
      ≍ W ⟨ _! ⦃ g₁′ ⦄ ⦃ s₁′ ⦄ ⌈ idᵍ g₁′ ⌉ ⦃ n₁′ ⦄ ⟩
  → Adv (Rel≍ H) 1 η
      (V ⟨ _! ⦃ g₁ ⦄ ⦃ s₁ ⦄ ⌈ idᵍ g₁ ⌉ ⦃ n₁ ⦄ ⟩
        ⟨ ？_ ⦃ g ⦄ ⦃ s ⦄ ⌈ idᵍ g ⌉ ⦃ n ⦄ ⟩)
      (W ⟨ _! ⦃ g₁′ ⦄ ⦃ s₁′ ⦄ ⌈ idᵍ g₁′ ⌉ ⦃ n₁′ ⦄ ⟩
        ⟨ ？_ ⦃ g′ ⦄ ⦃ s′ ⦄ ⌈ idᵍ g′ ⌉ ⦃ n′ ⦄ ⟩)
checkTag g₁ g₁′ g g′ v w x (≍-proxyˡ _ ())
checkTag g₁ g₁′ g g′ v w x (≍-proxyʳ _ ())
checkTag g₁ g₁′ g g′ {n₁ = n₁} v w x (≍-hole q e₁ e₂) =
  not-hole q e₁ (inj₁ (v 《 inj ⦃ g₁ ⦄ ⦃ _ ⦄ ⦃ n₁ ⦄ 》))
checkTag {G₁ = G₁} {G} g₁ g₁′ g g′ v w x (≍-⟨⟩ m (≈-! f)) with G₁ ≟Ty G
checkTag g₁ g₁′ g g′ v w x (≍-⟨⟩ m (≈-! f)) | yes refl
    with ≈-fun (≈-src f) x
checkTag g₁ g₁′ g g′ v w x (≍-⟨⟩ m (≈-! f)) | yes refl | refl =
  stepˡ (untag g₁ g v) (stepʳ (untag g₁′ g′ w) (now m))
checkTag g₁ g₁′ g g′ {s₁} {s} {s₁′} {s′} {n₁} {n} {n₁′} {n′} v w x
    (≍-⟨⟩ m (≈-! f)) | no ne =
  stepˡ (pure-step (tag-untag-bad ⦃ g₁ ⦄ ⦃ g ⦄ ⦃ s₁ ⦄ ⦃ s ⦄ ⦃ n₁ ⦄ ⦃ n ⦄
      v ne))
    (stepʳ (pure-step (tag-untag-bad ⦃ g₁′ ⦄ ⦃ g′ ⦄ ⦃ s₁′ ⦄ ⦃ s′ ⦄
        ⦃ n₁′ ⦄ ⦃ n′ ⦄ w (≈-≢ (≈-src f) x ne)))
      (now ≍-blame))

sealed-inv : ∀ {η : Nm Δ Δ′} {V : Term Δ} {W : Term Δ′} {X R Y S}
    {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {q : μ ‼ X ≡ X♯} {q′ : μ′ ‼ Y ≡ X♯}
  → Value V
  → H ∣ η ⊢ V ⟨ _♯_ {μ = μ} X R ⦃ q ⦄ ⟩ ≍ W ⟨ _♯_ {μ = μ′} Y S ⦃ q′ ⦄ ⟩
  → H ∣ η ⊢ V ≍ W
sealed-inv v (≍-⟨⟩ m _) = m
sealed-inv v (≍-proxyˡ _ ())
sealed-inv v (≍-proxyʳ _ ())
sealed-inv {q = q₁} v (≍-hole q e e′) =
  not-hole q e (inj₁ (v 《 seal ⦃ q₁ ⦄ 》))

castStep : ∀ {η : Nm Δ Δ′} {V : Term Δ} {W : Term Δ′} {A B A′ B′}
    {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {c : μ ⊢ A ⇝ B} {c′ : μ′ ⊢ A′ ⇝ B′}
  → Value V → Value W → H ∣ η ⊢ V ≍ W
  → ⟨ Δ , Σ₁ , [] ⟩ ⊢ V ⦂ A → ⟨ Δ′ , Σ₂ , [] ⟩ ⊢ W ⦂ A′
  → Σ₁ ⊢♯ c → Σ₂ ⊢♯ c′ → η ⊢ c ≈ᶜ c′
  → Value (V ⟨ c ⟩) ⊎ Adv⁺ H η (V ⟨ c ⟩) (W ⟨ c′ ⟩)
castStep v w m t t′ k k′ (≈-id a) = inj₂ (_ ,
  stepˡ (pure-step (β-id v)) (stepʳ (pure-step (β-id w)) (now m)))
castStep v w m t t′ k k′ (≈-↦ c d) = inj₁ (v 《 fun 》)
castStep v w m t t′ k k′ (≈-∀ᶜ c) = inj₁ (v 《 all 》)
castStep v w m t t′ k k′
    (≈-! {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) with to-ground⇝ g s c
castStep v w m t t′ k k′
    (≈-! {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | same =
  inj₁ (v 《 inj ⦃ Gᵍ = g ⦄ ⦃ s ⦄ ⦃ n ⦄ 》)
castStep v w m t t′ k k′
    (≈-! {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | other ne = inj₂ (_ ,
  stepˡ (pure-step (ground ⦃ g ⦄ ⦃ s ⦄ ⦃ n ⦄ ⦃ ground-nonstar g ⦄ v ne))
    (stepʳ (pure-step (ground ⦃ g′ ⦄ ⦃ s′ ⦄ ⦃ n′ ⦄ ⦃ ground-nonstar g′ ⦄ w
        (≈-≢ (≈-src e) (≈-tgt e) ne)))
      (now (≍-⟨⟩ (≍-⟨⟩ m e) (≈-! (idᵍ≈ g g′ (≈-tgt e)))))))
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) with from-ground⇝ g s c
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | other ne = inj₂ (_ ,
  stepˡ (pure-step (expand ⦃ g ⦄ ⦃ s ⦄ ⦃ n ⦄ ⦃ ground-nonstar g ⦄ v
      (λ e′ → ne (sym e′))))
    (stepʳ (pure-step (expand ⦃ g′ ⦄ ⦃ s′ ⦄ ⦃ n′ ⦄ ⦃ ground-nonstar g′ ⦄ w
        (≈-≢ (≈-src e) (≈-tgt e) (λ e′ → ne (sym e′)))))
      (now (≍-⟨⟩ (≍-⟨⟩ m (≈-？ (idᵍ≈ g g′ (≈-src e)))) e))))
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | same
    with untag-same g g′ s′ e
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | same
    | other ne , e′ = ⊥-elim (ne e′)
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | same
    | same , e′ with canonical-★ v t | canonical-★ w t′
castStep v w m t t′ k k′
    (≈-？ {g = g} {g′} {s} {s′} {n} {n′} {c} {c′} e) | same | same , e′
    | sv-tag {G = G₁} {Gᵍ = g₁} ⦃ s₁ ⦄ ⦃ n₁ ⦄ v₁ refl
    | sv-tag {G = G₁′} {Gᵍ = g₁′} ⦃ s₁′ ⦄ ⦃ n₁′ ⦄ w₁ refl =
  inj₂ (_ , checkTag g₁ g₁′ g g′ v₁ w₁ (≈-src e) m)
castStep v w m t t′ k k′ (≈-ν̅ {v′ = v′} {z′ = z′} {h = h} {h′} a c) =
  inj₂ (_ , stepˡ (pure-step (β-ν̅ ⦃ _ ⦄ ⦃ _ ⦄ v h))
    (stepʳ (pure-step (β-ν̅ ⦃ v′ ⦄ ⦃ z′ ⦄ w h′))
    (now (≍-ν ≈-★ m c))))
castStep v w m t t′ (♯-ν safe k) k′ (≈-ν {h = h} a c) =
  inj₁ (v 《 νᵥ ⦃ _ ⦄ ⦃ _ ⦄ h safe 》)
castStep v w m t t′ k k′ ≈-be = ⊥-elim (no-bot-value v t)
castStep v w m t t′ k k′ ≈-bi = inj₂ (_ ,
  stepˡ (pure-step (blame-bot-intro v))
    (stepʳ (pure-step (blame-bot-intro w)) (now ≍-blame)))
castStep v w m t t′ k k′ (≈-♯ x r) = inj₁ (v 《 seal ⦃ _ ⦄ 》)
castStep v w m t t′ (♯-unseal X∈) (♯-unseal Y∈) (≈-♭ x r)
    with canonical-X v t | canonical-X w t′
castStep v w m t t′ (♯-unseal X∈) (♯-unseal Y∈) (≈-♭ x r)
    | sv-seal X∈′ v₁ refl | sv-seal Y∈′ w₁ refl
    with lookup-unique X∈′ X∈ | lookup-unique Y∈′ Y∈
castStep v w m t t′ (♯-unseal X∈) (♯-unseal Y∈) (≈-♭ x r)
    | sv-seal X∈′ v₁ refl | sv-seal Y∈′ w₁ refl | refl | refl =
  inj₂ (_ , stepˡ (pure-step (seal-unseal ⦃ _ ⦄ ⦃ _ ⦄ v₁))
    (stepʳ (pure-step (seal-unseal ⦃ _ ⦄ ⦃ _ ⦄ w₁)) (now (sealed-inv v₁ m))))
