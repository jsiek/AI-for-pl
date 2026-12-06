{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.Compat (res : Resizing) where

-- File Charter:
--   * Semantic typing for the parametricity relation and the
--     compatibility lemmas of the simply typed fragment
--     (notes/parametricity.md, Section 6): variables, constants,
--     blame, `λ`, application and primitive operators.
--   * A term is closed (`proof.LR.Semantic.close`) by renaming its type
--     variables to name pairs of the world (`ρᴺ ηL ηR`), paired in the
--     world (`Paired`), and substituting related values for its term
--     variables (`𝒢`).

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
import Data.Vec
open import Data.Vec using (Vec; tabulate; lookup; map)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Fin using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst₂)

open import Types
open import Primitives
open import Consistency using (_↪ᵗ_; id↪ᵗ; toRenameᵗ)
open import CastTerms
open import Reduction
open import TermCtx using (TermCtx; _∋_⦂_; Z; S)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res
open import proof.Param.Pairs res using (PairIn-⌊⌋)
open import proof.LR.Frame using (Frame; plug; app₁; app₂; prim₁; prim₂)
open import proof.LR.Semantic using (close)
open import proof.LR.CompatSubst using (close-ren; close-β; _•ᵗ_)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Name interpretations and related substitutions
------------------------------------------------------------------------

-- the type variables of a term, as name pairs
nameE : Fin m → Fin n → Entry m n
nameE {m} {n} α α′ =
  sem (＇ α) (＇ α′) (SealedS (lvl m α) (lvl n α′))
    (SealedS-kripke (lvl m α) (lvl n α′))

nameE-wk : (p : m ≼ m′) (q : n ≼ n′) (α : Fin m) (α′ : Fin n)
  → wkEntry p q (nameE α α′) ≡ nameE (wkFin p α) (wkFin q α′)
nameE-wk p q α α′ =
  cong₂ (λ a b → sem (＇ wkFin p α) (＇ wkFin q α′) (SealedS a b)
                   (SealedS-kripke a b))
    (sym (lvl-wk p α)) (sym (lvl-wk q α′))

ρᴺ : Δ ↪ᵗ m → Δ ↪ᵗ n → Interp Δ m n
ρᴺ ηL ηR = tabulate (λ X → nameE (toRenameᵗ ηL X) (toRenameᵗ ηR X))

map-tab : ∀ {Δ} {A B : Set₁} (f : A → B) (g : Fin Δ → A)
  → map f (tabulate g) ≡ tabulate (λ X → f (g X))
map-tab {zero} f g = refl
map-tab {suc Δ} f g =
  cong (f (g zero) Data.Vec.∷_) (map-tab f (λ X → g (suc X)))

ρᴺ-wk : (p : m ≼ m′) (q : n ≼ n′) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → wkᴵ p q (ρᴺ ηL ηR) ≡ ρᴺ (emb p ∘↪ ηL) (emb q ∘↪ ηR)
ρᴺ-wk p q ηL ηR =
  trans (map-tab (wkEntry p q) _)
    (tabulate-cong (λ X →
      trans (nameE-wk p q (toRenameᵗ ηL X) (toRenameᵗ ηR X))
        (cong₂ nameE (sym (toRenameᵗ-∘ (emb p) ηL X))
          (sym (toRenameᵗ-∘ (emb q) ηR X)))))

ρᴺ-↑ : ∀ {E} {w′ : WorldOf E m′ n′} {w : WorldOf E m n} (e : w′ ⊒ w)
  (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  → ρᴺ ηL ηR ↑ᴵ e ≡ ρᴺ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
ρᴺ-↑ e = ρᴺ-wk (leL e) (leR e)

-- related closing substitutions
𝒢 : (k : ℕ) → World k m n → Interp Δ m n → TermCtx Δ
  → Subst m → Subst n → Prop
𝒢 k w ρ Γ γ γ′ = ∀ {x A} → Γ ∋ x ⦂ A
  → (∥ Value (γ x) ∥ ∧ ∥ Value (γ′ x) ∥) ∧ 𝒱 k w ρ A (γ x) (γ′ x)

𝒢-down : ∀ {w : World (suc k) m n} {ρ : Interp Δ m n} {Γ γ γ′}
  → 𝒢 (suc k) w ρ Γ γ γ′ → 𝒢 k ⌊ w ⌋ ρ Γ γ γ′
𝒢-down g {A = A} x∈ with g x∈
𝒢-down g {A = A} x∈ | vs , h = vs , 𝒱-down A h

∥wk-value∥ : (p : m ≼ m′) {V : Term m} → ∥ Value V ∥
  → ∥ Value (wkTm p V) ∥
∥wk-value∥ p ∣ v ∣ = ∣ renameᵗᵐ-preserves-Value (emb p) v ∣

𝒢-mono : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ρ : Interp Δ m n} {Γ γ γ′}
  → 𝒢 k w ρ Γ γ γ′
  → 𝒢 k w′ (ρ ↑ᴵ e) Γ (λ x → wkTm (leL e) (γ x)) (λ x → wkTm (leR e) (γ′ x))
𝒢-mono {k = k} e {ρ} g {A = A} x∈ with g x∈
𝒢-mono {k = k} e {ρ} g {A = A} x∈ | (v , v′) , h =
  (∥wk-value∥ (leL e) v , ∥wk-value∥ (leR e) v′) , mono𝒱 k e ρ A h

𝒢-cast : ∀ {w : World k m n} {ρ ρ′ : Interp Δ m n} {Γ γ γ′}
  → ρ ≡ ρ′ → 𝒢 k w ρ Γ γ γ′ → 𝒢 k w ρ′ Γ γ γ′
𝒢-cast refl g = g

-- the term's type variables are name pairs paired in the world
record Paired {k} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
    : Set₁ where
  constructor paired
  field
    pairedAt : ∀ X → Σ (Rel k) (PairIn w (toRenameᵗ ηL X) (toRenameᵗ ηR X))

open Paired public

Paired-wk : ∀ {w : World k m n} {w′ : World k m′ n′} (e : w′ ⊒ w)
  {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  → Paired w ηL ηR → Paired w′ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
Paired-wk {w′ = w′} e {ηL} {ηR} pr = paired λ X →
  proj₁ (pairedAt pr X)
  , subst₂ (λ a b → PairIn w′ a b (proj₁ (pairedAt pr X)))
      (sym (toRenameᵗ-∘ (emb (leL e)) ηL X))
      (sym (toRenameᵗ-∘ (emb (leR e)) ηR X))
      (PairIn-wk e (proj₂ (pairedAt pr X)))

Paired-⌊⌋ : ∀ {w : World (suc k) m n} {ηL : Δ ↪ᵗ m} {ηR : Δ ↪ᵗ n}
  → Paired w ηL ηR → Paired ⌊ w ⌋ ηL ηR
Paired-⌊⌋ {w = w} pr = paired λ X →
  proj₁ (proj₁ (pairedAt pr X)) , PairIn-⌊⌋ {w = w} (proj₂ (pairedAt pr X))

-- semantic typing
Sem : TermCtx Δ → Term Δ → Ty Δ → Prop₁
Sem {Δ} Γ M A = ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  (γ : Subst m) (γ′ : Subst n)
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → ℰ k w (ρᴺ ηL ηR) A (close ηL γ M) (close ηR γ′ M)

------------------------------------------------------------------------
-- Variables, constants, blame
------------------------------------------------------------------------

compat-var : ∀ {Γ : TermCtx Δ} {x A} → Γ ∋ x ⦂ A → Sem Γ (` x) A
compat-var x∈ k w ηL ηR γ γ′ pr g with g x∈
compat-var x∈ k w ηL ηR γ γ′ pr g | (∣ v ∣ , ∣ v′ ∣) , h = ℰ-val k v v′ h

𝒱-const : ∀ k (w : World k m n) (ρ : Interp Δ m n) κ
  → 𝒱 k w ρ (constTy κ) ($ κ) ($ κ)
𝒱-const zero w ρ κ = tt
𝒱-const (suc k) w ρ (κℕ i) =
  𝒱-const k ⌊ w ⌋ ρ (κℕ i) , (κℕ i , (refl , (refl , refl)))
𝒱-const (suc k) w ρ (κ𝔹 b) =
  𝒱-const k ⌊ w ⌋ ρ (κ𝔹 b) , (κ𝔹 b , (refl , (refl , refl)))

compat-$ : ∀ {Γ : TermCtx Δ} κ → Sem Γ ($ κ) (constTy κ)
compat-$ κ k w ηL ηR γ γ′ pr g = ℰ-val k ($ κ) ($ κ) (𝒱-const k w _ κ)

compat-blame : ∀ {Γ : TermCtx Δ} {A} → Sem Γ blame A
compat-blame k w ηL ηR γ γ′ pr g = ℰ-blame k ↠-refl

------------------------------------------------------------------------
-- λ
------------------------------------------------------------------------

-- the substitution for a λ body, after an extension
extend𝒢 : ∀ {Γ : TermCtx Δ} {A} {w : World (suc k) m n}
  {w₁ : World (suc k) m′ n′} (e : w₁ ⊒ w) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n)
  {γ γ′} {W : Term m′} {W′ : Term n′}
  → 𝒢 (suc k) w (ρᴺ ηL ηR) Γ γ γ′
  → Value W → Value W′ → 𝒱 (suc k) w₁ (ρᴺ ηL ηR ↑ᴵ e) A W W′
  → 𝒢 k ⌊ w₁ ⌋ (ρᴺ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)) (A ∷ Γ)
      (W •ᵗ (λ x → wkTm (leL e) (γ x)))
      (W′ •ᵗ (λ x → wkTm (leR e) (γ′ x)))
extend𝒢 {k = k} {A = A} e ηL ηR g v v′ hW Z =
  (∣ v ∣ , ∣ v′ ∣) , 𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl (𝒱-down A hW)
extend𝒢 {k = k} e ηL ηR g v v′ hW (S {A = A′} x∈) with 𝒢-mono e g x∈
extend𝒢 {k = k} e ηL ηR g v v′ hW (S {A = A′} x∈) | vs , h =
  vs , 𝒱-cong (ρᴺ-↑ e ηL ηR) refl refl (𝒱-down A′ h)

𝒱-ƛ : ∀ {Γ : TermCtx Δ} {A B N} → Sem (A ∷ Γ) N B
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → 𝒱 k w (ρᴺ ηL ηR) (A ⇒ B) (close ηL γ (ƛ N)) (close ηR γ′ (ƛ N))
𝒱-ƛ sN zero w ηL ηR γ γ′ pr g = tt
𝒱-ƛ {Γ = Γ} {A = A} {B} {N} sN (suc k) w ηL ηR γ γ′ pr g =
  𝒱-ƛ {Γ = Γ} {A = A} {B} {N} sN k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr)
    (𝒢-down g)
  , up (λ {m′} {n′} → fun′ {m′} {n′})
  where
  fun′ : ∀ {m′ n′} (w₁ : World (suc k) m′ n′) (e : w₁ ⊒ w)
    (W : Term m′) (W′ : Term n′) → Value W → Value W′
    → 𝒱 (suc k) w₁ (ρᴺ ηL ηR ↑ᴵ e) A W W′
    → ℰ (suc k) w₁ (ρᴺ ηL ηR ↑ᴵ e) B
        (wkTm (leL e) (close ηL γ (ƛ N)) · W)
        (wkTm (leR e) (close ηR γ′ (ƛ N)) · W′)
  fun′ w₁ e W W′ v v′ hW =
    ℰ-antiL k (pure-step (β v))
      (ℰ-antiR k ⊒-refl (↠-step (pure-step (β v′)) ↠-refl)
        (ℰ-cong
          (trans (sym (ρᴺ-↑ e ηL ηR)) (sym (wkᴵ-refl _)))
          (sym (close-β (emb (leL e)) ηL γ N W))
          (sym (close-β (emb (leR e)) ηR γ′ N W′))
          (sN k ⌊ w₁ ⌋ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
            (W •ᵗ (λ x → wkTm (leL e) (γ x)))
            (W′ •ᵗ (λ x → wkTm (leR e) (γ′ x)))
            (Paired-⌊⌋ (Paired-wk e pr))
            (extend𝒢 e ηL ηR g v v′ hW))))

compat-ƛ : ∀ {Γ : TermCtx Δ} {A B N} → Sem (A ∷ Γ) N B
  → Sem Γ (ƛ N) (A ⇒ B)
compat-ƛ {Γ = Γ} {A} {B} {N} sN k w ηL ηR γ γ′ pr g =
  ℰ-val k (ƛ _) (ƛ _)
    (𝒱-ƛ {Γ = Γ} {A} {B} {N} sN k w ηL ηR γ γ′ pr g)

------------------------------------------------------------------------
-- Application
------------------------------------------------------------------------

-- the operator is a value: apply it to the argument's value
Cont-app₂ : ∀ k (w : World k m n) (ρ : Interp Δ m n) {A B}
  {V : Term m} {V′ : Term n} (v : Value V) (v′ : Value V′)
  → 𝒱 k w ρ (A ⇒ B) V V′ → Cont k w ρ A B (app₂ V v) (app₂ V′ v′)
Cont-app₂ zero w ρ v v′ h = tt
Cont-app₂ (suc k) w ρ v v′ (h₀ , hf) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ hW → down hf w₁ e W W′ u u′ hW)
  , Cont-app₂ k ⌊ w ⌋ ρ v v′ h₀

-- the operator is being evaluated: then evaluate the argument
Cont-app₁ : ∀ {Γ : TermCtx Δ} {A B M} → Sem Γ M A
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → Cont k w (ρᴺ ηL ηR) (A ⇒ B) B
      (app₁ (close ηL γ M)) (app₁ (close ηR γ′ M))
Cont-app₁ sM zero w ηL ηR γ γ′ pr g = tt
Cont-app₁ {Γ = Γ} {A = A} {B} {M} sM (suc k) w ηL ηR γ γ′ pr g =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ hV →
       ℰ-bind (suc k) (app₂ V v) (app₂ V′ v′)
         (ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (sym (close-ren (emb (leL e)) ηL γ M))
           (sym (close-ren (emb (leR e)) ηR γ′ M))
           (sM (suc k) w₁ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
             (λ x → wkTm (leL e) (γ x)) (λ x → wkTm (leR e) (γ′ x))
             (Paired-wk e pr) (𝒢-cast (ρᴺ-↑ e ηL ηR) (𝒢-mono e g))))
         (Cont-app₂ (suc k) w₁ _ v v′ hV))
  , Cont-app₁ {Γ = Γ} {A} {B} {M} sM k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr)
      (𝒢-down g)

compat-· : ∀ {Γ : TermCtx Δ} {A B L M} → Sem Γ L (A ⇒ B) → Sem Γ M A
  → Sem Γ (L · M) B
compat-· {Γ = Γ} {A} {B} {L} {M} sL sM k w ηL ηR γ γ′ pr g =
  ℰ-bind k (app₁ (close ηL γ M)) (app₁ (close ηR γ′ M))
    (sL k w ηL ηR γ γ′ pr g)
    (Cont-app₁ {Γ = Γ} {A} {B} {M} sM k w ηL ηR γ γ′ pr g)

------------------------------------------------------------------------
-- Primitive operators
------------------------------------------------------------------------

-- both sides compute the same constant
prim-δ : ∀ k (w : World (suc k) m n) (ρ : Interp Δ m n) op {κ κ′}
  → constTy {0} κ ≐ primArgTy op → constTy {0} κ′ ≐ primArgTy op
  → ℰ (suc k) w ρ (primResultTy op)
      ($ κ ⊕[ op ] $ κ′) ($ κ ⊕[ op ] $ κ′)
prim-δ k w ρ addℕ {κℕ a} {κℕ b} refl refl =
  ℰ-antiL k (pure-step (δ-⊕ δ-add))
    (ℰ-antiR k ⊒-refl (↠-step (pure-step (δ-⊕ δ-add)) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
        (ℰ-val k ($ _) ($ _) (𝒱-const k ⌊ w ⌋ ρ (κℕ _)))))
prim-δ k w ρ and𝔹 {κ𝔹 a} {κ𝔹 b} refl refl =
  ℰ-antiL k (pure-step (δ-⊕ δ-and))
    (ℰ-antiR k ⊒-refl (↠-step (pure-step (δ-⊕ δ-and)) ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
        (ℰ-val k ($ _) ($ _) (𝒱-const k ⌊ w ⌋ ρ (κ𝔹 _)))))

-- the left operand is a value: compute with the right operand's value
Cont-prim₂ : ∀ k (w : World k m n) (ρ : Interp Δ m n) op
  {V : Term m} {V′ : Term n} (v : Value V) (v′ : Value V′)
  → 𝒱 k w ρ (primArgTy op) V V′
  → Cont k w ρ (primArgTy op) (primResultTy op)
      (prim₂ V v op) (prim₂ V′ v′ op)
Cont-prim₂ zero w ρ op v v′ h = tt
Cont-prim₂ (suc k) w ρ addℕ v v′ (h₀ , (κ , (refl , (refl , t)))) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ hW → go w₁ e hW)
  , Cont-prim₂ k ⌊ w ⌋ ρ addℕ v v′ h₀
  where
  go : ∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w) {W W′}
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) (‵ `ℕ) W W′
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) (‵ `ℕ) ($ κ ⊕[ addℕ ] W) ($ κ ⊕[ addℕ ] W′)
  go w₁ e (h₁ , (κ′ , (refl , (refl , t′)))) =
    prim-δ k w₁ (ρ ↑ᴵ e) addℕ t t′
Cont-prim₂ (suc k) w ρ and𝔹 v v′ (h₀ , (κ , (refl , (refl , t)))) =
  up (λ {m₁} {n₁} w₁ e W W′ u u′ hW → go w₁ e hW)
  , Cont-prim₂ k ⌊ w ⌋ ρ and𝔹 v v′ h₀
  where
  go : ∀ {m₁ n₁} (w₁ : World (suc k) m₁ n₁) (e : w₁ ⊒ w) {W W′}
    → 𝒱 (suc k) w₁ (ρ ↑ᴵ e) (‵ `𝔹) W W′
    → ℰ (suc k) w₁ (ρ ↑ᴵ e) (‵ `𝔹) ($ κ ⊕[ and𝔹 ] W) ($ κ ⊕[ and𝔹 ] W′)
  go w₁ e (h₁ , (κ′ , (refl , (refl , t′)))) =
    prim-δ k w₁ (ρ ↑ᴵ e) and𝔹 t t′

-- the left operand is being evaluated: then evaluate the right one
Cont-prim₁ : ∀ {Γ : TermCtx Δ} {M} op → Sem Γ M (primArgTy op)
  → ∀ k {m n} (w : World k m n) (ηL : Δ ↪ᵗ m) (ηR : Δ ↪ᵗ n) γ γ′
  → Paired w ηL ηR → 𝒢 k w (ρᴺ ηL ηR) Γ γ γ′
  → Cont k w (ρᴺ ηL ηR) (primArgTy op) (primResultTy op)
      (prim₁ op (close ηL γ M)) (prim₁ op (close ηR γ′ M))
Cont-prim₁ op sM zero w ηL ηR γ γ′ pr g = tt
Cont-prim₁ {Γ = Γ} {M} op sM (suc k) w ηL ηR γ γ′ pr g =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ hV →
       ℰ-bind (suc k) (prim₂ V v op) (prim₂ V′ v′ op)
         (ℰ-cong (sym (ρᴺ-↑ e ηL ηR))
           (sym (close-ren (emb (leL e)) ηL γ M))
           (sym (close-ren (emb (leR e)) ηR γ′ M))
           (sM (suc k) w₁ (emb (leL e) ∘↪ ηL) (emb (leR e) ∘↪ ηR)
             (λ x → wkTm (leL e) (γ x)) (λ x → wkTm (leR e) (γ′ x))
             (Paired-wk e pr) (𝒢-cast (ρᴺ-↑ e ηL ηR) (𝒢-mono e g))))
         (Cont-prim₂ (suc k) w₁ _ op v v′ hV))
  , Cont-prim₁ {Γ = Γ} {M} op sM k ⌊ w ⌋ ηL ηR γ γ′ (Paired-⌊⌋ pr)
      (𝒢-down g)

compat-⊕ : ∀ {Γ : TermCtx Δ} {L M} op
  → Sem Γ L (primArgTy op) → Sem Γ M (primArgTy op)
  → Sem Γ (L ⊕[ op ] M) (primResultTy op)
compat-⊕ {Γ = Γ} {L} {M} op sL sM k w ηL ηR γ γ′ pr g =
  ℰ-bind k (prim₁ op (close ηL γ M)) (prim₁ op (close ηR γ′ M))
    (sL k w ηL ηR γ γ′ pr g)
    (Cont-prim₁ {Γ = Γ} {M} op sM k w ηL ηR γ γ′ pr g)
