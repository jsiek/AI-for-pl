{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeId (res : Resizing) where

-- File Charter:
--   * The free theorem for `∀X. X ⇒ X` (notes/parametricity.md,
--     Section 3): if a closed well-typed value f is applied at a type A
--     to a value V and returns W, then W is V up to inert identity
--     wrappers at A (`free-id`), and exactly V when A is atomic
--     (`free-id-atom`).
--   * The fundamental theorem relates f to itself (`closed`); a value
--     related in the empty world is related as a value there (`val𝒱`).
--     The `∀` clause at A with the singleton relation {(V, V)}, the
--     bind lemma at the application (`bind-app`), and adequacy (the left
--     run followed through `ℰ`, `adequacy`) give a related result,
--     whose closure `Close` reads back as a squashed `IdWrap`.
--   * This began as the `--prop` pilot (Section 7), with the bind lemma
--     as a module parameter.

open import Agda.Primitive using (lzero; lsuc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.List using ([]; _∷_)
open import Data.Nat.Properties using (n≮0)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; proj₁; proj₂) renaming (_,_ to _,ₛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)
open import proof.TermRename using (renameᵗᵐ-id)
open import Data.Vec using (Vec; _∷_; lookup)

open import Types
open import Consistency using (Env∼; _⊢_∼_)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import TyStore using (store-empty)
open import proof.Param.Wk using (≼-trans; ≼-unique; wkTm-trans;
  ⊒-refl; wkTy-trans)
open import proof.Param.Mono res using (𝒱-down; mono𝒱; substₚ)
open import proof.Param.Expr res using (ℰ-val; wkTy-refl)
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.Fundamental res using (closed)
open import proof.LR.Frame using (app₁; app₂)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)

open Resizing.Resizing res

private
  variable
    Δ m n : TyCtx

------------------------------------------------------------------------
-- The singleton relation {(V, V)}, for a closed V
------------------------------------------------------------------------

single : Term 0 → SemRel
single V k {m} {n} w T T′ W W′ =
  W ≐ wkTm (0≼ m) V ∧ W′ ≐ wkTm (0≼ n) V

≐-wk : ∀ {a b} (V : Term 0) (q : a ≼ b)
  → wkTm q (wkTm (0≼ a) V) ≐ wkTm (0≼ b) V
≐-wk {a} {b} V q =
  ≡→≐ (wkTm-trans (0≼ a) q V) (≼-unique (≼-trans (0≼ a) q) (0≼ b))
  where
  ≡→≐ : ∀ {X : Term b} {p : 0 ≼ b}
    → X ≡ wkTm p V → p ≡ 0≼ b → X ≐ wkTm (0≼ b) V
  ≡→≐ refl refl = refl

-- a closed term is its own weakening from the empty store
≐-id : (V : Term 0) → V ≐ wkTm (0≼ 0) V
≐-id V = ≡→≐ (sym (renameᵗᵐ-id V))
  where
  ≡→≐ : ∀ {X Y : Term 0} → X ≡ Y → X ≐ Y
  ≡→≐ refl = refl

single-kripke : ∀ V → Kripke (single V)
single-kripke V k e (refl , refl) = ≐-wk V (leL e) , ≐-wk V (leR e)

------------------------------------------------------------------------
-- Adequacy: following the left run through the guarded ℰ
------------------------------------------------------------------------

-- the bound variable is read by the relation R, at the type A₀ of the
-- empty store, weakened
record SemAt0 (R : SemRel) (A₀ : Ty 0) {m n} (ρ : Interp (suc Δ) m n)
    : Set₁ where
  constructor sem-at
  field
    T′ : Ty n
    κ : Kripke R
    eq : lookup ρ zero ≡ sem (wkTy (0≼ m) A₀) T′ R κ

semAt0-wk : ∀ {R A₀} {m n m′ n′} (p : m ≼ m′) (q : n ≼ n′)
  (ρ : Interp (suc Δ) m n)
  → SemAt0 R A₀ ρ → SemAt0 R A₀ (wkᴵ p q ρ)
semAt0-wk {R = R} {A₀} {m} {m′ = m′} p q (E ∷ ρ) (sem-at T′ κ eq) =
  sem-at (wkTy q T′) κ
    (trans (cong (wkEntry p q) eq)
      (cong (λ T → sem T (wkTy q T′) R κ)
        (trans (wkTy-trans (0≼ m) p A₀)
          (cong (λ r → wkTy r A₀) (≼-unique (≼-trans (0≼ m) p) (0≼ m′))))))

semAt0-step : ∀ {R A₀} {m m₁ n} (χ : StoreChange m m₁)
  (ρ : Interp (suc Δ) m n)
  → SemAt0 R A₀ ρ → SemAt0 R A₀ (stepᴵ χ ρ)
semAt0-step keep ρ s = s
semAt0-step (bind A) ρ s = semAt0-wk (≼-step ≼-refl) ≼-refl ρ s

-- the result of adequacy: a related right value, in some world and
-- interpretation that still reads the bound variable by R at A₀
data Result (R : SemRel) (A₀ : Ty 0) (k : ℕ) {m₁} (A : Ty (suc Δ))
    (N : Term m₁) : Prop₁ where
  result : ∀ {n₁} (w₁ : World (suc k) m₁ n₁) (ρ₁ : Interp (suc Δ) m₁ n₁)
    (N′ : Term n₁)
    → ∥ SemAt0 R A₀ ρ₁ ∥ → 𝒱 (suc k) w₁ ρ₁ A N N′ → Result R A₀ k A N

adequacy : ∀ {R A₀} j k {m n m₁} {w : World (j + suc k) m n}
  {ρ : Interp (suc Δ) m n} {A : Ty (suc Δ)} {M : Term m} {M′ : Term n}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → SemAt0 R A₀ ρ
  → ℰ (j + suc k) w ρ A M M′
  → M —→^ j [ χs ] N → Value N
  → Result R A₀ k A N
adequacy zero k s (val , _ , _) none v with down (val v)
adequacy zero k s (val , _ , _) none v
  | n′ , χs , V′ , w′ , e , (_ , _ , rel) =
  result w′ _ V′ ∣ semAt0-wk (leL e) (leR e) _ s ∣ rel
adequacy (suc j) k s (_ , _ , step) (more {χ = χ} st ss) v =
  adequacy j k (semAt0-step χ _ s) (step χ _ st) ss v

------------------------------------------------------------------------
-- Reading the closure back
------------------------------------------------------------------------

∥wrap∥ : ∀ {m} {T : Ty m} {V W W′ : Term m}
  → ∥ IdWrap T V W ∥ → IdStep T W W′ → ∥ IdWrap T V W′ ∥
∥wrap∥ ∣ h ∣ s = ∣ wrapped h s ∣

close→wrap : ∀ {T : Ty m} {T′ : Ty n} {V₀ : Term m} {V₀′ : Term n}
  {W : Term m} {W′ : Term n}
  → Close T T′ (λ X Y → X ≐ V₀ ∧ Y ≐ V₀′) W W′ → ∥ IdWrap T V₀ W ∥
close→wrap (base (refl , _)) = ∣ unwrapped ∣
close→wrap (wrapL s h) = ∥wrap∥ (close→wrap h) s
close→wrap (wrapR s h) = close→wrap h

-- at an atomic type no identity wrapper is inert
noStep : ∀ {T : Ty m} {V W : Term m} → Atom T → IdStep T V W → ⊥
noStep (＇ X) (id-↦ () rc rd)
noStep (＇ X) (id-∀ () rc)
noStep (＇ X) (id-↦↑ () c d)
noStep (＇ X) (id-∀↑ () c)
noStep (＇ X) (id-↦↓ () c d)
noStep (＇ X) (id-∀↓ () c)
noStep (‵ ι) (id-↦ () rc rd)
noStep (‵ ι) (id-∀ () rc)
noStep (‵ ι) (id-↦↑ () c d)
noStep (‵ ι) (id-∀↑ () c)
noStep (‵ ι) (id-↦↓ () c d)
noStep (‵ ι) (id-∀↓ () c)
noStep ★ (id-↦ () rc rd)
noStep ★ (id-∀ () rc)
noStep ★ (id-↦↑ () c d)
noStep ★ (id-∀↑ () c)
noStep ★ (id-↦↓ () c d)
noStep ★ (id-∀↓ () c)

wrap-atom : ∀ {T : Ty m} {V W : Term m} → Atom T → IdWrap T V W → W ≐ V
wrap-atom a unwrapped = refl
wrap-atom a (wrapped h s) = absurdₚ (noStep a s)

wkAtom : ∀ {m} {A : Ty 0} → Atom A → Atom (wkTy (0≼ m) A)
wkAtom (‵ ι) = ‵ ι
wkAtom ★ = ★

------------------------------------------------------------------------
-- The bind lemma at an application, and values in the empty world
------------------------------------------------------------------------

Cont-appV : ∀ k (w : World k m n) (ρ : Interp Δ m n) {A B}
  {V : Term m} {V′ : Term n} (v : Value V) (v′ : Value V′)
  → 𝒱 k w ρ A V V′ → Cont k w ρ (A ⇒ B) B (app₁ V) (app₁ V′)
Cont-appV zero w ρ v v′ h = tt
Cont-appV (suc k) w ρ {A} v v′ h =
  up (λ {m₁} {n₁} w₁ e F F′ f f′ hF →
       ℰ-bind (suc k) (app₂ F f) (app₂ F′ f′)
         (ℰ-val (suc k) (renameᵗᵐ-preserves-Value _ v)
           (renameᵗᵐ-preserves-Value _ v′) (mono𝒱 (suc k) e ρ A h))
         (Cont-app₂ (suc k) w₁ _ f f′ hF))
  , Cont-appV k ⌊ w ⌋ ρ v v′ (𝒱-down A h)

bind-app : ∀ {k} {w : World k m n} {ρ : Interp Δ m n}
  {A B : Ty Δ} {L : Term m} {L′ : Term n} {V : Term m} {V′ : Term n}
  → ℰ k w ρ (A ⇒ B) L L′ → Value V → Value V′ → 𝒱 k w ρ A V V′
  → ℰ k w ρ B (L · V) (L′ · V′)
bind-app {k = k} {w = w} {ρ} hL v v′ h =
  ℰ-bind k (app₁ _) (app₁ _) hL (Cont-appV k w ρ v v′ h)

-- the empty world is the only world with empty stores
world∅ : ∀ {j} (w : World j 0 0) → w ≡ ∅ʷ
world∅ (world [] wf-[] bnd-[]) = refl
world∅ (world (p ∷ ps) wf (bnd-∷ l l′ b)) = ⊥-elim (n≮0 l)

-- a closed value related to itself as an expression is related as a
-- value
val𝒱 : ∀ {A : Ty 0} {F : Term 0} → Value F
  → (∀ k → ℰ k ∅ʷ ∅ᴵ A F F) → ∀ k → 𝒱 k ∅ʷ ∅ᴵ A F F
val𝒱 f hF zero = tt
val𝒱 {A = A} {F} f hF (suc k) with hF (suc k)
val𝒱 {A = A} {F} f hF (suc k) | (val , _ , _) = go (down (val f))
  where
  go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges 0 n′ ] ∃ₚ[ V′ ∈ Term n′ ]
       ∃ₚ[ w′ ∈ World (suc k) 0 n′ ] ∃ₚ[ e ∈ w′ ⊒ ∅ʷ ]
        (∥ F —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc k) w′ (∅ᴵ ↑ᴵ e) A F V′)
    → 𝒱 (suc k) ∅ʷ ∅ᴵ A F F
  go (n′ , χs , V′ , w′ , e , (∣ ↠-refl ∣ , _ , rel)) =
    substₚ (λ w₀ → 𝒱 (suc k) w₀ ∅ᴵ A F F) (world∅ w′) rel
  go (n′ , χs , V′ , w′ , e , (∣ ↠-step s r ∣ , _ , rel)) =
    absurdₚ (value-no-step f s)

------------------------------------------------------------------------
-- The free theorem for ∀X. X ⇒ X
------------------------------------------------------------------------

X⇒X : Ty 1
X⇒X = ＇ zero ⇒ ＇ zero

-- V is related to itself at X, read as {(V, V)}
var-single : ∀ {A : Ty 0} {ρ₀ : Interp 0 0 0} (V : Term 0) k
  (w : World k 0 0)
  → 𝒱 k w (ρ₀ ,ᴵ sem A A (single V) (single-kripke V)) (＇ zero) V V
var-single V zero w = tt
var-single V (suc k) w =
  var-single V k ⌊ w ⌋ , base (≐-id V , ≐-id V)

+-suc : ∀ j k → j + suc k ≡ suc (j + k)
+-suc zero k = refl
+-suc (suc j) k = cong suc (+-suc j k)

-- the run, counted
↠→^ : ∀ {m m₁} {M : Term m} {χs : StoreChanges m m₁} {N : Term m₁}
  → M —↠[ χs ] N → Σ ℕ (λ j → M —→^ j [ χs ] N)
↠→^ ↠-refl = zero ,ₛ none
↠→^ (↠-step s r) = suc (proj₁ (↠→^ r)) ,ₛ more s (proj₂ (↠→^ r))

free-id^ : ∀ {j m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ X⇒X → Value F
  → Value V
  → (F ⦂∀ X⇒X [ A ]) · V —→^ j [ χs ] W → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) V) W ∥
free-id^ {j} {F = F} {V} {A} ⊢F f v run w
    with val𝒱 f (closed ⊢F) (suc (j + 0))
free-id^ {j} {F = F} {V} {A} ⊢F f v run w | _ , clause =
  read (adequacy j 0 (sem-at A (single-kripke V) (cong (λ T →
      sem T A R (single-kripke V)) (sym (wkTy-refl A))))
    (substₚ (λ s → ℰ s ∅ʷ ρ X′ L L) (sym (+-suc j 0)) app) run w)
  where
  R = single V
  ρ : Interp 1 0 0
  ρ = ∅ᴵ ↑ᴵ ⊒-refl {w = ∅ʷ {E = Rel (suc (j + 0))}}
    ,ᴵ sem A A R (single-kripke V)
  X′ : Ty 1
  X′ = ＇ zero
  L = (F ⦂∀ X⇒X [ A ]) · V
  inst = down clause ∅ʷ ⊒-refl A A R (single-kripke V)
  app : ℰ (suc (j + 0)) ∅ʷ ρ X′ L L
  app = substₚ (λ M → ℰ (suc (j + 0)) ∅ʷ ρ X′ M M)
    (cong (λ G → (G ⦂∀ X⇒X [ A ]) · V) (renameᵗᵐ-id F))
    (bind-app inst v v (var-single V (suc (j + 0)) ∅ʷ))
  read : ∀ {m₁} {W : Term m₁} → Result R A 0 X′ W
    → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) V) W ∥
  read (result w₁ ρ₁ N′ ∣ sem-at T′ κ eq ∣ (_ , rel)) =
    close→wrap (substₚ (λ E → var 0 w₁ E _ N′) eq rel)

-- if f [A] V returns W, then W is V up to identity wrappers at A
free-id : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ X⇒X → Value F
  → Value V
  → (F ⦂∀ X⇒X [ A ]) · V —↠[ χs ] W → Value W
  → ∥ IdWrap (wkTy (0≼ m₁) A) (wkTm (0≼ m₁) V) W ∥
free-id ⊢F f v run w = free-id^ ⊢F f v (proj₂ (↠→^ run)) w

-- at an atomic type, f [A] V returns V itself
free-id-atom : ∀ {m₁} {χs : StoreChanges 0 m₁} {W : Term m₁}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ X⇒X → Value F → Atom A
  → Value V
  → (F ⦂∀ X⇒X [ A ]) · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m₁) V
free-id-atom ⊢F f a v run w = unwrap (free-id ⊢F f v run w)
  where
  unwrap : ∀ {m₁} {V₀ W : Term m₁}
    → ∥ IdWrap (wkTy (0≼ m₁) _) V₀ W ∥ → W ≐ V₀
  unwrap ∣ h ∣ = wrap-atom (wkAtom a) h
