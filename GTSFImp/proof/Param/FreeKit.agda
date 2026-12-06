{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeKit (res : Resizing) where

-- File Charter:
--   * Generic tools for deriving free theorems from the fundamental
--     theorem (notes/parametricity.md, Section 8), used by
--     `proof.Param.FreeTheorems`.
--   * Relations chosen on paper: `LiftR P` reads a relation P between
--     closed terms as a semantic relation (`Lifted P`: two weakenings of
--     closed terms related by P); two closed values related by P are
--     related at a variable read by `LiftR P` (`var-lift`).
--   * The identity function is related to itself at every `A ⇒ A`
--     (`idRel`).
--   * Type application at an arbitrary entry, for any term related at
--     `∀ C` (`instℰ`): the bind lemma at the frame `tyApp` with the
--     value's `∀` clause (`Cont-tyApp`), and type renaming to keep the
--     outer interpretation.  No value hypothesis on the polymorphic
--     term is needed.
--   * Adequacy: if the left program returns a value, the right one
--     returns a value related at stage 1, and the result's
--     interpretation still reads a chosen variable by R at closed types
--     (`At`, `Result`, `adequate`).
--   * Reading results back: at a variable read by `LiftR P`, closed
--     values related by P up to identity wrappers (`readVar`,
--     `closeLift`); at a base type, the same constant on both sides
--     (`readBase`); for the empty relation, nothing (`readEmpty`).

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; proj₁; proj₂) renaming (_,_ to _,ₛ_)
open import Data.Vec using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

open import Types
open import Consistency using (keep; toRenameᵗ)
open import Primitives using (Const; constTy)
open import CastTerms
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.LR.Frame using (tyApp; app₁; app₂)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (renameᵗᵐ-preserves-Value)
open import proof.Param.Wk
  using (≼-trans; ≼-unique; wkTy-trans; wkTm-trans; ⊒-refl)
open import proof.Param.Mono res using (𝒱-down; mono𝒱; substₚ; ℰ-cong)
open import proof.Param.Expr res
  using (ℰ-val; ℰ-antiL; ℰ-antiR; wkTy-refl; wkᴵ-refl)
open import proof.Param.Bind res using (Cont; ℰ-bind)
open import proof.Param.Compat res using (Cont-app₂)
open import proof.Param.Ren res using (Pt; mkPt; ℰ-ren; annL; annR)
open import proof.Param.Reveal res using (exts-wkL′)
open import proof.Param.RevealR res using (exts-wkR′)
open import proof.Param.CompatTyApp res using (∀-self; keepExt)

open Resizing.Resizing res

private
  variable
    Δ m n : ℕ

------------------------------------------------------------------------
-- Weakenings of closed terms, runs, wrappers at atoms
------------------------------------------------------------------------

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

-- the run, counted
↠→^ : ∀ {m m₁} {M : Term m} {χs : StoreChanges m m₁} {N : Term m₁}
  → M —↠[ χs ] N → Σ ℕ (λ j → M —→^ j [ χs ] N)
↠→^ ↠-refl = zero ,ₛ none
↠→^ (↠-step s r) = suc (proj₁ (↠→^ r)) ,ₛ more s (proj₂ (↠→^ r))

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
-- The bind lemma at an application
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

------------------------------------------------------------------------
-- Relations between closed terms
------------------------------------------------------------------------

-- two weakenings of closed terms related by P
Lifted : (Term 0 → Term 0 → Prop) → Term m → Term n → Prop
Lifted {m = m} {n = n} P W W′ =
  ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
    (P V V′ ∧ W ≐ wkTm (0≼ m) V ∧ W′ ≐ wkTm (0≼ n) V′)

LiftR : (Term 0 → Term 0 → Prop) → SemRel
LiftR P k w T T′ = Lifted P

LiftR-kripke : ∀ P → Kripke (LiftR P)
LiftR-kripke P k e (V , V′ , p , refl , refl) =
  V , V′ , p , ≐-wk V (leL e) , ≐-wk V′ (leR e)

liftE : (A A′ : Ty 0) → (Term 0 → Term 0 → Prop) → Entry 0 0
liftE A A′ P = sem A A′ (LiftR P) (LiftR-kripke P)

var-lift : ∀ (P : Term 0 → Term 0 → Prop) {V V′ : Term 0} → P V V′
  → ∀ k (w : World k 0 0) (ρ : Interp Δ 0 0) (i : Fin Δ) {T T′}
  → lookup ρ i ≡ sem T T′ (LiftR P) (LiftR-kripke P)
  → 𝒱 k w ρ (＇ i) V V′
var-lift P p zero w ρ i eq = tt
var-lift P {V} {V′} p (suc k) w ρ i eq =
  var-lift P p k ⌊ w ⌋ ρ i eq
  , substₚ (λ E → var k w E V V′) (sym eq)
      (base (V , V′ , p , ≐-id V , ≐-id V′))

------------------------------------------------------------------------
-- The identity function
------------------------------------------------------------------------

idRel : ∀ k (w : World k m n) (ρ : Interp Δ m n) (A : Ty Δ)
  → 𝒱 k w ρ (A ⇒ A) (ƛ (` 0)) (ƛ (` 0))
idRel zero w ρ A = tt
idRel (suc k) w ρ A =
  idRel k ⌊ w ⌋ ρ A
  , up (λ {_} {_} w′ e W W′ v v′ h →
      ℰ-antiL k (pure-step (β v))
        (ℰ-antiR k ⊒-refl (↠-step (pure-step (β v′)) ↠-refl)
          (ℰ-cong (sym (wkᴵ-refl (ρ ↑ᴵ e))) refl refl
            (ℰ-val k v v′ (𝒱-down A h)))))

------------------------------------------------------------------------
-- Type application at an arbitrary entry
------------------------------------------------------------------------

Cont-tyApp : ∀ k (w : World k m n) (ρ : Interp Δ m n) (E : Entry m n)
  (C : Ty (suc Δ))
  → Cont k w (ρ ,ᴵ E) (`∀ (renameᵗ (extᵗ suc) C)) C
      (tyApp (substᵗ (extsᵗ (σL ρ)) C) (entryL E))
      (tyApp (substᵗ (extsᵗ (σR ρ)) C) (entryR E))
Cont-tyApp zero w ρ E C = tt
Cont-tyApp (suc k) w ρ (sem T T′ R κ) C =
  up (λ {_} {_} w₁ e V V′ v v′ h →
       ℰ-cong refl
         (cong (λ D → V ⦂∀ D [ wkTy (leL e) T ]) (eqL e))
         (cong (λ D → V′ ⦂∀ D [ wkTy (leR e) T′ ]) (eqR e))
         (snd (ℰ-ren (suc k) (extᵗ suc) (ptE e) C)
           (∀-self k h (wkTy (leL e) T) (wkTy (leR e) T′) R κ)))
  , Cont-tyApp k ⌊ w ⌋ ρ (sem T T′ R κ) C
  where
  E = sem T T′ R κ
  ptE : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → Pt (extᵗ suc) ((ρ ,ᴵ E) ↑ᴵ e)
        ((ρ ,ᴵ E) ↑ᴵ e ,ᴵ sem (wkTy (leL e) T) (wkTy (leR e) T′) R κ)
  ptE e = mkPt f
    where
    f : ∀ X → _
    f zero = refl
    f (suc X) = refl
  pt : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → Pt suc (ρ ↑ᴵ e) ((ρ ,ᴵ E) ↑ᴵ e)
  pt e = mkPt (λ X → refl)
  eqL : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (extsᵗ (σL ((ρ ,ᴵ E) ↑ᴵ e))) (renameᵗ (extᵗ suc) C)
      ≡ renameᵗ (toRenameᵗ (keep (emb (leL e))))
          (substᵗ (extsᵗ (σL ρ)) C)
  eqL e = trans (sym (annL suc (pt e) C))
    (trans (sym (exts-wkL′ (leL e) (leR e) ρ C)) (keepExt (leL e) _))
  eqR : ∀ {m₁ n₁} {w₁ : World (suc k) m₁ n₁} (e : w₁ ⊒ w)
    → substᵗ (extsᵗ (σR ((ρ ,ᴵ E) ↑ᴵ e))) (renameᵗ (extᵗ suc) C)
      ≡ renameᵗ (toRenameᵗ (keep (emb (leR e))))
          (substᵗ (extsᵗ (σR ρ)) C)
  eqR e = trans (sym (annR suc (pt e) C))
    (trans (sym (exts-wkR′ (leL e) (leR e) ρ C)) (keepExt (leR e) _))

-- a term related at ∀ C, instantiated at the types of any entry
instℰ : ∀ k {w : World k m n} (ρ : Interp Δ m n) (E : Entry m n)
  {C : Ty (suc Δ)} {M : Term m} {M′ : Term n}
  → ℰ k w ρ (`∀ C) M M′
  → ℰ k w (ρ ,ᴵ E) C
      (M ⦂∀ substᵗ (extsᵗ (σL ρ)) C [ entryL E ])
      (M′ ⦂∀ substᵗ (extsᵗ (σR ρ)) C [ entryR E ])
instℰ k {w = w} ρ E {C} h =
  ℰ-bind k (tyApp _ _) (tyApp _ _)
    (fst (ℰ-ren k suc (mkPt (λ X → refl)) (`∀ C)) h)
    (Cont-tyApp k w ρ E C)

------------------------------------------------------------------------
-- Adequacy
------------------------------------------------------------------------

-- the variable i is read by R at the closed types A₀, A₀′, weakened
record At (R : SemRel) (κ : Kripke R) (A₀ A₀′ : Ty 0) (i : Fin Δ)
    {m n} (ρ : Interp Δ m n) : Set₁ where
  constructor at
  field
    eq : lookup ρ i ≡ sem (wkTy (0≼ m) A₀) (wkTy (0≼ n) A₀′) R κ

wk0 : ∀ {a b} (p : a ≼ b) (A : Ty 0) → wkTy p (wkTy (0≼ a) A) ≡ wkTy (0≼ b) A
wk0 {a} {b} p A =
  trans (wkTy-trans (0≼ a) p A)
    (cong (λ r → wkTy r A) (≼-unique (≼-trans (0≼ a) p) (0≼ b)))

At-wk : ∀ {R κ A₀ A₀′} {i : Fin Δ} {m′ n′} (p : m ≼ m′) (q : n ≼ n′)
  (ρ : Interp Δ m n)
  → At R κ A₀ A₀′ i ρ → At R κ A₀ A₀′ i (wkᴵ p q ρ)
At-wk {R = R} {κ} {A₀} {A₀′} {i} p q ρ (at eq) =
  at (trans (lookup-map i (wkEntry p q) ρ)
       (trans (cong (wkEntry p q) eq)
         (cong₂ (λ T T′ → sem T T′ R κ) (wk0 p A₀) (wk0 q A₀′))))

At-step : ∀ {R κ A₀ A₀′} {i : Fin Δ} {m₁} (χ : StoreChange m m₁)
  (ρ : Interp Δ m n)
  → At R κ A₀ A₀′ i ρ → At R κ A₀ A₀′ i (stepᴵ χ ρ)
At-step keep ρ s = s
At-step (bind A) ρ s = At-wk (≼-step ≼-refl) ≼-refl ρ s

At-0 : ∀ {R κ A₀ A₀′} {i : Fin Δ} (ρ : Interp Δ 0 0)
  → lookup ρ i ≡ sem A₀ A₀′ R κ → At R κ A₀ A₀′ i ρ
At-0 {R = R} {κ} {A₀} {A₀′} ρ eq =
  at (trans eq
    (cong₂ (λ T T′ → sem T T′ R κ) (sym (wkTy-refl A₀))
      (sym (wkTy-refl A₀′))))

-- the left program returned N; the right one returns a related N′
data Result (R : SemRel) (κ : Kripke R) (A₀ A₀′ : Ty 0) (i : Fin Δ)
    (A : Ty Δ) {m₁ n} (N : Term m₁) (M′ : Term n) : Prop₁ where
  result : ∀ {n₁} (χs′ : StoreChanges n n₁) (w₁ : World 1 m₁ n₁)
    (ρ₁ : Interp Δ m₁ n₁) (N′ : Term n₁)
    → ∥ M′ —↠[ χs′ ] N′ ∥ → ∥ Value N′ ∥ → ∥ At R κ A₀ A₀′ i ρ₁ ∥
    → 𝒱 1 w₁ ρ₁ A N N′ → Result R κ A₀ A₀′ i A N M′

adequacy : ∀ {R κ A₀ A₀′} {i : Fin Δ} j {m₁} {w : World (j + 1) m n}
  {ρ : Interp Δ m n} {A : Ty Δ} {M : Term m} {M′ : Term n}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → At R κ A₀ A₀′ i ρ
  → ℰ (j + 1) w ρ A M M′
  → M —→^ j [ χs ] N → Value N
  → Result R κ A₀ A₀′ i A N M′
adequacy zero s (val , _ , _) none v with down (val v)
adequacy zero s (val , _ , _) none v
  | n′ , χs′ , V′ , w′ , e , (r , v′ , rel) =
  result χs′ w′ _ V′ r v′ ∣ At-wk (leL e) (leR e) _ s ∣ rel
adequacy (suc j) s (_ , _ , step) (more {χ = χ} st ss) v =
  adequacy j (At-step χ _ s) (step χ _ st) ss v

adequate : ∀ {R κ A₀ A₀′} {i : Fin Δ} {ρ : Interp Δ 0 0} {A : Ty Δ}
  {M M′ : Term 0} {m₁} {χs : StoreChanges 0 m₁} {N : Term m₁}
  → At R κ A₀ A₀′ i ρ
  → (∀ k → ℰ k ∅ʷ ρ A M M′)
  → M —↠[ χs ] N → Value N
  → Result R κ A₀ A₀′ i A N M′
adequate s h run v =
  adequacy (proj₁ (↠→^ run)) s (h _) (proj₂ (↠→^ run)) v

------------------------------------------------------------------------
-- Reading results back
------------------------------------------------------------------------

-- W and W′ are closed values related by P, up to identity wrappers
UpTo : (Term 0 → Term 0 → Prop) → Ty m → Ty n → Term m → Term n → Prop
UpTo {m = m} {n = n} P T T′ W W′ =
  ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
    (P V V′ ∧ ∥ IdWrap T (wkTm (0≼ m) V) W ∥
     ∧ ∥ IdWrap T′ (wkTm (0≼ n) V′) W′ ∥)

upL : ∀ {P} {T : Ty m} {T′ : Ty n} {W W₂ : Term m} {W′ : Term n}
  → IdStep T W W₂ → UpTo P T T′ W W′ → UpTo P T T′ W₂ W′
upL s (V , V′ , p , ∣ iw ∣ , iw′) = V , V′ , p , ∣ wrapped iw s ∣ , iw′

upR : ∀ {P} {T : Ty m} {T′ : Ty n} {W : Term m} {W′ W₂′ : Term n}
  → IdStep T′ W′ W₂′ → UpTo P T T′ W W′ → UpTo P T T′ W W₂′
upR s (V , V′ , p , iw , ∣ iw′ ∣) = V , V′ , p , iw , ∣ wrapped iw′ s ∣

closeLift : ∀ {P} {T : Ty m} {T′ : Ty n} {W : Term m} {W′ : Term n}
  → Close T T′ (Lifted P) W W′ → UpTo P T T′ W W′
closeLift (base (V , V′ , p , refl , refl)) =
  V , V′ , p , ∣ unwrapped ∣ , ∣ unwrapped ∣
closeLift (wrapL s h) = upL s (closeLift h)
closeLift (wrapR s h) = upR s (closeLift h)

-- the right program returns W′, and W, W′ are related by P up to
-- identity wrappers at A, A′
Out : (Term 0 → Term 0 → Prop) → (A A′ : Ty 0) {m₁ : ℕ} → Term m₁
  → Term 0 → Prop
Out P A A′ {m₁} W M′ =
  ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges 0 n₁ ] ∃ₚ[ W′ ∈ Term n₁ ]
    (∥ M′ —↠[ χs′ ] W′ ∥ ∧ ∥ Value W′ ∥
     ∧ UpTo P (wkTy (0≼ m₁) A) (wkTy (0≼ n₁) A′) W W′)

readVar : ∀ {P A₀ A₀′} {i : Fin Δ} {m₁} {N : Term m₁} {M′ : Term 0}
  → Result (LiftR P) (LiftR-kripke P) A₀ A₀′ i (＇ i) N M′
  → Out P A₀ A₀′ N M′
readVar {i = i} {N = N}
    (result χs′ w₁ ρ₁ N′ r v′ ∣ at eq ∣ (_ , rel)) =
  _ , χs′ , N′ , r , v′ ,
    closeLift (substₚ (λ E → var 0 w₁ E N N′) eq rel)

-- an equation moves the end of a run
≐-run : ∀ {n₁} {M′ : Term n} {χs : StoreChanges n n₁} {N K : Term n₁}
  → N ≐ K → ∥ M′ —↠[ χs ] N ∥ → ∥ M′ —↠[ χs ] K ∥
≐-run refl r = r

readBase : ∀ {R κ A₀ A₀′} {i : Fin Δ} {ι} {m₁} {N : Term m₁}
  {M′ : Term n}
  → Result R κ A₀ A₀′ i (‵ ι) N M′
  → ∃ₚ[ κ′ ∈ Const ]
      (N ≐ $ κ′ ∧ constTy {0} κ′ ≐ ‵ ι
       ∧ ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ]
           ∥ M′ —↠[ χs′ ] $ κ′ ∥)
readBase (result χs′ w₁ ρ₁ N′ r v′ s (_ , (κ′ , eN , eN′ , eι))) =
  κ′ , eN , eι , _ , χs′ , ≐-run eN′ r

-- the empty relation relates nothing, even up to wrappers
closeEmpty : ∀ {T : Ty m} {T′ : Ty n} {W : Term m} {W′ : Term n}
  → Close T T′ (Lifted (λ _ _ → ⊥ₚ)) W W′ → ⊥ₚ
closeEmpty (base (V , V′ , () , _))
closeEmpty (wrapL s h) = closeEmpty h
closeEmpty (wrapR s h) = closeEmpty h

readEmpty : ∀ {A₀ A₀′} {i : Fin Δ} {m₁} {N : Term m₁} {M′ : Term n}
  → Result (LiftR (λ _ _ → ⊥ₚ)) (LiftR-kripke (λ _ _ → ⊥ₚ)) A₀ A₀′ i
      (＇ i) N M′
  → ⊥ₚ
readEmpty {N = N} (result χs′ w₁ ρ₁ N′ r v′ ∣ at eq ∣ (_ , rel)) =
  closeEmpty (substₚ (λ E → var 0 w₁ E N N′) eq rel)
