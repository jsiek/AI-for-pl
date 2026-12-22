{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeKit (res : Resizing) where

-- File Charter:
--   * Tools for deriving free theorems from the fundamental theorem
--     (notes/parametricity.md, Section 9), used by
--     `proof.Param.FreeTheorems`.
--   * `𝒪 k Q M M′`: if the left program returns a value within k
--     steps, the right one returns a value, and Q holds of the two.  A
--     free theorem's conclusion is such a Q, read off by `adequate`.
--     `𝒪` has `ℰ`'s shape with a postcondition in place of `𝒱`.
--   * `𝒪-frame`: a program in a frame, from its hole.  `ℰ-𝒪`: from `ℰ`,
--     when every pair of related values satisfies Q at worlds that keep
--     an invariant (`Keep`, `Hyp`).
--   * Applications: a related function applied (`appℰ`, `idArgℰ`), and
--     a function proxy applied (`apply𝒪`).
--   * Reflexive proxies (`Refl⇝`: `id` at atoms, `↦`, `∀ᶜ`), values
--     under them (`IdWrap`), the generated coercions that are
--     reflexive (`refl-gen`), and the steps they take (`refl𝒪`).
--   * The chosen relation of a binder's pair (`Chosen A A′ P`): sealed
--     at the closed types A, A′, with payloads related by P.  `At X`
--     pins variable X to the pair.
--   * `binder𝒪`: the binder `να:=A. F α ⟨c⟩` at the chosen relation:
--     the value's `∀` clause at the new pair, then the coercion's
--     reveal, given as a hypothesis on related values (`Reveal`).
--   * The reveal's pieces: a seal makes a value related at the pair
--     (`seal𝒱`); an unseal opens it (`unseal𝒪`, `unsealAt`); a proxy
--     that seals its argument, applied (`applySeal`, `sealApp`); the
--     identity wrapped in `α♭ ↦ α♯` is related at `X ⇒ X` (`idWrap𝒱`).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (suc-injective; _≟_)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to _,ₛ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Vec using ([]; _∷_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
open import Reduction
open import Determinism using (det; det-↠-value)
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res
  using (wkF; plug-wkF-∘; plug-wkF-refl; stepW⊒; stepW⊒-ρ)
open import proof.Param.Pairs res
  using (SemRel; Kripke; restrictS; PairIn-⌊⌋; pair-unique)
open import proof.Param.PlugInv
  using (plug-val; plug-blame; plug-step; plug-inv; plug-value)
open import proof.Param.CastLemma res using (sealUnseal)
open import proof.LR.Frame
  using (Frame; plug; renameFrame; app₁; cast; bodyν)
open import proof.LR.FrameProps using (frame-step; frame-blame; frame-↠)
open import proof.LR.Steps using (_—→^_[_]_; none; more; embedᶜ; embedᶜˢ)
open import proof.LR.Guarantee using (↠→^)
open import proof.Reduction using (composeReduction; _++χ_)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TermRename using (renameᵗᵐ-id; castPacked; rename⇝-∘)
open import proof.TypeInTermSubst
  using (renameᵗ-id; renameᵗᵐ-preserves-Value)

open Resizing.Resizing res

private
  variable
    Δ j k m n m′ n′ : ℕ

------------------------------------------------------------------------
-- Results related by a postcondition
------------------------------------------------------------------------

Post : Set₁
Post = ℕ → ∀ {m n} → Term m → Term n → Prop

𝒪 : ℕ → Post → Term m → Term n → Prop
𝒪 zero Q M M′ = ⊤ₚ
𝒪 {m = m} {n = n} (suc k) Q M M′ =
  (Value M → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
     (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ Q (suc k) M V′))
  ∧ (∀ {m₁} (χ : StoreChange m m₁) (N : Term m₁) → M —→[ χ ] N
     → 𝒪 k Q N M′)

𝒪-val : ∀ k {Q : Post} {V : Term m} {V′ : Term n} → Value V → Value V′
  → Q k V V′ → 𝒪 k Q V V′
𝒪-val zero v v′ q = tt
𝒪-val (suc k) v v′ q =
  (λ _ → _ , ([] , (_ , (∣ ↠-refl ∣ , (∣ v′ ∣ , q)))))
  , (λ χ N s → absurdₚ (value-no-step v s))

𝒪-antiL : ∀ {k Q} {M : Term m} {M′ : Term n} {m₁} {χ : StoreChange m m₁}
  {N : Term m₁} → M —→[ χ ] N → 𝒪 k Q N M′ → 𝒪 (suc k) Q M M′
𝒪-antiL {k = k} {Q} {M′ = M′} s h =
  (λ v → absurdₚ (value-no-step v s))
  , (λ χ′ N′ s′ →
      substₚ (λ t → 𝒪 k Q (proj₂ (proj₂ t)) M′) (det s s′) h)

𝒪-antiR : ∀ k {Q} {M : Term m} {M′ : Term n} {n₁} {χs : StoreChanges n n₁}
  {M″ : Term n₁} → M′ —↠[ χs ] M″ → 𝒪 k Q M M″ → 𝒪 k Q M M′
𝒪-antiR zero r h = tt
𝒪-antiR (suc k) {χs = χs} r (val , st) =
  (λ v → go (val v)) , (λ χ N s → 𝒪-antiR k r (st χ N s))
  where
  go : ∀ {P : ∀ {n₂} → Term n₂ → Prop}
    → ∃ₚ[ n₂ ∈ ℕ ] ∃ₚ[ ψs ∈ StoreChanges _ n₂ ] ∃ₚ[ V′ ∈ Term n₂ ]
        (∥ _ —↠[ ψs ] V′ ∥ ∧ P V′)
    → ∃ₚ[ n₂ ∈ ℕ ] ∃ₚ[ ψs ∈ StoreChanges _ n₂ ] ∃ₚ[ V′ ∈ Term n₂ ]
        (∥ _ —↠[ ψs ] V′ ∥ ∧ P V′)
  go (n₂ , (ψs , (V′ , (∣ r′ ∣ , p)))) =
    n₂ , (χs ++χ ψs , (V′ , (∣ composeReduction r r′ ∣ , p)))

-- the right program's result, with P₁ turned into P₂
reachMap : ∀ {M′ : Term n} {P₁ P₂ : ∀ {n₁} → Term n₁ → Prop}
  → (∀ {n₁} {V′ : Term n₁} → P₁ V′ → P₂ V′)
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ P₁ V′)
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges n n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ P₂ V′)
reachMap f (n₁ , (χs , (V′ , (r , (v′ , q))))) =
  n₁ , (χs , (V′ , (r , (v′ , f q))))

𝒪-map : ∀ k {Q₁ Q₂ : Post}
  → (∀ j {m n} {W : Term m} {W′ : Term n} → Q₁ j W W′ → Q₂ j W W′)
  → {M : Term m} {M′ : Term n} → 𝒪 k Q₁ M M′ → 𝒪 k Q₂ M M′
𝒪-map zero f h = tt
𝒪-map (suc k) f (val , st) =
  (λ v → reachMap (f (suc k)) (val v))
  , (λ χ N s → 𝒪-map k f (st χ N s))

-- a postcondition that holds one stage down
Down : Post → Prop
Down Q = ∀ j {m n} {W : Term m} {W′ : Term n} → Q (suc j) W W′ → Q j W W′

𝒪-down : ∀ k {Q} → Down Q → {M : Term m} {M′ : Term n}
  → 𝒪 (suc k) Q M M′ → 𝒪 k Q M M′
𝒪-down zero dq h = tt
𝒪-down (suc k) dq (val , st) =
  (λ v → reachMap (dq (suc k)) (val v))
  , (λ χ N s → 𝒪-down k dq (st χ N s))

-- a left step, at any stage
𝒪-stepL : ∀ k {Q} → Down Q → ∀ {M : Term m} {M′ : Term n} {m₁}
  {χ : StoreChange m m₁} {N : Term m₁}
  → M —→[ χ ] N → 𝒪 k Q N M′ → 𝒪 k Q M M′
𝒪-stepL zero dq s h = tt
𝒪-stepL (suc k) dq s h = 𝒪-antiL s (𝒪-down k dq h)

𝒪-cong : ∀ {k Q} {M₁ M₂ : Term m} {M₁′ M₂′ : Term n}
  → M₁ ≡ M₂ → M₁′ ≡ M₂′ → 𝒪 k Q M₁ M₁′ → 𝒪 k Q M₂ M₂′
𝒪-cong refl refl h = h

blameStuck : ∀ {m₁} {χ : StoreChange m m₁} {N : Term m₁}
  → blame —→[ χ ] N → ⊥
blameStuck (pure-step ())

𝒪-blame : ∀ k {Q} {M′ : Term n} → 𝒪 {m = m} k Q blame M′
𝒪-blame zero = tt
𝒪-blame (suc k) = (λ ()) , (λ χ N s → absurdₚ (blameStuck s))

-- the left program returned a value after j steps
𝒪-adequate : ∀ j i {Q} {M : Term m} {M′ : Term n} {m₁}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → 𝒪 (suc (j + i)) Q M M′ → M —→^ j [ χs ] N → Value N
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥ ∧ Q (suc i) N N′)
𝒪-adequate zero i (val , st) none v = val v
𝒪-adequate (suc j) i (val , st) (more s ss) v =
  𝒪-adequate j i (st _ _ s) ss v

-- the left program returned a value: the right one does, and Q holds,
-- at any stage
adequate : ∀ i {Q} {M : Term m} {M′ : Term n} {m₁}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → (∀ k → 𝒪 k Q M M′) → M —↠[ χs ] N → Value N
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥ ∧ Q (suc i) N N′)
adequate i h r v with ↠→^ r
adequate i h r v | j ,ₛ r′ = 𝒪-adequate j i (h (suc (j + i))) r′ v

------------------------------------------------------------------------
-- Frames
------------------------------------------------------------------------

-- the hole's results, plugged into the frames at their stores
Plug : Frame m → Frame n → Post → Post
Plug K K′ Q j W W′ =
  ∀ p q → 𝒪 j Q (plug (wkF p K) W) (plug (wkF q K′) W′)

Plug-down : ∀ {K : Frame m} {K′ : Frame n} {Q} → Down Q
  → Down (Plug K K′ Q)
Plug-down dq j h p q = 𝒪-down j dq (h p q)

𝒪-frame : ∀ k {Q} (K : Frame m) (K′ : Frame n) {M M′}
  → 𝒪 k (Plug K K′ Q) M M′ → 𝒪 k Q (plug K M) (plug K′ M′)
𝒪-frame zero K K′ h = tt
𝒪-frame (suc k) {Q} K K′ {M} {M′} (val , st) =
  (λ v → fst (atValue (plug-value K v)) v) , stepCase
  where
  atValue : Value M → 𝒪 (suc k) Q (plug K M) (plug K′ M′)
  atValue vM = go (val vM)
    where
    go : ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
           (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
            ∧ Plug K K′ Q (suc k) M V′)
      → 𝒪 (suc k) Q (plug K M) (plug K′ M′)
    go (n₁ , (χs , (V′ , (∣ r ∣ , (v′ , pl))))) =
      𝒪-antiR (suc k) frun
        (𝒪-cong (plug-wkF-refl ≼-refl K M) refl (pl ≼-refl (stepsLe χs)))
      where
      frun : plug K′ M′ —↠[ χs ] plug (wkF (stepsLe χs) K′) V′
      frun = subst (λ η → plug K′ M′ —↠[ χs ] plug (renameFrame η K′) V′)
        (embedᶜˢ-emb χs) (frame-↠ K′ r)

  stepCase : ∀ {m₁} (χ : StoreChange _ m₁) (N : Term m₁)
    → plug K M —→[ χ ] N → 𝒪 k Q N (plug K′ M′)
  stepCase χ N s with plug-inv K s
  stepCase χ N s | plug-val vM = snd (atValue vM) χ N s
  stepCase χ N s | plug-blame refl =
    substₚ (λ t → 𝒪 k Q (proj₂ (proj₂ t)) (plug K′ M′))
      (det (frame-blame K) s) (𝒪-blame k)
  stepCase χ N s | plug-step {χ = χ₀} {M₁ = M₁} sM =
    substₚ (λ t → 𝒪 k Q (proj₂ (proj₂ t)) (plug K′ M′))
      (det (frame-step K sM) s)
      (𝒪-frame k (renameFrame (embedᶜ χ₀) K) K′ (𝒪-map k conv (st χ₀ M₁ sM)))
    where
    conv : ∀ j {m n} {W : Term m} {W′ : Term n}
      → Plug K K′ Q j W W′ → Plug (renameFrame (embedᶜ χ₀) K) K′ Q j W W′
    conv j {W = W} f p q =
      𝒪-cong
        (sym (trans (cong (λ η → plug (wkF p (renameFrame η K)) W)
                       (embedᶜ-emb χ₀))
               (plug-wkF-∘ (stepLe χ₀) p (≼-trans (stepLe χ₀) p) K W)))
        refl (f (≼-trans (stepLe χ₀) p) q)

-- a function proxy steps: `V ⟨c ↦ d⟩ · W —→ (V · W⟨c⟩)⟨d⟩` on each side
β⇒𝒪 : ∀ j {Q} {V W : Term m} {V′ W′ : Term n}
  {μ μ′ A₁ A₁′ B₁ B₁′ A₂ A₂′ B₂ B₂′}
  {c : flipᵐ μ ⊢ A₁′ ⇝ A₁} {d : μ ⊢ B₁ ⇝ B₁′}
  {c′ : flipᵐ μ′ ⊢ A₂′ ⇝ A₂} {d′ : μ′ ⊢ B₂ ⇝ B₂′}
  → Value V → Value V′ → Value W → Value W′
  → 𝒪 j Q ((V · (W ⟨ c ⟩)) ⟨ d ⟩) ((V′ · (W′ ⟨ c′ ⟩)) ⟨ d′ ⟩)
  → 𝒪 (suc j) Q ((V ⟨ c ↦ d ⟩) · W) ((V′ ⟨ c′ ↦ d′ ⟩) · W′)
β⇒𝒪 j u u′ va va′ h =
  𝒪-antiL (pure-step (β-⇒ u va))
    (𝒪-antiR j (↠-step (pure-step (β-⇒ u′ va′)) ↠-refl) h)

------------------------------------------------------------------------
-- From the relation, at worlds that keep an invariant
------------------------------------------------------------------------

-- an invariant of worlds and interpretations, kept by `ℰ`'s steps
record Keep (Δ : ℕ) : Set₂ where
  field
    inv : ∀ j {m n} → World j m n → Interp Δ m n → Set₁
    inv-⌊⌋ : ∀ {j m n} {w : World (suc j) m n} {ρ : Interp Δ m n}
      → inv (suc j) w ρ → inv j ⌊ w ⌋ ρ
    inv-⊒ : ∀ {j m n m′ n′} {w : World j m n} {w′ : World j m′ n′}
      {ρ : Interp Δ m n} (e : w′ ⊒ w) → inv j w ρ → inv j w′ (ρ ↑ᴵ e)

open Keep public

⊤K : Keep Δ
⊤K = record { inv = λ _ _ _ → ⊤₁ ; inv-⌊⌋ = λ _ → tt₁ ; inv-⊒ = λ _ _ → tt₁ }

_⊗_ : Keep Δ → Keep Δ → Keep Δ
K ⊗ K′ = record
  { inv = λ j w ρ → inv K j w ρ × inv K′ j w ρ
  ; inv-⌊⌋ = λ {w = w} i →
      inv-⌊⌋ K {w = w} (proj₁ i) ,ₛ inv-⌊⌋ K′ {w = w} (proj₂ i)
  ; inv-⊒ = λ e i → inv-⊒ K e (proj₁ i) ,ₛ inv-⊒ K′ e (proj₂ i)
  }

-- related values at A satisfy Q, at worlds that keep K's invariant
Hyp : Keep Δ → Ty Δ → Post → Prop₁
Hyp {Δ} K A Q = ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n}
  → inv K j w ρ → ∀ {V V′} → Value V → Value V′ → 𝒱 j w ρ A V V′
  → Q j V V′

ℰ-𝒪 : (K : Keep Δ) {A : Ty Δ} {Q : Post} → Hyp K A Q
  → ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} {M M′}
  → inv K k w ρ → ℰ k w ρ A M M′ → 𝒪 k Q M M′
ℰ-𝒪 K hyp zero i h = tt
ℰ-𝒪 K {A} {Q} hyp (suc k) {w = w} {ρ} {M} {M′} i (val , (bl , st)) =
  (λ v → go v (down (val v)))
  , (λ χ N s →
      ℰ-𝒪 K hyp k
        (subst (inv K k (stepW χ ⌊ w ⌋)) (stepW⊒-ρ χ ⌊ w ⌋ ρ)
          (inv-⊒ K (stepW⊒ χ ⌊ w ⌋) (inv-⌊⌋ K {w = w} i)))
        (st χ N s))
  where
  go : Value M
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
      ∃ₚ[ w′ ∈ World (suc k) _ n′ ] ∃ₚ[ e ∈ w′ ⊒ w ]
        (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc k) w′ (ρ ↑ᴵ e) A M V′)
    → ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n′ ] ∃ₚ[ V′ ∈ Term n′ ]
        (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ Q (suc k) M V′)
  go v (n′ , (χs , (V′ , (w′ , (e , (r , (∣ v′ ∣ , rel))))))) =
    n′ , (χs , (V′ , (r , (∣ v′ ∣ , hyp (suc k) (inv-⊒ K e i) v v′ rel))))

------------------------------------------------------------------------
-- Applications
------------------------------------------------------------------------

-- a related function, applied to a related argument
appℰ : ∀ j {w : World j m n} {ρ : Interp Δ m n} {D B : Ty Δ} {U U′ W W′}
  → 𝒱 j w ρ (D ⇒ B) U U′ → Value W → Value W′ → 𝒱 j w ρ D W W′
  → ℰ j w ρ B (U · W) (U′ · W′)
appℰ zero h vW vW′ hW = tt
appℰ (suc j) {w = w} {ρ} {D} {U = U} {U′} (h₀ , hf) vW vW′ hW =
  ℰ-cong (wkᴵ-refl ρ) (cong (_· _) (renameᵗᵐ-id U))
    (cong (_· _) (renameᵗᵐ-id U′))
    (down hf w (⊒-refl {w = w}) _ _ vW vW′
      (𝒱-cong {k = suc j} {w = w} {A = D} (sym (wkᴵ-refl ρ)) refl refl hW))

-- the argument under an identity proxy, which steps away
idArgℰ : ∀ j {w : World j m n} {ρ : Interp Δ m n} {D B : Ty Δ} {U U′ W W′}
  {μ μ′ T T′} {t : Atom T} {t′ : Atom T′}
  → Value U → Value U′ → 𝒱 j w ρ (D ⇒ B) U U′
  → Value W → Value W′ → 𝒱 j w ρ D W W′
  → ℰ j w ρ B (U · (W ⟨ id {μ = μ} t ⟩)) (U′ · (W′ ⟨ id {μ = μ′} t′ ⟩))
idArgℰ zero u u′ h vW vW′ hW = tt
idArgℰ (suc j) {w = w} {ρ} {D} u u′ h vW vW′ hW =
  ℰ-antiR (suc j) (⊒-refl {w = w})
    (↠-step (ξ-·₂ u′ (pure-step (β-id vW′)) refl) ↠-refl)
    (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
      (ℰ-antiL j (ξ-·₂ u (pure-step (β-id vW)) refl)
        (appℰ j (𝒱-down (D ⇒ _) h) vW vW′ (𝒱-down D hW))))

-- a function proxy, applied: the hole's result in the proxy's
-- codomain frame
apply𝒪 : (K : Keep Δ) {B : Ty Δ} {Q : Post}
  → ∀ j {w : World j m n} {ρ : Interp Δ m n} → inv K j w ρ
  → ∀ {W W′} → Value W → Value W′
  → ∀ {μ μ′ A₁ A₁′ B₁ B₁′ A₂ A₂′ B₂ B₂′}
    {c : flipᵐ μ ⊢ A₁′ ⇝ A₁} {d : μ ⊢ B₁ ⇝ B₁′}
    {c′ : flipᵐ μ′ ⊢ A₂′ ⇝ A₂} {d′ : μ′ ⊢ B₂ ⇝ B₂′}
  → ∀ {a a′} → Value a → Value a′
  → ℰ j w ρ B (W · (a ⟨ c ⟩)) (W′ · (a′ ⟨ c′ ⟩))
  → Hyp K B (Plug (cast d) (cast d′) Q)
  → 𝒪 j Q ((W ⟨ c ↦ d ⟩) · a) ((W′ ⟨ c′ ↦ d′ ⟩) · a′)
apply𝒪 K zero i u u′ va va′ h hres = tt
apply𝒪 K (suc j) {w = w} i u u′ {d = d} {d′ = d′} va va′ h hres =
  β⇒𝒪 j u u′ va va′
    (𝒪-frame j (cast d) (cast d′)
      (ℰ-𝒪 K hres j (inv-⌊⌋ K {w = w} i) (ℰ-down j h)))

------------------------------------------------------------------------
-- Reflexive proxies
------------------------------------------------------------------------

-- a coercion built from `id` at atoms, `↦` and `∀ᶜ`
data Refl⇝ : ∀ {Δ} {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ⇝ B → Set where
  r-id : ∀ {Δ} {μ : Env∼ Δ} {A} {a : Atom A} → Refl⇝ (id {μ = μ} a)
  r-↦ : ∀ {Δ} {μ : Env∼ Δ} {A A′ B B′}
    {c : flipᵐ μ ⊢ A′ ⇝ A} {d : μ ⊢ B ⇝ B′}
    → Refl⇝ c → Refl⇝ d → Refl⇝ (c ↦ d)
  r-∀ : ∀ {Δ} {μ : Env∼ Δ} {A B} {c : extᵐ μ ⊢ A ⇝ B}
    → Refl⇝ c → Refl⇝ (∀ᶜ c)

-- W is V under zero or more reflexive proxies, each of type T ⇝ T
data IdWrap {m} (T : Ty m) (V : Term m) : Term m → Set where
  unwrapped : IdWrap T V V
  wrapped : ∀ {W} {μ : Env∼ m} {S S′} {q : μ ⊢ S ⇝ S′}
    → IdWrap T V W → Refl⇝ q → S ≡ T → S′ ≡ T → IdWrap T V (W ⟨ q ⟩)

Refl-ren : ∀ {Δ Δ′} {μ : Env∼ Δ} {μ′ : Env∼ Δ′} {A B} {c : μ ⊢ A ⇝ B}
  (π : Δ ⇒ʳ Δ′) (eq : ∀ X → μ′ ‼ π X ≡ μ ‼ X)
  → Refl⇝ c → Refl⇝ (rename⇝ {μ′ = μ′} π eq c)
Refl-ren π eq (r-id {a = ＇ X}) = r-id
Refl-ren π eq (r-id {a = ‵ ι}) = r-id
Refl-ren π eq (r-id {a = ★}) = r-id
Refl-ren {μ = μ} {μ′} π eq (r-↦ r s) =
  r-↦ (Refl-ren π (flip-rename-env {μ = μ} {μ′ = μ′} π eq) r)
    (Refl-ren π eq s)
Refl-ren π eq (r-∀ r) = r-∀ (Refl-ren (extᵗ π) (extᵐ-rename π eq) r)

IdWrap-ren : (η : m ↪ᵗ m′) {T : Ty m} {V W : Term m}
  → IdWrap T V W
  → IdWrap (renameᵗ (toRenameᵗ η) T) (renameᵗᵐ η V) (renameᵗᵐ η W)
IdWrap-ren η unwrapped = unwrapped
IdWrap-ren η (wrapped iw r eS eT) =
  wrapped (IdWrap-ren η iw) (Refl-ren _ _ r)
    (cong (renameᵗ (toRenameᵗ η)) eS) (cong (renameᵗ (toRenameᵗ η)) eT)

-- a type with no occurrence of X: the generated coercions at X are
-- reflexive
mutual
  refl-gen : ∀ {Δ Δ′} {μ : Env∼ Δ′} (X : TyVar Δ′) (R : Ty Δ′)
    (π : Δ ⇒ʳ Δ′) (B : Ty Δ) ⦃ md : μ ‼ X ≡ X♯ ⦄
    → (∀ Y → X ≢ π Y)
    → Refl⇝ (〖_,_↑_〗 {μ = μ} X R (renameᵗ π B) ⦃ md ⦄)
  refl-gen X R π (＇ Y) ne with X ≟ π Y
  refl-gen X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
  refl-gen X R π (＇ Y) ne | no _ = r-id
  refl-gen X R π (‵ ι) ne = r-id
  refl-gen X R π ★ ne = r-id
  refl-gen {μ = μ} X R π (A ⇒ B) ⦃ md ⦄ ne =
    r-↦ (refl-con {μ = flipᵐ μ} X R π A ⦃ flip-X♯ μ X md ⦄ ne)
      (refl-gen {μ = μ} X R π B ⦃ md ⦄ ne)
  refl-gen {μ = μ} X R π (`∀ A) ⦃ md ⦄ ne =
    r-∀ (refl-gen {μ = extᵐ μ} (suc X) (⇑ᵗ R) (extᵗ π) A ⦃ md ⦄ (ext≢ ne))

  refl-con : ∀ {Δ Δ′} {μ : Env∼ Δ′} (X : TyVar Δ′) (R : Ty Δ′)
    (π : Δ ⇒ʳ Δ′) (B : Ty Δ) ⦃ md : μ ‼ X ≡ X♯ ⦄
    → (∀ Y → X ≢ π Y)
    → Refl⇝ (makeConceal {μ = μ} X R (renameᵗ π B) ⦃ md ⦄)
  refl-con X R π (＇ Y) ne with X ≟ π Y
  refl-con X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
  refl-con X R π (＇ Y) ne | no _ = r-id
  refl-con X R π (‵ ι) ne = r-id
  refl-con X R π ★ ne = r-id
  refl-con {μ = μ} X R π (A ⇒ B) ⦃ md ⦄ ne =
    r-↦ (refl-gen {μ = flipᵐ μ} X R π A ⦃ flip-X♯ μ X md ⦄ ne)
      (refl-con {μ = μ} X R π B ⦃ md ⦄ ne)
  refl-con {μ = μ} X R π (`∀ A) ⦃ md ⦄ ne =
    r-∀ (refl-con {μ = extᵐ μ} (suc X) (⇑ᵗ R) (extᵗ π) A ⦃ md ⦄ (ext≢ ne))

  ext≢ : ∀ {Δ Δ′} {X : TyVar Δ′} {π : Δ ⇒ʳ Δ′}
    → (∀ Y → X ≢ π Y) → ∀ Y → suc X ≢ extᵗ π Y
  ext≢ ne zero ()
  ext≢ ne (suc Y) eq = ne Y (suc-injective eq)

-- ... and those coercions have the type B on both sides: replacing a
-- variable that the renaming misses changes nothing
replace-fresh : ∀ {Δ Δ′} (X : TyVar Δ′) (R : Ty Δ′) (π : Δ ⇒ʳ Δ′)
  (B : Ty Δ) → (∀ Y → X ≢ π Y) → replaceTy X R (renameᵗ π B) ≡ renameᵗ π B
replace-fresh X R π (＇ Y) ne with X ≟ π Y
replace-fresh X R π (＇ Y) ne | yes eq = ⊥-elim (ne Y eq)
replace-fresh X R π (＇ Y) ne | no _ = refl
replace-fresh X R π (‵ ι) ne = refl
replace-fresh X R π ★ ne = refl
replace-fresh X R π (A ⇒ B) ne =
  cong₂ _⇒_ (replace-fresh X R π A ne) (replace-fresh X R π B ne)
replace-fresh X R π (`∀ A) ne =
  cong `∀ (replace-fresh (suc X) (⇑ᵗ R) (extᵗ π) A (ext≢ ne))

-- a reflexive proxy around a value: a value, or one step away
reflStep : ∀ {μ : Env∼ m} {A B} {q : μ ⊢ A ⇝ B} {a : Term m}
  → Refl⇝ q → Value a → Value (a ⟨ q ⟩) ⊎ (a ⟨ q ⟩ —→ a)
reflStep r-id va = inj₂ (β-id va)
reflStep (r-↦ r s) va = inj₁ (va 《 fun 》)
reflStep (r-∀ r) va = inj₁ (va 《 all 》)

-- reflexive proxies around values in contexts C, C′
refl𝒪 : ∀ k {Q} → Down Q → {C : Term m → Term m} {C′ : Term n → Term n}
  → (∀ {M M₁} → M —→ M₁ → C M —→[ keep ] C M₁)
  → (∀ {M M₁} → M —→ M₁ → C′ M —→[ keep ] C′ M₁)
  → ∀ {T T′ V V′ a a′} {μ μ′ A B A′ B′} {q : μ ⊢ A ⇝ B}
    {q′ : μ′ ⊢ A′ ⇝ B′}
  → Value a → Value a′ → IdWrap T V a → IdWrap T′ V′ a′
  → Refl⇝ q → A ≡ T → B ≡ T → Refl⇝ q′ → A′ ≡ T′ → B′ ≡ T′
  → (∀ {a₁ a₁′} → Value a₁ → Value a₁′ → IdWrap T V a₁
     → IdWrap T′ V′ a₁′ → 𝒪 k Q (C a₁) (C′ a₁′))
  → 𝒪 k Q (C (a ⟨ q ⟩)) (C′ (a′ ⟨ q′ ⟩))
refl𝒪 k dq sC sC′ va va′ iw iw′ r eA eB r′ eA′ eB′ K
  with reflStep r va | reflStep r′ va′
refl𝒪 k dq sC sC′ va va′ iw iw′ r eA eB r′ eA′ eB′ K | inj₁ v | inj₁ v′ =
  K v v′ (wrapped iw r eA eB) (wrapped iw′ r′ eA′ eB′)
refl𝒪 k dq sC sC′ va va′ iw iw′ r eA eB r′ eA′ eB′ K | inj₁ v | inj₂ s′ =
  𝒪-antiR k (↠-step (sC′ s′) ↠-refl) (K v va′ (wrapped iw r eA eB) iw′)
refl𝒪 k dq sC sC′ va va′ iw iw′ r eA eB r′ eA′ eB′ K | inj₂ s | inj₁ v′ =
  𝒪-stepL k dq (sC s) (K va v′ iw (wrapped iw′ r′ eA′ eB′))
refl𝒪 k dq sC sC′ va va′ iw iw′ r eA eB r′ eA′ eB′ K | inj₂ s | inj₂ s′ =
  𝒪-antiR k (↠-step (sC′ s′) ↠-refl) (𝒪-stepL k dq (sC s) (K va va′ iw iw′))

------------------------------------------------------------------------
-- Weakenings of closed types and terms
------------------------------------------------------------------------

≡→≐ : ∀ {ℓ} {X : Set ℓ} {x y : X} → x ≡ y → x ≐ y
≡→≐ refl = refl

wk0 : (p : m ≼ m′) (A : Ty 0) → wkTy p (wkTy (0≼ m) A) ≡ wkTy (0≼ m′) A
wk0 {m = m} {m′} p A =
  trans (wkTy-trans (0≼ m) p A)
    (cong (λ r → wkTy r A) (≼-unique (≼-trans (0≼ m) p) (0≼ m′)))

wk0ᵗᵐ : (p : m ≼ m′) (V : Term 0)
  → wkTm p (wkTm (0≼ m) V) ≡ wkTm (0≼ m′) V
wk0ᵗᵐ {m = m} {m′} p V =
  wkTm-∘ (0≼ m) p (0≼ m′) V

-- a closed type, renamed into any store, is its weakening
closedTy : (A : Ty 0) (f : 0 ⇒ʳ m) → renameᵗ f A ≡ wkTy (0≼ m) A
closedTy A f = renameᵗ-cong A (λ ())

-- a representation that is the closed type B in every store
IsA : Ty 0 → Ty m → Set
IsA {m} B R = ∀ {m₃} (f : m ⇒ʳ m₃) → renameᵗ f R ≡ wkTy (0≼ m₃) B

IsA-ren : ∀ {B : Ty 0} {R : Ty m} → IsA B R → (g : m ⇒ʳ n)
  → IsA B (renameᵗ g R)
IsA-ren {R = R} iR g f = trans (renameᵗ-comp g f R) (iR _)

isA⇑ : (B : Ty 0) (π : 1 ⇒ʳ m) → IsA B (renameᵗ π (⇑ᵗ B))
isA⇑ B π = IsA-ren (IsA-ren (closedTy B) suc) π

-- the representation itself
isA-at : ∀ {B : Ty 0} {R : Ty m} → IsA B R → R ≡ wkTy (0≼ m) B
isA-at {R = R} iR = trans (sym (renameᵗ-id R)) (iR (λ X → X))

-- the types of the generated coercions at ⇑ᵗ B
isA-fresh : (B : Ty 0) (R : Ty 1) → IsA B (replaceTy zero R (⇑ᵗ B))
isA-fresh B R = subst (IsA B) (sym (replace-fresh zero R suc B (λ Y ())))
  (IsA-ren (closedTy B) suc)

wkValue : (p : m ≼ n) {V : Term m} → Value V → Value (wkTm p V)
wkValue p v = renameᵗᵐ-preserves-Value (emb p) v

------------------------------------------------------------------------
-- The chosen relation of a binder's pair
------------------------------------------------------------------------

-- a relation between values in any stores
PRel : Set₁
PRel = ∀ {m n} → Term m → Term n → Prop

-- the results satisfy P
Hold : PRel → Post
Hold P j U U′ = P U U′

-- a relation between closed values
CRel : Set₁
CRel = Term 0 → Term 0 → Prop

-- weakenings of closed values related by P
Lift : CRel → PRel
Lift P {m} {n} U U′ = ∃ₚ[ V ∈ Term 0 ] ∃ₚ[ V′ ∈ Term 0 ]
  (P V V′ ∧ U ≐ wkTm (0≼ m) V ∧ U′ ≐ wkTm (0≼ n) V′)

lift : ∀ {P : CRel} {V V′} → P V V′ → (p : 0 ≼ m) (q : 0 ≼ n)
  → Lift P (wkTm p V) (wkTm q V′)
lift {m = m} {n} {V = V} {V′} pv p q =
  V , (V′ , (pv , (≡→≐ (cong (λ r → wkTm r V) (≼-unique p (0≼ m)))
    , ≡→≐ (cong (λ r → wkTm r V′) (≼-unique q (0≼ n))))))

Lift-wk : ∀ {P : CRel} (p : m ≼ m′) (q : n ≼ n′) {U : Term m}
  {U′ : Term n} → Lift P U U′ → Lift P (wkTm p U) (wkTm q U′)
Lift-wk p q (V , (V′ , (pv , (refl , refl)))) =
  V , (V′ , (pv , (≡→≐ (wk0ᵗᵐ p V) , ≡→≐ (wk0ᵗᵐ q V′))))

-- any two values
Any : PRel
Any U U′ = ⊤ₚ

-- a pure left step, at any stage
ℰ-stepL : ∀ k {w : World k m n} {ρ : Interp Δ m n} {A} {M M₁ : Term m}
  {M′ : Term n} → M —→[ keep ] M₁ → ℰ k w ρ A M₁ M′ → ℰ k w ρ A M M′
ℰ-stepL zero s h = tt
ℰ-stepL (suc k) s h = ℰ-antiL k s (ℰ-down k h)

------------------------------------------------------------------------
-- Closed values, in any world
------------------------------------------------------------------------

-- a world of empty stores has no pairs, so every world extends it
noPairs : ∀ {E} {ps : List (Pair E)} → Bounded 0 0 ps → ps ≡ []
noPairs {ps = []} b = refl
noPairs {ps = p ∷ ps} b = ⊥ₚ-elim (nb b)
  where
  nb : Bounded 0 0 (p ∷ ps) → ⊥ₚ
  nb (bnd-∷ () y z)

⊒₀ : ∀ {E} (w : WorldOf E m n) (w₀ : WorldOf E 0 0) → w ⊒ w₀
⊒₀ {m = m} {n} w w₀ = mkExt (0≼ m) (0≼ n) (pairs w)
  (sym (trans (cong (pairs w ++_) (noPairs (bnd w₀)))
    (++-identityʳ (pairs w))))

-- allocations on the left only
allocsL : ∀ {E} → m ≼ m′ → WorldOf E m n → WorldOf E m′ n
allocsL ≼-refl w = w
allocsL (≼-step p) w = allocL (allocsL p w)

allocsL⊒ : ∀ {E} (p : m ≼ m′) (w : WorldOf E m n) → allocsL p w ⊒ w
allocsL⊒ p w = mkExt p ≼-refl [] (same p)
  where
  same : ∀ {m′} (p : _ ≼ m′) → pairs (allocsL p w) ≡ pairs w
  same ≼-refl = refl
  same (≼-step p) = same p

-- a closed value related to itself at T (the fundamental property),
-- weakened into any world
closed𝒱 : ∀ {T : Ty 0} {V : Term 0} → (∀ k → ℰ k ∅ʷ ∅ᴵ T V V) → Value V
  → ∀ j {m n} (w : World j m n)
  → 𝒱 j w ∅ᴵ T (wkTm (0≼ m) V) (wkTm (0≼ n) V)
closed𝒱 hV v zero w = tt
closed𝒱 {T} {V} hV v (suc j) {m} {n} w = go (down (fst (hV (suc j)) v))
  where
  at : ∀ {n′} {χs : StoreChanges 0 n′} {V′ : Term n′}
    → _≡_ {A = Σ ℕ (λ n₁ → StoreChanges 0 n₁ × Term n₁)}
        (0 ,ₛ ([] ,ₛ V)) (n′ ,ₛ (χs ,ₛ V′))
    → (w′ : World (suc j) 0 n′) → 𝒱 (suc j) w′ ∅ᴵ T V V′
    → 𝒱 (suc j) w ∅ᴵ T (wkTm (0≼ m) V) (wkTm (0≼ n) V)
  at refl w′ h = mono𝒱 (suc j) (⊒₀ w w′) ∅ᴵ T h

  go : ∃ₚ[ n′ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges 0 n′ ] ∃ₚ[ V′ ∈ Term n′ ]
       ∃ₚ[ w′ ∈ World (suc j) 0 n′ ] ∃ₚ[ e ∈ w′ ⊒ ∅ʷ ]
        (∥ V —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥
         ∧ 𝒱 (suc j) w′ (∅ᴵ ↑ᴵ e) T V V′)
    → 𝒱 (suc j) w ∅ᴵ T (wkTm (0≼ m) V) (wkTm (0≼ n) V)
  go (n′ , (χs , (V′ , (w′ , (e , (∣ r ∣ , (∣ v′ ∣ , h))))))) =
    at (det-↠-value ↠-refl v r v′) w′ h

------------------------------------------------------------------------
-- The chosen relation, at each stage
------------------------------------------------------------------------

-- P may depend on the stage; it holds one stage down (P-down)
module Chosen (A A′ : Ty 0) (P : Post)
    (P-wk : ∀ j {m n m′ n′} (p : m ≼ m′) (q : n ≼ n′) {U : Term m}
      {U′ : Term n} → P j U U′ → P j (wkTm p U) (wkTm q U′))
    (P-down : Down P) where

  -- sealed at A, A′, with payloads related by P
  SealR : SemRel
  SealR k {m} {n} w T T′ U U′ =
    T ≐ wkTy (0≼ m) A ∧ T′ ≐ wkTy (0≼ n) A′ ∧ P k U U′

  SealR-kripke : Kripke SealR
  SealR-kripke k e (refl , (refl , l)) =
    ≡→≐ (wk0 (leL e) A) , (≡→≐ (wk0 (leR e) A′) , P-wk k (leL e) (leR e) l)

  rS : ∀ j → Rel j
  rS = restrictS SealR SealR-kripke

  -- variable X is read as the pair carrying rS, at the names α₀, α₀′,
  -- weakened
  record At {Δ} (X : Fin Δ) {m₀ n₀} (α₀ : Fin m₀) (α₀′ : Fin n₀) j
      {m n} (w : World j m n) (ρ : Interp Δ m n) : Set₁ where
    constructor at
    field
      p₀ : m₀ ≼ m
      q₀ : n₀ ≼ n
      eqL : σL ρ X ≡ wkFin p₀ α₀
      eqR : σR ρ X ≡ wkFin q₀ α₀′
      pin : PairIn w (σL ρ X) (σR ρ X) (rS j)

  module _ {Δ} {X : Fin Δ} {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀} where

    At-down : ∀ {j} {w : World (suc j) m n} {ρ : Interp Δ m n}
      → At X α₀ α₀′ (suc j) w ρ → At X α₀ α₀′ j ⌊ w ⌋ ρ
    At-down {w = w} (at p q eL eR pin) =
      at p q eL eR (PairIn-⌊⌋ {w = w} pin)

    At-ext : ∀ {j} {w : World j m n} {w′ : World j m′ n′}
      {ρ : Interp Δ m n} (e : w′ ⊒ w)
      → At X α₀ α₀′ j w ρ → At X α₀ α₀′ j w′ (ρ ↑ᴵ e)
    At-ext {w′ = w′} {ρ} e (at p q eL eR pin) =
      at (≼-trans p (leL e)) (≼-trans q (leR e))
        (trans (σL-wk (leL e) (leR e) ρ X)
          (trans (cong (wkFin (leL e)) eL) (wkFin-trans p (leL e) α₀)))
        (trans (σR-wk (leL e) (leR e) ρ X)
          (trans (cong (wkFin (leR e)) eR) (wkFin-trans q (leR e) α₀′)))
        (subst₂ (λ a b → PairIn w′ a b _)
          (sym (σL-wk (leL e) (leR e) ρ X))
          (sym (σR-wk (leL e) (leR e) ρ X))
          (PairIn-wk e pin))

    -- the names of At, at any weakening
    atL : ∀ {j} {w : World j m n} {ρ : Interp Δ m n}
      → At X α₀ α₀′ j w ρ → (p : m₀ ≼ m) → σL ρ X ≡ wkFin p α₀
    atL (at p₀ q₀ eL eR pin) p =
      trans eL (cong (λ r → wkFin r α₀) (≼-unique p₀ p))

    atR : ∀ {j} {w : World j m n} {ρ : Interp Δ m n}
      → At X α₀ α₀′ j w ρ → (q : n₀ ≼ n) → σR ρ X ≡ wkFin q α₀′
    atR (at p₀ q₀ eL eR pin) q =
      trans eR (cong (λ r → wkFin r α₀′) (≼-unique q₀ q))

    -- At, at the names weakened into a store between
    rebase : ∀ {j} {w : World j m n} {ρ : Interp Δ m n} {m₁ n₁}
      → At X α₀ α₀′ j w ρ → (s : m₀ ≼ m₁) (s′ : n₀ ≼ n₁)
      → (t : m₁ ≼ m) (t′ : n₁ ≼ n)
      → At X (wkFin s α₀) (wkFin s′ α₀′) j w ρ
    rebase a s s′ t t′ =
      at t t′ (trans (atL a (≼-trans s t)) (sym (wkFin-trans s t α₀)))
        (trans (atR a (≼-trans s′ t′)) (sym (wkFin-trans s′ t′ α₀′)))
        (At.pin a)

    -- the variable one further out, under a new variable
    At-suc : ∀ {j} {w : World j m n} {ρ : Interp Δ m n} {x}
      → At X α₀ α₀′ j w ρ → At (suc X) α₀ α₀′ j w (x ∷ ρ)
    At-suc (at p q eL eR pin) = at p q eL eR pin

  AtK : ∀ {Δ} (X : Fin Δ) {m₀ n₀} → Fin m₀ → Fin n₀ → Keep Δ
  AtK X α₀ α₀′ = record
    { inv = At X α₀ α₀′ ; inv-⌊⌋ = At-down ; inv-⊒ = At-ext }

  module _ {Δ} {X : Fin Δ} {j} {w : World j m n} {ρ : Interp Δ m n}
      {α : Fin m} {α′ : Fin n} (a : At X α α′ j w ρ) where

    -- the names of At, at its own store
    atL₀ : σL ρ X ≡ α
    atL₀ = trans (atL a ≼-refl) (wkFin-refl α)

    atR₀ : σR ρ X ≡ α′
    atR₀ = trans (atR a ≼-refl) (wkFin-refl α′)

    pinAt : PairIn w α α′ (rS j)
    pinAt = subst₂ (λ x y → PairIn w x y (rS j)) atL₀ atR₀ (At.pin a)

  -- a seal at the pair makes a value related at X
  seal𝒱 : ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n} {X α α′}
    → At X α α′ j w ρ
    → ∀ {νL νR T T′} ⦃ md : νL ‼ α ≡ X♯ ⦄ ⦃ md′ : νR ‼ α′ ≡ X♯ ⦄
      {U : Term m} {U′ : Term n}
    → T ≡ wkTy (0≼ m) A → T′ ≡ wkTy (0≼ n) A′ → P j U U′
    → 𝒱 j w ρ (＇ X)
        (U ⟨ _♯_ {μ = νL} α T ⦃ md ⦄ ⟩) (U′ ⟨ _♯_ {μ = νR} α′ T′ ⦃ md′ ⦄ ⟩)
  seal𝒱 zero a eT eT′ l = tt
  seal𝒱 (suc j) {w = w} a {T = T} {T′} ⦃ md ⦄ ⦃ md′ ⦄ {U} {U′} eT eT′ l =
    seal𝒱 j (At-down a) eT eT′ (P-down j l)
    , subst₂ₚ (λ x y → Sealed w x y _ _) (sym (atL₀ a)) (sym (atR₀ a))
        (up (rS (suc j) , (∣ pinAt a ∣ , (seal-view T U md refl
          , (seal-view T′ U′ md′ refl
            , (≡→≐ eT , (≡→≐ eT′ , P-down j l)))))))

  -- the seal and payload of a value related at X
  sealedAt : ∀ j {m n} {w : World (suc j) m n} {ρ : Interp Δ m n} {X α α′}
    → At X α α′ (suc j) w ρ → ∀ {U₀ U₀′}
    → 𝒱 (suc j) w ρ (＇ X) U₀ U₀′
    → ∃ₚ[ s ∈ SealAt α U₀ ] ∃ₚ[ s′ ∈ SealAt α′ U₀′ ]
        SealR j ⌊ w ⌋ (SealAt.T s) (SealAt.T s′) (SealAt.U s) (SealAt.U s′)
  sealedAt j {w = w} {α = α} {α′ = α′} a {U₀} {U₀′} (h₀ , sd) =
    pick (down (subst₂ₚ (λ x y → Sealed w x y _ _) (atL₀ a) (atR₀ a) sd))
    where
    pick : ∃ₚ[ r ∈ Rel (suc j) ] (∥ PairIn w α α′ r ∥
          ∧ ∃ₚ[ s ∈ SealAt α U₀ ] ∃ₚ[ s′ ∈ SealAt α′ U₀′ ]
              it (proj₂ r) ⌊ w ⌋ (SealAt.T s) (SealAt.T s′)
                (SealAt.U s) (SealAt.U s′))
      → ∃ₚ[ s ∈ SealAt α U₀ ] ∃ₚ[ s′ ∈ SealAt α′ U₀′ ]
          SealR j ⌊ w ⌋ (SealAt.T s) (SealAt.T s′) (SealAt.U s) (SealAt.U s′)
    pick (r , (∣ pin₀ ∣ , (s , (s′ , rel)))) =
      s , (s′ , substₚ (λ r₀ → it (proj₂ r₀) ⌊ w ⌋ (SealAt.T s)
          (SealAt.T s′) (SealAt.U s) (SealAt.U s′))
        (pair-unique {w = w} pin₀ (pinAt a)) rel)

  -- values related at X are sealed at the pair, with payloads related
  -- by P: K holds of such values, so of these
  sealView : ∀ j {m n} {w : World (suc j) m n} {ρ : Interp Δ m n}
    {X α α′} → At X α α′ (suc j) w ρ
    → ∀ {W W′} → Value W → Value W′ → 𝒱 (suc j) w ρ (＇ X) W W′
    → (K : Term m → Term n → Prop)
    → (∀ {μ μ′} {md : μ ‼ α ≡ X♯} {md′ : μ′ ‼ α′ ≡ X♯} {U U′}
       → Value U → Value U′ → P j U U′
       → K (U ⟨ _♯_ {μ = μ} α (wkTy (0≼ m) A) ⦃ md ⦄ ⟩)
           (U′ ⟨ _♯_ {μ = μ′} α′ (wkTy (0≼ n) A′) ⦃ md′ ⦄ ⟩))
    → K W W′
  sealView j {m} {n} {w} {α = α} {α′} a vW vW′ h K k =
    go vW vW′ (sealedAt j a h)
    where
    go : ∀ {W₀ W₀′} → Value W₀ → Value W₀′
      → ∃ₚ[ s ∈ SealAt α W₀ ] ∃ₚ[ s′ ∈ SealAt α′ W₀′ ]
          SealR j ⌊ w ⌋ (SealAt.T s) (SealAt.T s′) (SealAt.U s)
            (SealAt.U s′)
      → K W₀ W₀′
    go (v₀ 《 i 》) (v₀′ 《 i′ 》)
        (seal-view T U a₁ refl , (seal-view T′ U′ a₁′ refl
          , (refl , (refl , l)))) =
      k v₀ v₀′ l

  -- an unseal at the pair opens a value related at X
  unseal𝒪 : ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n} {X α α′}
    {Q : Post}
    → At X α α′ j w ρ
    → (∀ {j₀} {U : Term m} {U′ : Term n} → Value U → Value U′
       → P j₀ U U′ → Q j₀ U U′)
    → ∀ {νL νR R R′} ⦃ md : νL ‼ α ≡ X♯ ⦄ ⦃ md′ : νR ‼ α′ ≡ X♯ ⦄
    → R ≡ wkTy (0≼ m) A → R′ ≡ wkTy (0≼ n) A′
    → ∀ {U₀ U₀′} → Value U₀ → Value U₀′
    → 𝒱 j w ρ (＇ X) U₀ U₀′
    → 𝒪 j Q (U₀ ⟨ _♭_ {μ = νL} α R ⦃ md ⦄ ⟩)
        (U₀′ ⟨ _♭_ {μ = νR} α′ R′ ⦃ md′ ⦄ ⟩)
  unseal𝒪 zero a f eR eR′ v v′ h = tt
  unseal𝒪 (suc j) {Q = Q} a f ⦃ md ⦄ ⦃ md′ ⦄ eR eR′ v v′ h =
    sealView j a v v′ h (λ x y → 𝒪 (suc j) Q (x ⟨ _ ⟩) (y ⟨ _ ⟩))
      (λ {_} {_} {a₁} {a₁′} u u′ l →
        𝒪-antiL (pure-step (sealUnseal ⦃ md = a₁ ⦄ ⦃ md′ = md ⦄ u (sym eR)))
          (𝒪-antiR j (↠-step (pure-step (sealUnseal ⦃ md = a₁′ ⦄
              ⦃ md′ = md′ ⦄ u′ (sym eR′))) ↠-refl)
            (𝒪-val j u u′ (f u u′ l))))

  -- an unseal frame, around values related at X
  unsealAt : ∀ {Δ} {X : Fin Δ} {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀}
    {Q : Post}
    → (∀ {j₀ m n} {U : Term m} {U′ : Term n} → Value U → Value U′
       → P j₀ U U′ → Q j₀ U U′)
    → ∀ {νL νR R R′} ⦃ md : νL ‼ α₀ ≡ X♯ ⦄ ⦃ md′ : νR ‼ α₀′ ≡ X♯ ⦄
    → IsA A R → IsA A′ R′
    → Hyp (AtK X α₀ α₀′) (＇ X)
        (Plug (cast (_♭_ {μ = νL} α₀ R ⦃ md ⦄))
          (cast (_♭_ {μ = νR} α₀′ R′ ⦃ md′ ⦄)) Q)
  unsealAt f iR iR′ j a u u′ h p q =
    unseal𝒪 j (rebase a p q ≼-refl ≼-refl) f ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
      (iR _) (iR′ _) u u′ h

  -- a function proxy that seals its argument, applied
  applySeal : (K : Keep Δ) {B : Ty Δ} {Q : Post}
    → ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n} → inv K j w ρ
    → ∀ {X α α′} → At X α α′ j w ρ
    → ∀ {W W′} → Value W → Value W′
    → 𝒱 j w ρ (＇ X ⇒ B) W W′
    → ∀ {νL νR T T′ BL BL′ BR BR′} ⦃ md : flipᵐ νL ‼ α ≡ X♯ ⦄
      ⦃ md′ : flipᵐ νR ‼ α′ ≡ X♯ ⦄
      {d : νL ⊢ BL ⇝ BL′} {d′ : νR ⊢ BR ⇝ BR′}
    → IsA A T → IsA A′ T′
    → ∀ {a a′} → Value a → Value a′ → P j a a′
    → Hyp K B (Plug (cast d) (cast d′) Q)
    → 𝒪 j Q
        ((W ⟨ _♯_ {μ = flipᵐ νL} α T ⦃ md ⦄ ↦ d ⟩) · a)
        ((W′ ⟨ _♯_ {μ = flipᵐ νR} α′ T′ ⦃ md′ ⦄ ↦ d′ ⟩) · a′)
  applySeal K j i a₁ u u′ hW ⦃ md ⦄ ⦃ md′ ⦄ iT iT′ va va′ l hres =
    apply𝒪 K j i u u′ va va′
      (appℰ j hW (va 《 seal ⦃ md ⦄ 》) (va′ 《 seal ⦃ md′ ⦄ 》)
        (seal𝒱 j a₁ ⦃ md = md ⦄ ⦃ md′ = md′ ⦄ (isA-at iT) (isA-at iT′) l))
      hres

  -- a second application, at the proxy `α♯ ↦ α♭` a first one returned
  sealApp : ∀ {b b′} → Value b → Value b′
    → (∀ j {m n} (p : 0 ≼ m) (q : 0 ≼ n) → P j (wkTm p b) (wkTm q b′))
    → ∀ {Δ} {X : Fin Δ} {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀}
      {νL νR R R′} ⦃ s : flipᵐ νL ‼ α₀ ≡ X♯ ⦄
      ⦃ s′ : flipᵐ νR ‼ α₀′ ≡ X♯ ⦄ ⦃ o : νL ‼ α₀ ≡ X♯ ⦄
      ⦃ o′ : νR ‼ α₀′ ≡ X♯ ⦄
    → IsA A R → IsA A′ R′
    → Hyp (AtK X α₀ α₀′) (＇ X ⇒ ＇ X)
        (Plug (cast (_♯_ {μ = flipᵐ νL} α₀ R ⦃ s ⦄ ↦ _♭_ α₀ R ⦃ o ⦄))
          (cast (_♯_ {μ = flipᵐ νR} α₀′ R′ ⦃ s′ ⦄ ↦ _♭_ α₀′ R′ ⦃ o′ ⦄))
          (Plug (app₁ b) (app₁ b′) P))
  sealApp {b} {b′} vb vb′ pb {X = X} iR iR′ j a u u′ h p q =
    𝒪-val j (u 《 fun 》) (u′ 《 fun 》)
      (λ p₄ q₄ → applySeal (AtK X _ _) j a₁ a₁ u u′ h ⦃ md = _ ⦄
        ⦃ md′ = _ ⦄ (IsA-ren iR _) (IsA-ren iR′ _)
        (wkValue p₄ vb) (wkValue q₄ vb′) (pb j p₄ q₄)
        (unsealAt (λ _ _ l → l) ⦃ md = _ ⦄ ⦃ md′ = _ ⦄
          (IsA-ren iR _) (IsA-ren iR′ _)))
    where
    a₁ = rebase a p q ≼-refl ≼-refl

  -- the identity, wrapped to unseal its argument and seal its result,
  -- applied to a value related at X
  idℰ : ∀ j {m n} {w : World (suc j) m n} {ρ : Interp Δ m n} {X α α′}
    → At X α α′ (suc j) w ρ
    → ∀ {νL νR R R′} ⦃ o : flipᵐ νL ‼ α ≡ X♯ ⦄ ⦃ s : νL ‼ α ≡ X♯ ⦄
      ⦃ o′ : flipᵐ νR ‼ α′ ≡ X♯ ⦄ ⦃ s′ : νR ‼ α′ ≡ X♯ ⦄
    → IsA A R → IsA A′ R′
    → ∀ {U U′} → Value U → Value U′
    → 𝒱 (suc j) w ρ (＇ X) U U′
    → ℰ (suc j) w ρ (＇ X)
        (((ƛ (` 0)) ⟨ _♭_ {μ = flipᵐ νL} α R ⦃ o ⦄
           ↦ _♯_ {μ = νL} α R ⦃ s ⦄ ⟩) · U)
        (((ƛ (` 0)) ⟨ _♭_ {μ = flipᵐ νR} α′ R′ ⦃ o′ ⦄
           ↦ _♯_ {μ = νR} α′ R′ ⦃ s′ ⦄ ⟩) · U′)
  idℰ j {w = w} {ρ = ρ} a ⦃ o ⦄ ⦃ s ⦄ ⦃ o′ ⦄ ⦃ s′ ⦄ iR iR′ vU vU′ h =
    sealView j a vU vU′ h (λ x y → ℰ (suc j) w ρ _ (_ · x) (_ · y))
      (λ {_} {_} {a₁} {a₁′} v₀ v₀′ l →
      ℰ-antiR (suc j) (⊒-refl {w = w})
        (↠-step (pure-step (β-⇒ (ƛ _) (v₀′ 《 seal ⦃ a₁′ ⦄ 》)))
          (↠-step (ξ-⟨⟩ (ξ-·₂ (ƛ _) (pure-step (sealUnseal
              ⦃ md = a₁′ ⦄ ⦃ md′ = o′ ⦄ v₀′ (sym (isA-at iR′)))) refl) refl)
            (↠-step (ξ-⟨⟩ (pure-step (β v₀′)) refl) ↠-refl)))
        (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
          (ℰ-antiL j (pure-step (β-⇒ (ƛ _) (v₀ 《 seal ⦃ a₁ ⦄ 》)))
            (ℰ-stepL j (ξ-⟨⟩ (ξ-·₂ (ƛ _) (pure-step (sealUnseal
                ⦃ md = a₁ ⦄ ⦃ md′ = o ⦄ v₀ (sym (isA-at iR)))) refl) refl)
              (ℰ-stepL j (ξ-⟨⟩ (pure-step (β v₀)) refl)
                (ℰ-val j (v₀ 《 seal ⦃ s ⦄ 》) (v₀′ 《 seal ⦃ s′ ⦄ 》)
                  (seal𝒱 j (At-down a) ⦃ md = s ⦄ ⦃ md′ = s′ ⦄
                    (isA-at iR) (isA-at iR′) l)))))))

  -- the wrapped identity is related at X ⇒ X
  idWrap𝒱 : ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n} {X α α′}
    → At X α α′ j w ρ
    → ∀ {νL νR R R′} ⦃ o : flipᵐ νL ‼ α ≡ X♯ ⦄ ⦃ s : νL ‼ α ≡ X♯ ⦄
      ⦃ o′ : flipᵐ νR ‼ α′ ≡ X♯ ⦄ ⦃ s′ : νR ‼ α′ ≡ X♯ ⦄
    → IsA A R → IsA A′ R′
    → 𝒱 j w ρ (＇ X ⇒ ＇ X)
        ((ƛ (` 0)) ⟨ _♭_ {μ = flipᵐ νL} α R ⦃ o ⦄ ↦ _♯_ {μ = νL} α R ⦃ s ⦄ ⟩)
        ((ƛ (` 0)) ⟨ _♭_ {μ = flipᵐ νR} α′ R′ ⦃ o′ ⦄
           ↦ _♯_ {μ = νR} α′ R′ ⦃ s′ ⦄ ⟩)
  idWrap𝒱 zero a iR iR′ = tt
  idWrap𝒱 (suc j) a ⦃ o ⦄ ⦃ s ⦄ ⦃ o′ ⦄ ⦃ s′ ⦄ iR iR′ =
    idWrap𝒱 j (At-down a) ⦃ o = o ⦄ ⦃ s = s ⦄ ⦃ o′ = o′ ⦄ ⦃ s′ = s′ ⦄
      iR iR′
    , up (λ {_} {_} w′ e U U′ vU vU′ hU →
        idℰ j {w = w′}
          (rebase (At-ext e a) (leL e) (leR e) ≼-refl ≼-refl)
          ⦃ o = _ ⦄ ⦃ s = _ ⦄ ⦃ o′ = _ ⦄ ⦃ s′ = _ ⦄
          (IsA-ren iR _) (IsA-ren iR′ _) vU vU′ hU)

  ----------------------------------------------------------------------
  -- The binder at the chosen pair
  ----------------------------------------------------------------------

  -- the coercions' reveal, at related values
  Reveal : ∀ {C : Ty 1} {μL μR : Env∼ 1} {DL DR}
    → μL ⊢ C ⇝ DL → μR ⊢ C ⇝ DR → Post → Prop₁
  Reveal {C} {μL} {μR} cL cR Q =
    ∀ j {m n} {w : World j m n} {ρ : Interp 1 m n}
      (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
    → At zero (π zero) (π′ zero) j w ρ
    → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ μL ‼ X)
      (eR : ∀ X → νR ‼ π′ X ≡ μR ‼ X)
    → ∀ {V V′} → Value V → Value V′
    → 𝒱 j w ρ C V V′
    → 𝒪 j Q (V ⟨ rename⇝ {μ′ = νL} π eL cL ⟩)
        (V′ ⟨ rename⇝ {μ′ = νR} π′ eR cR ⟩)

  binder𝒪 : ∀ {C : Ty 1} {μL μR : Env∼ 1} {DL DR}
    (cL : μL ⊢ C ⇝ DL) (cR : μR ⊢ C ⇝ DR) {F F′ : Term 0}
    → (∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ C) F F′)
    → ∀ {Q} → Reveal cL cR Q
    → ∀ k → 𝒪 k Q (ν:= A ∙ F ⟨ cL ⟩) (ν:= A′ ∙ F′ ⟨ cR ⟩)
  binder𝒪 {C = C} {μL} {μR} cL cR hF {Q} H k =
    𝒪-frame k (bodyν A cL) (bodyν A′ cR) (ℰ-𝒪 ⊤K hyp₁ k tt₁ (hF k))
    where
    hyp₁ : Hyp ⊤K (`∀ C) (Plug (bodyν A cL) (bodyν A′ cR) Q)
    hyp₁ zero _ v v′ h p q = tt
    hyp₁ (suc j) {m} {n} {w} {ρ} _ {V} {V′} v v′ (h₀ , hf) p q =
      𝒪-antiL (ν-step v)
        (𝒪-antiR j (↠-step (ν-step v′) ↠-refl)
          (𝒪-frame j (cast cL₁) (cast cR₁)
            (ℰ-𝒪 (AtK zero zero zero) hyp₂ j at₀ body)))
      where
      cL₁ = renameᵐ⇝ (keep (emb p)) cL
      cR₁ = renameᵐ⇝ (keep (emb q)) cR

      body : ℰ j (newPair ⌊ w ⌋ (rS j)) (extᴵ ρ) C (V •) (V′ •)
      body = ℰ-cong (cong extᴵ (wkᴵ-refl ρ))
        (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
        (ℰ-down j (down hf w ⊒-refl (rS (suc j))))

      at₀ : At zero zero zero j (newPair ⌊ w ⌋ (rS j)) (extᴵ ρ)
      at₀ = at ≼-refl ≼-refl (sym (wkFin-refl zero)) (sym (wkFin-refl zero))
        here

      hyp₂ : Hyp (AtK zero zero zero) C (Plug (cast cL₁) (cast cR₁) Q)
      hyp₂ j₂ {w = w₂} a {W} {W′} u u′ hg p₃ q₃ =
        𝒪-cong
          (sym (cong (castPacked W)
            (rename⇝-∘ _ _ πL (renameEnv∼-preserves (keep (emb p)) μL)
              (renameEnv∼-preserves (emb p₃) _) eL (λ X → refl) cL)))
          (sym (cong (castPacked W′)
            (rename⇝-∘ _ _ πR (renameEnv∼-preserves (keep (emb q)) μR)
              (renameEnv∼-preserves (emb q₃) _) eR (λ X → refl) cR)))
          (H j₂ πL πR (rebase a p₃ q₃ ≼-refl ≼-refl) eL eR u u′ hg)
        where
        πL : 1 ⇒ʳ _
        πL X = toRenameᵗ (emb p₃) (toRenameᵗ (keep (emb p)) X)
        πR : 1 ⇒ʳ _
        πR X = toRenameᵗ (emb q₃) (toRenameᵗ (keep (emb q)) X)
        eL = λ X → trans
          (renameEnv∼-preserves (emb p₃) (renameEnv∼ (keep (emb p)) μL)
            (toRenameᵗ (keep (emb p)) X))
          (renameEnv∼-preserves (keep (emb p)) μL X)
        eR = λ X → trans
          (renameEnv∼-preserves (emb q₃) (renameEnv∼ (keep (emb q)) μR)
            (toRenameᵗ (keep (emb q)) X))
          (renameEnv∼-preserves (keep (emb q)) μR X)
