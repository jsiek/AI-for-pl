{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.FreeKit (res : Resizing) where

-- File Charter:
--   * Tools for deriving free theorems from the fundamental theorem
--     (notes/parametricity.md, Section 9), used by
--     `proof.Param.FreeTheorems`.
--   * `𝒪 k Q M M′`: if the left program returns a value within k
--     steps, the right one returns a value, and Q holds of the two.  A
--     free theorem's conclusion is such a Q, read off by `𝒪-adequate`.
--     `𝒪` has `ℰ`'s shape with a postcondition in place of `𝒱`.
--   * `𝒪-frame`: a program in a frame, from its hole.  `ℰ-𝒪`: from `ℰ`,
--     when every pair of related values satisfies Q at worlds that keep
--     an invariant.
--   * `binder𝒪`: the binder `να:=A. F α ⟨c⟩` at a chosen relation for
--     the new pair (`SealR`): the value's `∀` clause at that pair, then
--     the coercion's reveal, given as a hypothesis on related values.
--   * The reveal's pieces: a seal makes a value related at the pair
--     (`seal𝒱`); an unseal opens it (`unseal𝒪`).

open import Data.Empty using (⊥)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to _,ₛ_)
open import Data.Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

open import Types
open import Consistency
open import Coercion hiding (Sealed)
open import CastTerms hiding (subst)
open import Reduction
open import Determinism using (det)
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
open import proof.LR.Frame using (Frame; plug; renameFrame; cast; bodyν)
open import proof.LR.FrameProps using (frame-step; frame-blame; frame-↠)
open import proof.LR.Steps using (_—→^_[_]_; none; more; embedᶜ; embedᶜˢ)
open import proof.LR.Guarantee using (↠→^)
open import proof.Reduction using (composeReduction; _++χ_)
open import proof.Reduction.ValueIrreducibleProof using (value-no-step)
open import proof.TermRename using (renameᵗᵐ-id; castPacked; rename⇝-∘)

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

𝒪-map : ∀ k {Q₁ Q₂ : Post}
  → (∀ j {m n} {W : Term m} {W′ : Term n} → Q₁ j W W′ → Q₂ j W W′)
  → {M : Term m} {M′ : Term n} → 𝒪 k Q₁ M M′ → 𝒪 k Q₂ M M′
𝒪-map zero f h = tt
𝒪-map (suc k) {Q₁} {Q₂} f {M} {M′} (val , st) =
  (λ v → go (val v)) , (λ χ N s → 𝒪-map k f (st χ N s))
  where
  go : ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
        (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ Q₁ (suc k) M V′)
    → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs ∈ StoreChanges _ n₁ ] ∃ₚ[ V′ ∈ Term n₁ ]
        (∥ M′ —↠[ χs ] V′ ∥ ∧ ∥ Value V′ ∥ ∧ Q₂ (suc k) M V′)
  go (n₁ , (χs , (V′ , (r , (v′ , q))))) =
    n₁ , (χs , (V′ , (r , (v′ , f (suc k) q))))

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
𝒪-adequate : ∀ j {Q} {M : Term m} {M′ : Term n} {m₁}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → 𝒪 (suc j) Q M M′ → M —→^ j [ χs ] N → Value N
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥ ∧ Q 1 N N′)
𝒪-adequate zero (val , st) none v = val v
𝒪-adequate (suc j) (val , st) (more s ss) v =
  𝒪-adequate j (st _ _ s) ss v

-- the left program returned a value: the right one does, and Q holds
adequate : ∀ {Q} {M : Term m} {M′ : Term n} {m₁}
  {χs : StoreChanges m m₁} {N : Term m₁}
  → (∀ k → 𝒪 k Q M M′) → M —↠[ χs ] N → Value N
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥ ∧ Q 1 N N′)
adequate h r v with ↠→^ r
adequate h r v | j ,ₛ r′ = 𝒪-adequate j (h (suc j)) r′ v

-- a postcondition on the left result alone
Left : (∀ {m} → Term m → Prop) → Post
Left P j W W′ = P W

leftOf : ∀ {P : ∀ {m} → Term m → Prop} {M′ : Term n} {N : Term m}
  → ∃ₚ[ n₁ ∈ ℕ ] ∃ₚ[ χs′ ∈ StoreChanges n n₁ ] ∃ₚ[ N′ ∈ Term n₁ ]
      (∥ M′ —↠[ χs′ ] N′ ∥ ∧ ∥ Value N′ ∥ ∧ Left P 1 N N′)
  → P N
leftOf (_ , (_ , (_ , (_ , (_ , q))))) = q

------------------------------------------------------------------------
-- Frames
------------------------------------------------------------------------

-- the hole's results, plugged into the frames at their stores
Plug : Frame m → Frame n → Post → Post
Plug K K′ Q j W W′ =
  ∀ p q → 𝒪 j Q (plug (wkF p K) W) (plug (wkF q K′) W′)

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

------------------------------------------------------------------------
-- From the relation, at worlds that keep an invariant
------------------------------------------------------------------------

module _ {A : Ty Δ} {Q : Post}
    (I : ∀ j {m n} → World j m n → Interp Δ m n → Set₁)
    (I-down : ∀ {j m n} {w : World (suc j) m n} {ρ : Interp Δ m n}
      → I (suc j) w ρ → I j ⌊ w ⌋ ρ)
    (I-ext : ∀ {j m n m′ n′} {w : World j m n} {w′ : World j m′ n′}
      {ρ : Interp Δ m n} (e : w′ ⊒ w) → I j w ρ → I j w′ (ρ ↑ᴵ e))
    (hyp : ∀ j {m n} {w : World j m n} {ρ : Interp Δ m n} → I j w ρ
      → ∀ {V V′} → Value V → Value V′ → 𝒱 j w ρ A V V′ → Q j V V′)
    where

  ℰ-𝒪 : ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n} {M M′}
    → I k w ρ → ℰ k w ρ A M M′ → 𝒪 k Q M M′
  ℰ-𝒪 zero i h = tt
  ℰ-𝒪 (suc k) {w = w} {ρ} {M} {M′} i (val , (bl , st)) =
    (λ v → go v (down (val v)))
    , (λ χ N s →
        ℰ-𝒪 k (subst (I k (stepW χ ⌊ w ⌋)) (stepW⊒-ρ χ ⌊ w ⌋ ρ)
                 (I-ext (stepW⊒ χ ⌊ w ⌋) (I-down i)))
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
      n′ , (χs , (V′ , (r , (∣ v′ ∣ , hyp (suc k) (I-ext e i) v v′ rel))))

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

closed⇑ : (A : Ty 0) (f : 1 ⇒ʳ m) → renameᵗ f (⇑ᵗ A) ≡ wkTy (0≼ m) A
closed⇑ A f = trans (renameᵗ-comp suc f A) (closedTy A _)

------------------------------------------------------------------------
-- The chosen relation of a binder's pair
------------------------------------------------------------------------

-- a relation between payloads at any stores, kept by weakening
Payload : Set₁
Payload = ∀ {m n} → Term m → Term n → Prop

PKripke : Payload → Prop
PKripke L = ∀ {m n m′ n′} (p : m ≼ m′) (q : n ≼ n′) {U : Term m}
  {U′ : Term n} → L U U′ → L (wkTm p U) (wkTm q U′)

-- sealed at the closed types A, A′, with payloads related by L
SealR : Ty 0 → Ty 0 → Payload → SemRel
SealR A A′ L k {m} {n} w T T′ U U′ =
  T ≐ wkTy (0≼ m) A ∧ T′ ≐ wkTy (0≼ n) A′ ∧ L U U′

SealR-kripke : ∀ {A A′ : Ty 0} {L : Payload} → PKripke L
  → Kripke (SealR A A′ L)
SealR-kripke {A} {A′} Lk k e (refl , (refl , l)) =
  ≡→≐ (wk0 (leL e) A) , (≡→≐ (wk0 (leR e) A′) , Lk (leL e) (leR e) l)

-- an interpretation of one variable
vec1 : (ρ : Interp 1 m n) → ρ ≡ (σL ρ zero ,ₛ σR ρ zero) ∷ []
vec1 (x ∷ []) = refl

module Chosen {A A′ : Ty 0} {L : Payload} (Lk : PKripke L) where

  rS : ∀ j → Rel j
  rS = restrictS (SealR A A′ L) (SealR-kripke Lk)

  -- variable 0 is read as the pair carrying rS, at the names α₀, α₀′,
  -- weakened
  record At {m₀ n₀} (α₀ : Fin m₀) (α₀′ : Fin n₀) j {m n}
      (w : World j m n) (ρ : Interp 1 m n) : Set₁ where
    constructor at
    field
      p₀ : m₀ ≼ m
      q₀ : n₀ ≼ n
      eqL : σL ρ zero ≡ wkFin p₀ α₀
      eqR : σR ρ zero ≡ wkFin q₀ α₀′
      pin : PairIn w (σL ρ zero) (σR ρ zero) (rS j)

  At-down : ∀ {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀} {j m n}
    {w : World (suc j) m n} {ρ : Interp 1 m n}
    → At α₀ α₀′ (suc j) w ρ → At α₀ α₀′ j ⌊ w ⌋ ρ
  At-down {w = w} (at p q eL eR pin) = at p q eL eR (PairIn-⌊⌋ {w = w} pin)

  At-ext : ∀ {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀} {j m n m′ n′}
    {w : World j m n} {w′ : World j m′ n′} {ρ : Interp 1 m n}
    (e : w′ ⊒ w) → At α₀ α₀′ j w ρ → At α₀ α₀′ j w′ (ρ ↑ᴵ e)
  At-ext {α₀ = α₀} {α₀′} {w′ = w′} {ρ} e (at p q eL eR pin) =
    at (≼-trans p (leL e)) (≼-trans q (leR e))
      (trans (σL-wk (leL e) (leR e) ρ zero)
        (trans (cong (wkFin (leL e)) eL) (wkFin-trans p (leL e) α₀)))
      (trans (σR-wk (leL e) (leR e) ρ zero)
        (trans (cong (wkFin (leR e)) eR) (wkFin-trans q (leR e) α₀′)))
      (subst₂ (λ a b → PairIn w′ a b _)
        (sym (σL-wk (leL e) (leR e) ρ zero))
        (sym (σR-wk (leL e) (leR e) ρ zero))
        (PairIn-wk e pin))

  -- the names of At, at any weakening
  atNames : ∀ {m₀ n₀} {α₀ : Fin m₀} {α₀′ : Fin n₀} {j m n}
    {w : World j m n} {ρ : Interp 1 m n} (a : At α₀ α₀′ j w ρ)
    (p : m₀ ≼ m) (q : n₀ ≼ n)
    → ρ ≡ (wkFin p α₀ ,ₛ wkFin q α₀′) ∷ []
  atNames {α₀ = α₀} {α₀′} {ρ = ρ} (at p₀ q₀ eL eR pin) p q =
    trans (vec1 ρ)
      (cong₂ (λ a b → (a ,ₛ b) ∷ [])
        (trans eL (cong (λ r → wkFin r α₀) (≼-unique p₀ p)))
        (trans eR (cong (λ r → wkFin r α₀′) (≼-unique q₀ q))))

  -- a seal at the pair makes a value related at variable 0
  seal𝒱 : ∀ j {m n} {w : World j m n} {α α′}
    → PairIn w α α′ (rS j)
    → ∀ {νL νR T T′} ⦃ md : νL ‼ α ≡ X♯ ⦄ ⦃ md′ : νR ‼ α′ ≡ X♯ ⦄
      {U : Term m} {U′ : Term n}
    → T ≡ wkTy (0≼ m) A → T′ ≡ wkTy (0≼ n) A′ → L U U′
    → 𝒱 j w ((α ,ₛ α′) ∷ []) (＇ zero)
        (U ⟨ _♯_ {μ = νL} α T ⦃ md ⦄ ⟩) (U′ ⟨ _♯_ {μ = νR} α′ T′ ⦃ md′ ⦄ ⟩)
  seal𝒱 zero pin eT eT′ l = tt
  seal𝒱 (suc j) {w = w} pin {T = T} {T′} ⦃ md ⦄ ⦃ md′ ⦄ {U} {U′} eT eT′ l =
    seal𝒱 j (PairIn-⌊⌋ {w = w} pin) eT eT′ l
    , up (rS (suc j) , (∣ pin ∣ , (seal-view T U md refl
        , (seal-view T′ U′ md′ refl , (≡→≐ eT , (≡→≐ eT′ , l))))))

  -- an unseal at the pair opens a value related at variable 0
  unseal𝒪 : ∀ j {m n} {w : World (suc j) m n} {α α′} {Q : Post}
    → PairIn w α α′ (rS (suc j))
    → (∀ {U : Term m} {U′ : Term n} → Value U → Value U′ → L U U′
       → Q j U U′)
    → ∀ {νL νR R R′} ⦃ md : νL ‼ α ≡ X♯ ⦄ ⦃ md′ : νR ‼ α′ ≡ X♯ ⦄
    → R ≡ wkTy (0≼ m) A → R′ ≡ wkTy (0≼ n) A′
    → ∀ {U₀ U₀′} → Value U₀ → Value U₀′
    → 𝒱 (suc j) w ((α ,ₛ α′) ∷ []) (＇ zero) U₀ U₀′
    → 𝒪 (suc j) Q (U₀ ⟨ _♭_ {μ = νL} α R ⦃ md ⦄ ⟩)
        (U₀′ ⟨ _♭_ {μ = νR} α′ R′ ⦃ md′ ⦄ ⟩)
  unseal𝒪 j {m} {n} {w} {α} {α′} {Q} pin f {νL} {νR} {R} {R′} ⦃ md ⦄ ⦃ md′ ⦄
      eR eR′ v v′ (h₀ , s) = go v v′ (down s)
    where
    fin : ∀ {μs μs′ T T′} {U : Term m} {U′ : Term n}
      ⦃ a : μs ‼ α ≡ X♯ ⦄ ⦃ a′ : μs′ ‼ α′ ≡ X♯ ⦄
      → Value U → Value U′ → SealR A A′ L j ⌊ w ⌋ T T′ U U′
      → 𝒪 (suc j) Q
          (U ⟨ _♯_ {μ = μs} α T ⦃ a ⦄ ⟩ ⟨ _♭_ {μ = νL} α R ⦃ md ⦄ ⟩)
          (U′ ⟨ _♯_ {μ = μs′} α′ T′ ⦃ a′ ⦄ ⟩ ⟨ _♭_ {μ = νR} α′ R′ ⦃ md′ ⦄ ⟩)
    fin {μs} {μs′} ⦃ a ⦄ ⦃ a′ ⦄ u u′ (refl , (refl , l)) =
      𝒪-antiL (pure-step (sealUnseal {μ = μs} {ν = νL} ⦃ md = a ⦄
          ⦃ md′ = md ⦄ u (sym eR)))
        (𝒪-antiR j (↠-step (pure-step (sealUnseal {μ = μs′} {ν = νR}
            ⦃ md = a′ ⦄ ⦃ md′ = md′ ⦄ u′ (sym eR′))) ↠-refl)
          (𝒪-val j u u′ (f u u′ l)))

    go : ∀ {U₀ U₀′} → Value U₀ → Value U₀′
      → ∃ₚ[ r ∈ Rel (suc j) ] (∥ PairIn w α α′ r ∥
          ∧ ∃ₚ[ s ∈ SealAt α U₀ ] ∃ₚ[ s′ ∈ SealAt α′ U₀′ ]
              it (proj₂ r) ⌊ w ⌋ (SealAt.T s) (SealAt.T s′)
                (SealAt.U s) (SealAt.U s′))
      → 𝒪 (suc j) Q (U₀ ⟨ _♭_ {μ = νL} α R ⦃ md ⦄ ⟩)
          (U₀′ ⟨ _♭_ {μ = νR} α′ R′ ⦃ md′ ⦄ ⟩)
    go (u 《 i 》) (u′ 《 i′ 》)
        (r , (∣ pin₀ ∣ , (seal-view T U a refl
          , (seal-view T′ U′ a′ refl , rel)))) =
      fin ⦃ a = a ⦄ ⦃ a′ = a′ ⦄ u u′
        (substₚ (λ r₀ → it (proj₂ r₀) ⌊ w ⌋ T T′ U U′)
          (pair-unique {w = w} pin₀ pin) rel)

  ----------------------------------------------------------------------
  -- The binder at the chosen pair
  ----------------------------------------------------------------------

  binder𝒪 : ∀ {C : Ty 1} {μL μR : Env∼ 1} {CL DL CR DR}
    (cL : μL ⊢ CL ⇝ DL) (cR : μR ⊢ CR ⇝ DR) {F F′ : Term 0}
    → (∀ k → ℰ k ∅ʷ ∅ᴵ (`∀ C) F F′)
    → ∀ {Q}
    → (∀ j {m n} {w : World j m n} (π : 1 ⇒ʳ m) (π′ : 1 ⇒ʳ n)
       → PairIn w (π zero) (π′ zero) (rS j)
       → ∀ {νL νR} (eL : ∀ X → νL ‼ π X ≡ μL ‼ X)
         (eR : ∀ X → νR ‼ π′ X ≡ μR ‼ X)
       → ∀ {V V′} → Value V → Value V′
       → 𝒱 j w ((π zero ,ₛ π′ zero) ∷ []) C V V′
       → 𝒪 j Q (V ⟨ rename⇝ {μ′ = νL} π eL cL ⟩)
           (V′ ⟨ rename⇝ {μ′ = νR} π′ eR cR ⟩))
    → ∀ k → 𝒪 k Q (ν:= A ∙ F ⟨ cL ⟩) (ν:= A′ ∙ F′ ⟨ cR ⟩)
  binder𝒪 {C = C} {μL} {μR} cL cR hF {Q} H k =
    𝒪-frame k (bodyν A cL) (bodyν A′ cR)
      (ℰ-𝒪 {A = `∀ C} (λ _ _ _ → ⊤₁) (λ _ → tt₁) (λ _ _ → tt₁) hyp₁ k tt₁
        (hF k))
    where
    hyp₁ : ∀ j {m n} {w : World j m n} {ρ : Interp 0 m n} → ⊤₁
      → ∀ {V V′} → Value V → Value V′ → 𝒱 j w ρ (`∀ C) V V′
      → Plug (bodyν A cL) (bodyν A′ cR) Q j V V′
    hyp₁ zero _ v v′ h p q = tt
    hyp₁ (suc j) {m} {n} {w} {ρ} _ {V} {V′} v v′ (h₀ , hf) p q =
      𝒪-antiL (ν-step v)
        (𝒪-antiR j (↠-step (ν-step v′) ↠-refl)
          (𝒪-frame j (cast cL₁) (cast cR₁)
            (ℰ-𝒪 {A = C} (At zero zero) At-down At-ext hyp₂ j at₀ body)))
      where
      cL₁ = renameᵐ⇝ (keep (emb p)) cL
      cR₁ = renameᵐ⇝ (keep (emb q)) cR

      body : ℰ j (newPair ⌊ w ⌋ (rS j)) (extᴵ ρ) C (V •) (V′ •)
      body = ℰ-cong (cong extᴵ (wkᴵ-refl ρ))
        (cong _• (renameᵗᵐ-id V)) (cong _• (renameᵗᵐ-id V′))
        (ℰ-down j (down hf w ⊒-refl (rS (suc j))))

      at₀ : At zero zero j (newPair ⌊ w ⌋ (rS j)) (extᴵ ρ)
      at₀ = at ≼-refl ≼-refl (sym (wkFin-refl zero)) (sym (wkFin-refl zero))
        here

      hyp₂ : ∀ j₂ {m₂ n₂} {w₂ : World j₂ m₂ n₂} {ρ₂ : Interp 1 m₂ n₂}
        → At zero zero j₂ w₂ ρ₂
        → ∀ {W W′} → Value W → Value W′ → 𝒱 j₂ w₂ ρ₂ C W W′
        → Plug (cast cL₁) (cast cR₁) Q j₂ W W′
      hyp₂ j₂ {w₂ = w₂} {ρ₂} a {W} {W′} u u′ hg p₃ q₃ =
        𝒪-cong
          (sym (cong (castPacked W)
            (rename⇝-∘ _ _ πL (renameEnv∼-preserves (keep (emb p)) μL)
              (renameEnv∼-preserves (emb p₃) _) eL (λ X → refl) cL)))
          (sym (cong (castPacked W′)
            (rename⇝-∘ _ _ πR (renameEnv∼-preserves (keep (emb q)) μR)
              (renameEnv∼-preserves (emb q₃) _) eR (λ X → refl) cR)))
          (H j₂ πL πR
            (subst (λ ρ₀ → PairIn w₂ (σL ρ₀ zero) (σR ρ₀ zero) (rS j₂))
              (atNames a p₃ q₃) (At.pin a))
            eL eR u u′ (𝒱-cong (atNames a p₃ q₃) refl refl hg))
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
