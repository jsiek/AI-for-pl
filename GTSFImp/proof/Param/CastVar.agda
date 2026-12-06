{-# OPTIONS --prop #-}

open import Resizing using (Resizing)

module proof.Param.CastVar (res : Resizing) where

-- File Charter:
--   * The hypotheses of the parametricity cast lemma
--     (notes/parametricity.md, Section 8, step 5), its statement
--     (`CastLemma`) and continuation form (`castCont`), and its base
--     cases at the variables.
--   * A cast c over Δ is read at the stores through closing
--     environments `sL`, `sR` (`subst∼`).  `Reads w ρ sL sR` says what
--     the cases need of them: their types are ρ's (`eqL`, `eqR`), the
--     casts they put at `id X` are reflexive (`reflL`, `reflR`), and a
--     variable whose mode is not `X∼X` is a name pair paired in the
--     world, read by ρ as `nameE α α′`, at which the closings put the
--     name's injection and projection (`Tag`).
--   * `Reads` one stage down (`Reads-⌊⌋`), at the flipped environments
--     (`Reads-flip`, a function's domain) and renamed into a future
--     world (`Reads-wk`).
--   * Base cases: identity wrappers on both sides (`idBoth`); the
--     injection of a name (`nameTo𝒱`) and its projection
--     (`nameFromℰ`: the partial bijection of the world's pairs decides
--     both sides alike).

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no)

open import Types
open import Consistency
open import CastTerms hiding (subst)
open import Reduction
open import Resizing hiding (Resizing)
open import ParamWorld
open import ParamRelation res
open import proof.Param.Wk
open import proof.Param.Mono res
open import proof.Param.Expr res
open import proof.Param.Bind res using (Cont)
open import proof.Param.BindSide res using (ℰ-bindR)
open import proof.Param.Pairs res using (partnerL; partnerR; PairIn-⌊⌋)
open import proof.Param.Compat res using (nameE; nameE-wk)
open import proof.Param.RevealSyntax res using (σL-wk; σR-wk)
open import proof.Param.Closure res using (wrapLℰ; wf-cast; Refl-sym)
open import proof.Param.ClosureR res using (contWrapR)
open import proof.LR.Frame using (cast)
open import proof.LR.CastSubst using (_≅ᶜ_; hrefl; ≅ᶜ-⟨⟩; sym-≅; ren-≅;
  rns; ren-after; renAfter)

open Resizing.Resizing res
open SubstEnv∼

private
  variable
    Δ Θ k m n : ℕ

------------------------------------------------------------------------
-- The casts a closing puts at a variable
------------------------------------------------------------------------

toW : ∀ {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ μ ν σ → ∀ X {v} → μ ‼ X ≡ v → VarTo★ v → ν ⊢ σ X ∼ ★
toW s X e to★-dynamic = to-★ s X e
toW s X e to★-cross = cross-to-★ s X e

fromW : ∀ {μ : Env∼ Δ} {ν : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
  → SubstEnv∼ μ ν σ → ∀ X {v} → μ ‼ X ≡ v → ★ToVar v → ν ⊢ ★ ∼ σ X
fromW s X e from★-dynamic = from-★ s X e
fromW s X e from★-cross = cross-from-★ s X e

-- the injection of the name α
inj! : ∀ {ν : Env∼ Θ} (α : Fin Θ) → ν ⊢ ＇ α ∼★ → ν ⊢ ＇ α ∼ ★
inj! α g = _! ⦃ Gᵍ = ＇ α ⦄ ⦃ G∼★ = g ⦄ (id (＇ α)) ⦃ Ans = nonstar-X ⦄

-- its projection
prj? : ∀ {ν : Env∼ Θ} (α : Fin Θ) → ν ⊢★∼ ＇ α → ν ⊢ ★ ∼ ＇ α
prj? α g = ？_ ⦃ Gᵍ = ＇ α ⦄ ⦃ ★∼G = g ⦄ (id (＇ α)) ⦃ Bns = nonstar-X ⦄

TagTo : ∀ {ν : Env∼ Θ} {T : Ty Θ} → ν ⊢ T ∼ ★ → Fin Θ → Set
TagTo {ν = ν} c α = Σ (ν ⊢ ＇ α ∼★) (λ g → c ≅ᶜ inj! {ν = ν} α g)

TagFrom : ∀ {ν : Env∼ Θ} {T : Ty Θ} → ν ⊢ ★ ∼ T → Fin Θ → Set
TagFrom {ν = ν} c α = Σ (ν ⊢★∼ ＇ α) (λ g → c ≅ᶜ prj? {ν = ν} α g)

------------------------------------------------------------------------
-- The hypotheses
------------------------------------------------------------------------

-- the variable X is the name pair (α, α′), paired in w, and the
-- closings put its injections and projections at X
record Tag {μ : Env∼ Δ} (w : World k m n) (ρ : Interp Δ m n)
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    (sL : SubstEnv∼ μ νL τL) (sR : SubstEnv∼ μ νR τR) (X : Fin Δ)
    : Set₁ where
  constructor tag
  field
    {tα} : Fin m
    {tα′} : Fin n
    {trel} : Rel k
    tlook : lookup ρ X ≡ nameE tα tα′
    tpin : PairIn w tα tα′ trel
    toL : ∀ {v} (e : μ ‼ X ≡ v) (t : VarTo★ v) → TagTo (toW sL X e t) tα
    toR : ∀ {v} (e : μ ‼ X ≡ v) (t : VarTo★ v) → TagTo (toW sR X e t) tα′
    fromL : ∀ {v} (e : μ ‼ X ≡ v) (t : ★ToVar v)
      → TagFrom (fromW sL X e t) tα
    fromR : ∀ {v} (e : μ ‼ X ≡ v) (t : ★ToVar v)
      → TagFrom (fromW sR X e t) tα′

open Tag public

-- the closings read the cast at ρ: every variable whose mode is not
-- X∼X is a name pair
record Reads {μ : Env∼ Δ} (w : World k m n) (ρ : Interp Δ m n)
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    (sL : SubstEnv∼ μ νL τL) (sR : SubstEnv∼ μ νR τR) : Set₁ where
  field
    eqL : ∀ X → τL X ≡ σL ρ X
    eqR : ∀ X → τR X ≡ σR ρ X
    reflL : ∀ X → Refl (self sL X)
    reflR : ∀ X → Refl (self sR X)
    tags : ∀ X → μ ‼ X ≢ X∼X → Tag w ρ sL sR X

open Reads public
------------------------------------------------------------------------
-- Identity wrappers on both sides
------------------------------------------------------------------------

idBoth : ∀ k {w : World k m n} (ρ : Interp Δ m n) (A : Ty Δ)
  {μL : Env∼ m} {μR : Env∼ n} {AL BL : Ty m} {AR BR : Ty n}
  {cL : μL ⊢ AL ∼ BL} {cR : μR ⊢ AR ∼ BR}
  → AL ≡ substᵗ (σL ρ) A → AR ≡ substᵗ (σR ρ) A → Refl cL → Refl cR
  → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
  → ℰ k w ρ A (V ⟨ cL ⟩) (V′ ⟨ cR ⟩)
idBoth k ρ A eL eR rL rR v v′ h =
  ℰ-bindR k (cast _) (wrapLℰ k ρ A (wf-cast eL rL) v v′ h)
    (contWrapR k ρ A (wf-cast eR rR))

------------------------------------------------------------------------
-- Names
------------------------------------------------------------------------

sealedS : ∀ {w : World (suc k) m n} {α : Fin m} {α′ : Fin n} {V V′}
  → SealedS (lvl m α) (lvl n α′) (suc k) w (＇ α) (＇ α′) V V′
  → Sealed w α α′ V V′
sealedS (α₁ , (α₁′ , (l , (l′ , (refl , (refl , s)))))) = s

nameTo𝒱 : ∀ k {w : World k m n} {α α′} {ρ : Interp Δ m n} {X}
  {νL : Env∼ m} {νR : Env∼ n} (g : νL ⊢ ＇ α ∼★) (g′ : νR ⊢ ＇ α′ ∼★)
  → lookup ρ X ≡ nameE α α′ → ∀ {V V′}
  → 𝒱 k w ρ (＇ X) V V′
  → 𝒱 k w ρ ★ (V ⟨ inj! α g ⟩) (V′ ⟨ inj! α′ g′ ⟩)
nameTo𝒱 zero g g′ eq h = tt
nameTo𝒱 (suc k) {w} {α} {α′} {ρ} {X} g g′ eq {V} {V′} (h₀ , h) =
  nameTo𝒱 k g g′ eq h₀
  , (inj-view (＇ α) g nonstar-X V refl
    , (inj-view (＇ α′) g′ nonstar-X V′ refl
      , sealedS (Close-var (substₚ (λ E → var k w E V V′) eq h))))

untag𝒱 : ∀ k {w : World k m n} {α α′} {ρ : Interp Δ m n} {X}
  {νL : Env∼ m} {νR : Env∼ n} {g : νL ⊢ ＇ α ∼★} {g′ : νR ⊢ ＇ α′ ∼★}
  → lookup ρ X ≡ nameE α α′ → ∀ {W W′}
  → 𝒱 k w ρ ★ (W ⟨ inj! α g ⟩) (W′ ⟨ inj! α′ g′ ⟩)
  → 𝒱 k w ρ (＇ X) W W′
untag𝒱 zero eq h = tt
untag𝒱 (suc k) {w} {α} {α′} eq {W} {W′}
    (h₀ , (inj-view (＇ b) gi nonstar-X W₁ refl
      , (inj-view (＇ b′) gi′ a′ W₁′ refl , s))) =
  untag𝒱 k eq h₀
  , substₚ (λ E → var k w E W W′) (sym eq)
      (base (α , (α′ , (refl , (refl , (refl , (refl , s)))))))

-- the projections of a ground other than the name blame
blame? : ∀ {V : Term m} {μ ν : Env∼ m} {G H : Ty m}
  ⦃ Gᵍ : Ground G ⦄ ⦃ Hᵍ : Ground H ⦄
  ⦃ G∼★ : μ ⊢ G ∼★ ⦄ ⦃ ★∼H : ν ⊢★∼ H ⦄
  ⦃ Gns : NonStar G ⦄ ⦃ Hns : NonStar H ⦄
  → Value V → G ≢ H
  → V ⟨ (idᵍ Gᵍ) ! ⟩ ⟨ ？ (idᵍ Hᵍ) ⟩ —↠[ keep ∷ [] ] blame
blame? v ne = ↠-step (pure-step (tag-untag-bad v ne)) ↠-refl

bothBlame : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {M : Term m} {M′ : Term n}
  → M —→ blame → M′ —↠[ keep ∷ [] ] blame → ℰ (suc k) w ρ A M M′
bothBlame k s r = ℰ-antiL k (pure-step s) (ℰ-blame k r)

-- both sides project a tag at a ground other than the name
bad : ∀ k {w : World (suc k) m n} {ρ : Interp Δ m n} {A}
  {G H : Ty m} {G′ H′ : Ty n}
  ⦃ Gᵍ : Ground G ⦄ ⦃ Hᵍ : Ground H ⦄
  ⦃ Gᵍ′ : Ground G′ ⦄ ⦃ Hᵍ′ : Ground H′ ⦄
  {μ ν : Env∼ m} {μ′ ν′ : Env∼ n}
  (gi : μ ⊢ G ∼★) (g : ν ⊢★∼ H) (gi′ : μ′ ⊢ G′ ∼★) (g′ : ν′ ⊢★∼ H′)
  ⦃ Gns : NonStar G ⦄ ⦃ Hns : NonStar H ⦄
  ⦃ Gns′ : NonStar G′ ⦄ ⦃ Hns′ : NonStar H′ ⦄
  {W : Term m} {W′ : Term n} → Value W → Value W′ → G ≢ H → G′ ≢ H′
  → ℰ (suc k) w ρ A
      (W ⟨ _! ⦃ G∼★ = gi ⦄ (idᵍ Gᵍ) ⟩ ⟨ ？_ ⦃ ★∼G = g ⦄ (idᵍ Hᵍ) ⟩)
      (W′ ⟨ _! ⦃ G∼★ = gi′ ⦄ (idᵍ Gᵍ′) ⟩ ⟨ ？_ ⦃ ★∼G = g′ ⦄ (idᵍ Hᵍ′) ⟩)
bad k gi g gi′ g′ v v′ ne ne′ =
  bothBlame k (tag-untag-bad ⦃ G∼★ = gi ⦄ ⦃ ★∼H = g ⦄ v ne)
    (↠-step (pure-step (tag-untag-bad ⦃ G∼★ = gi′ ⦄ ⦃ ★∼H = g′ ⦄ v′ ne′))
      ↠-refl)

＇≢ : ∀ {b α : Fin m} → b ≢ α → _≢_ {A = Ty m} (＇ b) (＇ α)
＇≢ ne refl = ne refl

-- a sealed pair's names are paired
sealedPair : ∀ {w : World (suc k) m n} {α α′ V V′} {P : Prop}
  → Sealed w α α′ V V′ → (∀ {r} → PairIn w α α′ r → ⊥) → P
sealedPair {k = k} {w = w} {α} {α′} {V} {V′} {P} h f = go (down h)
  where
  go : ∃ₚ[ r ∈ Rel (suc k) ] (∥ PairIn w α α′ r ∥
        ∧ ∃ₚ[ s ∈ SealAt α V ] ∃ₚ[ s′ ∈ SealAt α′ V′ ]
            it (proj₂ r) ⌊ w ⌋ (T s) (T s′) (U s) (U s′)) → P
  go (r , (∣ pin ∣ , x)) = absurdₚ (f pin)

nameFromℰ : ∀ k {w : World k m n} {α α′ r} {ρ : Interp Δ m n} {X}
  {νL : Env∼ m} {νR : Env∼ n} (g : νL ⊢★∼ ＇ α) (g′ : νR ⊢★∼ ＇ α′)
  → lookup ρ X ≡ nameE α α′ → PairIn w α α′ r
  → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ ★ V V′
  → ℰ k w ρ (＇ X) (V ⟨ prj? α g ⟩) (V′ ⟨ prj? α′ g′ ⟩)
nameFromℰ zero g g′ eq pin v v′ h = tt
nameFromℰ (suc k) g g′ eq pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (‵ ι) gi nonstar-ι W refl
      , (inj-view (‵ ι′) gi′ nonstar-ι W′ refl , p))) =
  bad k gi g gi′ g′ v v′ (λ ()) (λ ())
nameFromℰ (suc k) g g′ eq pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ★⇒★ gi nonstar-⇒ W refl
      , (inj-view ★⇒★ gi′ nonstar-⇒ W′ refl , p))) =
  bad k gi g gi′ g′ v v′ (λ ()) (λ ())
nameFromℰ (suc k) g g′ eq pin (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view ∀★ gi nonstar-∀ W refl
      , (inj-view ∀★ gi′ nonstar-∀ W′ refl , p))) =
  bad k gi g gi′ g′ v v′ (λ ()) (λ ())
nameFromℰ (suc k) {w} {α} {α′} {ρ = ρ} g g′ eq pin
    (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    with b ≟ α | b′ ≟ α′
nameFromℰ (suc k) {w} {α} {α′} {ρ = ρ} g g′ eq pin
    (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | yes refl | yes refl =
  ℰ-antiL k (pure-step (tag-untag ⦃ G∼★ = gi ⦄ ⦃ ★∼G = g ⦄ v))
    (ℰ-antiR k ⊒-refl
      (↠-step (pure-step (tag-untag ⦃ G∼★ = gi′ ⦄ ⦃ ★∼G = g′ ⦄ v′))
        ↠-refl)
      (ℰ-cong (sym (wkᴵ-refl ρ)) refl refl
        (ℰ-val k v v′ (untag𝒱 k eq h₀))))
nameFromℰ (suc k) {w} g g′ eq pin
    (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | yes refl | no ne′ =
  sealedPair {w = w} p (λ pin₁ → ne′ (partnerL {w = w} pin₁ pin))
nameFromℰ (suc k) {w} g g′ eq pin
    (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | no ne | yes refl =
  sealedPair {w = w} p (λ pin₁ → ne (partnerR {w = w} pin₁ pin))
nameFromℰ (suc k) g g′ eq pin
    (v 《 i 》) (v′ 《 i′ 》)
    (h₀ , (inj-view (＇ b) gi nonstar-X W refl
      , (inj-view (＇ b′) gi′ nonstar-X W′ refl , p)))
    | no ne | no ne′ =
  bad k gi g gi′ g′ v v′ (＇≢ ne) (＇≢ ne′)

------------------------------------------------------------------------
-- The hypotheses one stage down, flipped, and in a future world
------------------------------------------------------------------------

module _ {μ : Env∼ Δ} {ρ : Interp Δ m n} {νL : Env∼ m} {νR : Env∼ n}
    {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR} where

  Reads-⌊⌋ : ∀ {w : World (suc k) m n}
    → Reads w ρ sL sR → Reads ⌊ w ⌋ ρ sL sR
  Reads-⌊⌋ {w = w} r = record
    { eqL = eqL r ; eqR = eqR r ; reflL = reflL r ; reflR = reflR r
    ; tags = λ X ne → down′ X (tags r X ne) }
    where
    down′ : ∀ X → Tag w ρ sL sR X → Tag ⌊ w ⌋ ρ sL sR X
    down′ X t =
      tag (tlook t) (PairIn-⌊⌋ {w = w} {α = tα t} {α′ = tα′ t} (tpin t))
        (toL t) (toR t)
      (fromL t) (fromR t)

  Reads-flip : ∀ {w : World k m n} → Reads w ρ sL sR
    → Reads w ρ (flip-SubstEnv∼ sL) (flip-SubstEnv∼ sR)
  Reads-flip {w = w} r = record
    { eqL = eqL r ; eqR = eqR r
    ; reflL = λ X → Refl-sym (reflL r X)
    ; reflR = λ X → Refl-sym (reflR r X)
    ; tags = λ X ne →
        flipT X (tags r X (λ e → ne (trans (flipᵐ-‼ μ X)
          (cong flipVar∼ e)))) }
    where
    flipT : ∀ X → Tag w ρ sL sR X
      → Tag w ρ (flip-SubstEnv∼ sL) (flip-SubstEnv∼ sR) X
    flipT X t = tag (tlook t) (tpin t) tl tr fl fr
      where
      sy! : ∀ {Θ} {ν : Env∼ Θ} {T : Ty Θ} {c : ν ⊢ ★ ∼ T} {α}
        → TagFrom c α → TagTo (sym∼ c) α
      sy! (g , q) = flip-★∼ g , sym-≅ q
      sy? : ∀ {Θ} {ν : Env∼ Θ} {T : Ty Θ} {c : ν ⊢ T ∼ ★} {α}
        → TagTo c α → TagFrom (sym∼ c) α
      sy? (g , q) = flip-∼★ g , sym-≅ q
      tl : ∀ {v} (e : flipᵐ μ ‼ X ≡ v) (t′ : VarTo★ v)
        → TagTo (toW (flip-SubstEnv∼ sL) X e t′) (tα t)
      tl e to★-dynamic =
        sy! (fromL t (flipVar∼-to-X∼★ (flipᵐ-‼⁻ μ X e)) from★-dynamic)
      tl e to★-cross =
        sy! (fromL t (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X e)) from★-cross)
      tr : ∀ {v} (e : flipᵐ μ ‼ X ≡ v) (t′ : VarTo★ v)
        → TagTo (toW (flip-SubstEnv∼ sR) X e t′) (tα′ t)
      tr e to★-dynamic =
        sy! (fromR t (flipVar∼-to-X∼★ (flipᵐ-‼⁻ μ X e)) from★-dynamic)
      tr e to★-cross =
        sy! (fromR t (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X e)) from★-cross)
      fl : ∀ {v} (e : flipᵐ μ ‼ X ≡ v) (t′ : ★ToVar v)
        → TagFrom (fromW (flip-SubstEnv∼ sL) X e t′) (tα t)
      fl e from★-dynamic =
        sy? (toL t (flipVar∼-to-★∼X (flipᵐ-‼⁻ μ X e)) to★-dynamic)
      fl e from★-cross =
        sy? (toL t (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X e)) to★-cross)
      fr : ∀ {v} (e : flipᵐ μ ‼ X ≡ v) (t′ : ★ToVar v)
        → TagFrom (fromW (flip-SubstEnv∼ sR) X e t′) (tα′ t)
      fr e from★-dynamic =
        sy? (toR t (flipVar∼-to-★∼X (flipᵐ-‼⁻ μ X e)) to★-dynamic)
      fr e from★-cross =
        sy? (toR t (flipVar∼-to-★∼X∼★ (flipᵐ-‼⁻ μ X e)) to★-cross)

  Reads-wk : ∀ {m′ n′} {w : World k m n} {w′ : World k m′ n′}
    (e : w′ ⊒ w) {νL′ : Env∼ m′} {νR′ : Env∼ n′}
    (eνL : ∀ X → νL′ ‼ wkFin (leL e) X ≡ νL ‼ X)
    (eνR : ∀ X → νR′ ‼ wkFin (leR e) X ≡ νR ‼ X)
    → Reads w ρ sL sR
    → Reads w′ (ρ ↑ᴵ e) (renAfter {ν′ = νL′} (wkFin (leL e)) eνL sL)
        (renAfter {ν′ = νR′} (wkFin (leR e)) eνR sR)
  Reads-wk {w = w} {w′} e {νL′} {νR′} eνL eνR r = record
    { eqL = λ X → trans (cong (wkTy p) (eqL r X)) (sym (σL-wk p q ρ X))
    ; eqR = λ X → trans (cong (wkTy q) (eqR r X)) (sym (σR-wk p q ρ X))
    ; reflL = λ X → Refl-ren {μ′ = νL′} (wkFin p) eνL (reflL r X)
    ; reflR = λ X → Refl-ren {μ′ = νR′} (wkFin q) eνR (reflR r X)
    ; tags = λ X ne → wkT X (tags r X ne) }
    where
    p = leL e
    q = leR e
    sL′ = renAfter {ν′ = νL′} (wkFin p) eνL sL
    sR′ = renAfter {ν′ = νR′} (wkFin q) eνR sR
    rn! : ∀ {Θ Θ′} {ν : Env∼ Θ} {ν′ : Env∼ Θ′} {π : Θ ⇒ʳ Θ′}
      (eν : ∀ Y → ν′ ‼ π Y ≡ ν ‼ Y) {T : Ty Θ} {c : ν ⊢ T ∼ ★} {α}
      → TagTo c α → TagTo (rename∼ {μ = ν} {ν′} π eν c) (π α)
    rn! {π = π} eν (g , qq) = rename∼★ π eν g , ren-≅ {ρ = π} eν eν qq
    rn? : ∀ {Θ Θ′} {ν : Env∼ Θ} {ν′ : Env∼ Θ′} {π : Θ ⇒ʳ Θ′}
      (eν : ∀ Y → ν′ ‼ π Y ≡ ν ‼ Y) {T : Ty Θ} {c : ν ⊢ ★ ∼ T} {α}
      → TagFrom c α → TagFrom (rename∼ {μ = ν} {ν′} π eν c) (π α)
    rn? {π = π} eν (g , qq) = rename★∼ π eν g , ren-≅ {ρ = π} eν eν qq
    wkT : ∀ X → Tag w ρ sL sR X → Tag w′ (ρ ↑ᴵ e) sL′ sR′ X
    wkT X t =
      tag look (PairIn-wk e {α = tα t} {α′ = tα′ t} (tpin t)) tl tr fl fr
      where
      look : lookup (ρ ↑ᴵ e) X ≡ nameE (wkFin p (tα t)) (wkFin q (tα′ t))
      look = trans (lookup-map X (wkEntry p q) ρ)
        (trans (cong (wkEntry p q) (tlook t)) (nameE-wk p q (tα t) (tα′ t)))
      tl : ∀ {v} (e′ : μ ‼ X ≡ v) (t′ : VarTo★ v)
        → TagTo (toW sL′ X e′ t′) (wkFin p (tα t))
      tl e′ to★-dynamic = rn! eνL (toL t e′ to★-dynamic)
      tl e′ to★-cross = rn! eνL (toL t e′ to★-cross)
      tr : ∀ {v} (e′ : μ ‼ X ≡ v) (t′ : VarTo★ v)
        → TagTo (toW sR′ X e′ t′) (wkFin q (tα′ t))
      tr e′ to★-dynamic = rn! eνR (toR t e′ to★-dynamic)
      tr e′ to★-cross = rn! eνR (toR t e′ to★-cross)
      fl : ∀ {v} (e′ : μ ‼ X ≡ v) (t′ : ★ToVar v)
        → TagFrom (fromW sL′ X e′ t′) (wkFin p (tα t))
      fl e′ from★-dynamic = rn? eνL (fromL t e′ from★-dynamic)
      fl e′ from★-cross = rn? eνL (fromL t e′ from★-cross)
      fr : ∀ {v} (e′ : μ ‼ X ≡ v) (t′ : ★ToVar v)
        → TagFrom (fromW sR′ X e′ t′) (wkFin q (tα′ t))
      fr e′ from★-dynamic = rn? eνR (fromR t e′ from★-dynamic)
      fr e′ from★-cross = rn? eνR (fromR t e′ from★-cross)

------------------------------------------------------------------------
-- The statement, and its continuation form
------------------------------------------------------------------------

-- the cast lemma at one cast c
CastLemma : ∀ {μ : Env∼ Δ} {A B : Ty Δ} → μ ⊢ A ∼ B → Prop₁
CastLemma {Δ} {μ} {A} {B} c =
  ∀ k {m n} (w : World k m n) (ρ : Interp Δ m n)
  {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
  (sL : SubstEnv∼ μ νL τL) (sR : SubstEnv∼ μ νR τR)
  → Reads w ρ sL sR → ∀ {V V′} → Value V → Value V′ → 𝒱 k w ρ A V V′
  → ℰ k w ρ B (V ⟨ subst∼ sL c ⟩) (V′ ⟨ subst∼ sR c ⟩)

-- a closing renamed into a future world
envL : ∀ {m′} (p : m ≼ m′) (ν : Env∼ m)
  → ∀ X → renameEnv∼ (emb p) ν ‼ wkFin p X ≡ ν ‼ X
envL p ν = renameEnv∼-preserves (emb p) ν

castCont : ∀ {μ : Env∼ Δ} {A B : Ty Δ} (c : μ ⊢ A ∼ B) → CastLemma c
  → ∀ k {m n} {w : World k m n} {ρ : Interp Δ m n}
    {νL : Env∼ m} {νR : Env∼ n} {τL : Δ ⇒ˢ m} {τR : Δ ⇒ˢ n}
    {sL : SubstEnv∼ μ νL τL} {sR : SubstEnv∼ μ νR τR}
  → Reads w ρ sL sR
  → Cont k w ρ A B (cast (subst∼ sL c)) (cast (subst∼ sR c))
castCont c ih zero r = tt
castCont c ih (suc k) {ρ = ρ} {νL} {νR} {sL = sL} {sR} r =
  up (λ {m₁} {n₁} w₁ e V V′ v v′ h →
    ℰ-cong refl
      (sym (≅ᶜ-⟨⟩ V (rns (wkFin (leL e)) (envL (leL e) νL)
        (ren-after _ (envL (leL e) νL) sL) c)))
      (sym (≅ᶜ-⟨⟩ V′ (rns (wkFin (leR e)) (envL (leR e) νR)
        (ren-after _ (envL (leR e) νR) sR) c)))
      (ih (suc k) w₁ (ρ ↑ᴵ e) _ _
        (Reads-wk e (envL (leL e) νL) (envL (leR e) νR) r) v v′ h))
  , castCont c ih k (Reads-⌊⌋ r)
