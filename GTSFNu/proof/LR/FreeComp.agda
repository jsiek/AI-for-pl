module proof.LR.FreeComp where

-- File Charter:
--   * Parametricity for `∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y`, for compiled
--     programs, from the relation that proves the dynamic gradual
--     guarantee (notes/one-relation.md): what F [ A ] [ B ] f a returns
--     is, up to a renaming of the store's names, what f returns from a,
--     where a may be under reflexive proxies (`comp`).
--   * The other instance is `F [ ℕ ] [ ℕ ] (λx. 0) 0`, which returns.  X
--     is related by "a, under proxies, against 0" (`Proxies`), Y by
--     "a value f returns from such an argument, against 0" (`Answers`).
--   * `leftRun`: a typed left program against a constant.
--   * `proof.Contextual.FreeComp` concludes that F [ A ] [ B ] f a and
--     f a are contextually equivalent.

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Sum using (inj₁; inj₂)
open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤1+n; ≤-trans)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec using () renaming ([] to []ᵛ)
open import Level using (Lift; lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; subst; cong; cong₂)

open import Types
open import TyStore using (TyStore)
open import Consistency using (Env∼; X♯; _‼_; _↪ᵗ_; toRenameᵗ; flipᵐ;
  id↪ᵗ; wk↪ᵗ; ε↪ᵗ; _∘↪_)
open import Coercion using (_⊢_⇝_; id; _♯_; _♭_; _↦_; replaceTy; 〖_,_↑_〗♯;
  ♯-id; ♯-↦; ♯-seal; ♯-unseal)
open import CastTerms hiding (subst)
open import Reduction
open import Elaborate using (tyApp; compileᴱ)
import GradualTerms as G
open G using () renaming (_∣_⊢_⦂_ to _∣ᴳ_⊢_⦂_)
open import Primitives using (Const; κℕ)
open import proof.TermRename using (renameᵗᵐ-id; renameᵗᵐ-∘)
open import proof.ReflexiveProxy
open import proof.LR.Precision
open import proof.LR.Desc using (Tag; seals; desc)
open import proof.LR.World
open import proof.LR.Steps
open import proof.LR.Relation
open import proof.LR.Frame
open import proof.LR.WorldProps
open import proof.LR.InterpProps
open import proof.LR.Monotone using (𝒱≤-cast; 𝒱-down)
open import proof.LR.Expression
open import proof.LR.TyAppReveal using (okNew)
open import proof.LR.Semantic using (liftsᵗ)
open import proof.TypeSafety.Progress using (progress; done; step; crash)
open import proof.TypeSafety.Preservation using (preservation)
open import proof.LR.Guarantee using (w₀)
open import proof.LR.Refl using (reflℰ)
open import proof.LR.Observe
open import proof.LR.FreeTheorems
open import proof.LR.ConvBase using (ℰ-zero)
open import proof.LR.FreeIter using (ℰ-pure)
open import proof.LR.FreeK using (Proxied; bare; proxied-typed; Proxies;
  settle; isTy-fresh)

open At

private
  variable
    m n : TyCtx

------------------------------------------------------------------------
-- A typed left program against a constant
------------------------------------------------------------------------

-- the tag of a name the left allocates alone: nothing asks for it
free : ∀ {ΔL ΔR} → Tag (suc ΔL) ΔR
free = nothing , seals zero [] [] (desc {Φ = []} (ι⊑ι {ι = `ℕ}) []ᵛ []ᵛ)

leftRun : ∀ n (w : World) P (κ : Const) {M : Term (ΔL w)}
    {Σ : TyStore (ΔL w)} {T}
  → ⟨ ΔL w , Σ , [] ⟩ ⊢ M ⦂ T
  → (∀ {m Θ} {χs : StoreChanges (ΔL w) m} {V : Term m}
       → M —↠[ χs ] V → Value V → ∀ k → rel P k V ($ {Θ} κ))
  → 𝒪 ≺ n w P M ($ κ)
leftRun zero w P κ t K = 𝒪-zero ≺ w P
leftRun (suc n) w P κ t K with progress t
leftRun (suc n) w P κ t K | done v =
  𝒪-value ≺ (suc n) w P v ($ κ) (K ↠-refl v (suc n))
leftRun (suc n) w P κ t K | crash refl =
  inj₂ (inj₁ (zero , _ , [] , s≤s z≤n , none))
leftRun (suc n) w P κ t K | step {χ = keep} s =
  𝒪-anti-≺ P {w = w} (done refl) (tag w) (okL w) (more s none) ↠-refl
    (leftRun n w P κ (preservation t s) (λ r → K (↠-step s r)))
leftRun (suc n) w P κ t K | step {χ = bind A} s =
  𝒪-anti-≺ P {w = w} (done refl) (newTags w id↪ᵗ free)
    (okNew w id↪ᵗ free (id↪ᵗ ∘↪ wk↪ᵗ) (∘↪-idˡ wk↪ᵗ)) (more s none) ↠-refl
    (leftRun n (leftW w free) P κ (preservation t s)
      (λ r → K (↠-step s r)))

------------------------------------------------------------------------
-- What f returns from a
------------------------------------------------------------------------

-- V is a value that f returns from a under proxies, renamed
record Answer (A : Ty 0) (f a : Term 0) {m} (V : Term m) : Set where
  constructor answer
  field
    {Δᵃ Δᵛ} : TyCtx
    {fᵃ aᵃ} : Term Δᵃ
    {ans} : Term Δᵛ
    {χs} : StoreChanges Δᵃ Δᵛ
    isFun : IsTm f fᵃ
    isArg : Proxied A a aᵃ
    argValue : Value aᵃ
    run : fᵃ · aᵃ —↠[ χs ] ans
    ansValue : Value ans
    emb : Δᵛ ↪ᵗ m
    is : V ≡ renameᵗᵐ emb ans

Answers : Ty 0 → Term 0 → Term 0 → PRel
rel (Answers A f a) k V V′ = Answer A f a V × V′ ≡ $ (κℕ 0)
relRen (Answers A f a) πL πR (answer i j v r u ρ refl , refl) =
  answer i j v r u (πL ∘↪ ρ) (renameᵗᵐ-∘ πL ρ _) , refl
relDown (Answers A f a) r = r

------------------------------------------------------------------------
-- ∀X. ∀Y. (X ⇒ Y) ⇒ X ⇒ Y
------------------------------------------------------------------------

CBody : Ty 2
CBody = (＇ suc zero ⇒ ＇ zero) ⇒ ＇ suc zero ⇒ ＇ zero

-- the body at X := T, under the binder of Y
CInst : Ty 0 → Ty 1
CInst T = (⇑ᵗ T ⇒ ＇ zero) ⇒ ⇑ᵗ T ⇒ ＇ zero

-- F [ T ] [ S ]
cApp₂ : Term 0 → Ty 0 → Ty 0 → Term 0
cApp₂ F T S = tyApp (tyApp F (`∀ CBody) T) (CInst T) S

module Compᴾ {F : Term 0} {A B : Ty 0} {f a : Term 0}
    (vf : Value f) (va : Value a)
    (tf : ∅⊢ f ⦂ (A ⇒ B)) (ta : ∅⊢ a ⦂ A)
    -- the right instance's types, ℕ; a parameter, so that renaming it
    -- does not compute
    {N₀ : Ty 0} (tf₀ : ∅⊢ ƛ $ (κℕ 0) ⦂ (N₀ ⇒ N₀)) (ta₀ : ∅⊢ $ (κℕ 0) ⦂ N₀)
    where

  -- the right instance's arguments
  f₀ a₀ : Term 0
  f₀ = ƛ $ (κℕ 0)
  a₀ = $ (κℕ 0)

  RX RY : PRel
  RX = Proxies A N₀ a a₀
  RY = Answers A f a

  x¹ : pair (pair []) ∋ suc zero ↔ suc zero
  x¹ = ↔-pair ↔-here

  Yᵖ : pair (pair []) ⊢ ＇ zero ⊑ ＇ zero
  Yᵖ = X⊑Y ↔-here

  X¹ : pair (pair []) ⊢ ＇ suc zero ⊑ ＇ suc zero
  X¹ = X⊑Y x¹

  gᵖ : pair (pair []) ⊢ ＇ suc zero ⇒ ＇ zero ⊑ ＇ suc zero ⇒ ＇ zero
  gᵖ = ⇒⊑⇒ X¹ Yᵖ

  p : pair (pair []) ⊢ CBody ⊑ CBody
  p = ⇒⊑⇒ gᵖ gᵖ

  -- f applied to a under proxies, against (λx. 0) applied to a value
  answers : ∀ {d} → d ≡ ≺ → ∀ n (w : World) {Fl V} {Fr V′ : Term (storeR w)}
    → IsTm f Fl → IsTm f₀ Fr → Proxied A a V → Value V → Value V′
    → 𝒪 d n w RY (Fl · V) (Fr · V′)
  answers refl n w i (ρ , refl) j v v′ =
    𝒪-anti-≺ RY {w = w} (Steps-keep (pre w)) (tag w) (okR w) none
      (↠-step (pure-step (β v′)) ↠-refl)
      (leftRun n w RY (κℕ 0) {Σ = liftsᵗ _}
        (⊢· (isTm-typed i refl tf) (proxied-typed j refl ta))
        (λ r u k → answer i j v r u id↪ᵗ (sym (renameᵗᵐ-id _)) , refl))

  -- the function argument, unsealing its argument at X and sealing its
  -- result at Y, is related at X ⇒ Y
  fun𝒱 : ∀ {d} → d ≡ ≺ → ∀ k
      {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)} {αL αR βL βR}
    → At A N₀ RX w δ (suc zero) (suc zero) αL αR
    → At B N₀ RY w δ zero zero βL βR
    → ∀ {Fl Fr} → IsTm f Fl → IsTm f₀ Fr
    → ∀ {μ μ₁ : Env∼ (ΔL w)} {ν ν₁ : Env∼ (storeR w)}
      {γL γR RL RR SL SR GL GL′ GR GR′}
      {oL : flipᵐ μ ‼ αL ≡ X♯} {oR : flipᵐ ν ‼ αR ≡ X♯}
      {sL : μ₁ ‼ βL ≡ X♯} {sR : ν₁ ‼ βR ≡ X♯}
      {gL : flipᵐ μ₁ ⊢ GL ⇝ GL′} {gR : flipᵐ ν₁ ⊢ GR ⇝ GR′}
    → Refl⇝ gL → IsTy A GL → IsTy A GL′
    → Refl⇝ gR → IsTy N₀ GR → IsTy N₀ GR′
    → IsTy A RL → IsTy N₀ RR → IsTy B SL → IsTy N₀ SR
    → 𝒱 d k gᵖ w δ
        (Fl ⟨ gL ↦ _♯_ {μ = μ₁} βL SL ⦃ sL ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ μ} αL RL ⦃ oL ⦄ ↦ id {μ = μ} (＇ γL) ⟩)
        (Fr ⟨ gR ↦ _♯_ {μ = ν₁} βR SR ⦃ sR ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ ν} αR RR ⦃ oR ⦄ ↦ id {μ = ν} (＇ γR) ⟩)
  fun𝒱 {d} eq k {w} {δ} hX hY {Fl} {Fr} i i′ {μ} {μ₁} {ν} {ν₁}
      {γL} {γR} {RL} {RR} {SL} {SR} {oL = oL} {oR} {sL} {sR} {gL} {gR}
      rg t₁ t₂ rg′ t₁′ t₂′ tR tR′ tS tS′ = split d (body eq)
   where
   L : Term (ΔL w)
   L = Fl ⟨ gL ↦ _♯_ {μ = μ₁} _ SL ⦃ sL ⦄ ⟩
         ⟨ _♭_ {μ = flipᵐ μ} _ RL ⦃ oL ⦄ ↦ id {μ = μ} (＇ γL) ⟩

   L′ : Term (storeR w)
   L′ = Fr ⟨ gR ↦ _♯_ {μ = ν₁} _ SR ⦃ sR ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ ν} _ RR ⦃ oR ⦄ ↦ id {μ = ν} (＇ γR) ⟩

   split : ∀ d → funRel d k X¹ Yᵖ w δ L L′ → 𝒱 d k gᵖ w δ L L′
   split ≺ r = r
   split ≻ r = r

   body : ∀ {d} → d ≡ ≺ → funRel d k X¹ Yᵖ w δ L L′
   body {d} eq {w′} e {n′} le Wl Wr vl vr rv tv =
    ℰᵍ-map d n′ w′
      (λ le′ w″ e′ V V′ → 𝒱≤-cast d le′ (≤′-trans le′ le) Yᵖ w″)
      (go n′ (𝒱≤-cast d le ≤′-refl X¹ w′ rv))
    where
    il = isTm-ren (ρL e) i
    ir = isTm-ren (ρS e) i′
    vfl = isTm-value il vf
    vfr = isTm-value ir (ƛ _)

    go : ∀ j → 𝒱 d j X¹ w′ (δ ↑ᴵ e) Wl Wr
      → ℰ d j Yᵖ w′ (δ ↑ᴵ e) (renameᵗᵐ (ρL e) L · Wl)
          (renameᵗᵐ (ρS e) L′ · Wr)
    go zero r = ℰ-zero d Yᵖ w′
    go (suc j) r =
      ℰ-pure d j Yᵖ w′ (β-⇒ (vfl 《 fun 》) vl) (β-⇒ (vfr 《 fun 》) vr)
        (ℰ-bind d j Yᵖ Yᵖ w′ (cast _) (cast _)
          (ℰᵍ-bind₂ d j w′ Yᵖ (just (app₂ _ (vfl 《 fun 》)))
            (just (app₂ _ (vfr 《 fun 》)))
            (unseal d j x¹ ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e hX) (isTy-ren _ tR)
              (isTy-ren _ tR′) vl vr (𝒱-down d (n≤1+n j) X¹ w′ r))
            call)
          leave)
      where
      leave : ∀ {w″} (e₁ : w″ ⊒ w′) {n₁} → n₁ ≤ j → ∀ {V V′}
        → Value V → Value V′ → 𝒱 d n₁ Yᵖ w″ ((δ ↑ᴵ e) ↑ᴵ e₁) V V′ → _
      leave {w″} e₁ {zero} le₁ v v′ q = ℰ-zero d Yᵖ w″
      leave {w″} e₁ {suc n₁} le₁ v v′ q =
        ℰ-pure d n₁ Yᵖ w″ (β-id v) (β-id v′)
          (ℰ-value d n₁ Yᵖ w″ v v′ (𝒱-down d (n≤1+n n₁) Yᵖ w″ q))

      call : ∀ {w″} (e₁ : w″ ⊒ w′) {n₁} (le₁ : n₁ ≤′ j) → ∀ {V V′}
        → Value V → Value V′ → Lift _ (rel RX n₁ V V′) → _
      call {w″} e₁ {zero} le₁ v v′ q = ℰ-zero d Yᵖ w″
      call {w″} e₁ {suc n₁} le₁ v v′ (lift (q , q′)) =
        ℰ-pure d n₁ Yᵖ w″ (β-⇒ (isTm-value il₁ vf) v)
          (β-⇒ (isTm-value ir₁ (ƛ _)) v′)
          (ℰᵍ-bind₂ d n₁ w″ Yᵖ (just (cast _)) (just (cast _))
            (settle d n₁ w″ RY {C = λ M → _ · M} {C′ = λ M → _ · M}
              (λ s → ξ-·₂ (isTm-value il₁ vf) (pure-step s) refl)
              (λ s → ξ-·₂ (isTm-value ir₁ (ƛ _)) (pure-step s) refl)
              (Refl-ren _ _ (Refl-ren _ _ rg)) (ty₂ t₁) (ty₂ t₂)
              (Refl-ren _ _ (Refl-ren _ _ rg′)) (ty₂ t₁′) (ty₂ t₂′)
              v v′ q q′
              (λ l _ x x′ y y′ → answers eq l w″ il₁ ir₁ y x x′))
            (λ { {w₃} e₂ {n₂} le₂ u u′ (lift y) →
              ℰ-value d n₂ Yᵖ w₃ (u 《 seal ⦃ _ ⦄ 》) (u′ 《 seal ⦃ _ ⦄ 》)
                (sealed-in d n₂ ↔-here ⦃ _ ⦄ ⦃ _ ⦄
                  (At-↑ e₂ (At-↑ e₁ (At-↑ e hY)))
                  (isTy-ren _ (ty₂ tS)) (isTy-ren _ (ty₂ tS′)) y) }))
        where
        il₁ = isTm-ren (ρL e₁) il
        ir₁ = isTm-ren (ρS e₁) ir
        ty₂ : ∀ {S m₁ m₂ m₃} {ρ₁ : m₁ ⇒ʳ m₂} {ρ₂ : m₂ ⇒ʳ m₃} {R}
          → IsTy S R → IsTy S (renameᵗ ρ₂ (renameᵗ ρ₁ R))
        ty₂ t = isTy-ren _ (isTy-ren _ t)

  -- the right function argument is typed at X ⇒ Y
  fun-typed : ∀
      {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)} {αL αR βL βR}
    → At A N₀ RX w δ (suc zero) (suc zero) αL αR
    → At B N₀ RY w δ zero zero βL βR
    → ∀ {Fr} → IsTm f₀ Fr
    → ∀ {ν ν₁ : Env∼ (storeR w)} {RR SR GR GR′}
      {oR : flipᵐ ν ‼ αR ≡ X♯} {sR : ν₁ ‼ βR ≡ X♯}
      {gR : flipᵐ ν₁ ⊢ GR ⇝ GR′}
    → Refl⇝ gR → IsTy N₀ GR → IsTy N₀ GR′ → IsTy N₀ RR → IsTy N₀ SR
    → Typedᴿ w (δr δ (suc zero) ⇒ δr δ zero)
        (Fr ⟨ gR ↦ _♯_ {μ = ν₁} βR SR ⦃ sR ⦄ ⟩
          ⟨ _♭_ {μ = flipᵐ ν} αR RR ⦃ oR ⦄ ↦ id {μ = ν} (＇ βR) ⟩)
  fun-typed {αR = αR} {βR = βR} hX hY i′ rg t₁ t₂ tR tS
      with isTy-≡ tR (boundA hX) | isTy-≡ tS (boundA hY)
        | isTy-≡ t₁ (boundA hX)
  fun-typed {αR = αR} {βR = βR} hX hY i′ rg t₁ t₂ tR tS
      | refl | refl | refl =
    typedᴿ (＇ αR ⇒ ＇ βR) (cong₂ _⇒_ (rightA hX) (rightA hY))
      (⊢⟨⟩ (⊢⟨⟩ (isTm-typed i′ (cong₂ _⇒_ t₂ (boundA hY))
            tf₀) (_ ↦ _)
          (♯-↦ (Refl-⊢♯ rg) (♯-seal (storeA hY)))) (_ ↦ _)
        (♯-↦ (♯-unseal (storeA hX)) ♯-id))

  -- the second application: the argument under k, then sealed at X, the
  -- result unsealed at Y
  second : ∀ {d} → d ≡ ≺ → ∀ j
      {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)} {αL αR βL βR}
    → At A N₀ RX w δ (suc zero) (suc zero) αL αR
    → At B N₀ RY w δ zero zero βL βR
    → ∀ {U U′ V V′} → Value U → Value U′ → 𝒱 d j gᵖ w δ U U′
    → IsTm a V → IsTm a₀ V′
    → ∀ {μ μ₁ : Env∼ (ΔL w)} {ν ν₁ : Env∼ (storeR w)}
      {γL γR RL RR SL SR KL KL′ KR KR′}
      {cL : flipᵐ μ ‼ αL ≡ X♯} {cR : flipᵐ ν ‼ αR ≡ X♯}
      {uL : μ₁ ‼ βL ≡ X♯} {uR : ν₁ ‼ βR ≡ X♯}
      {kL : flipᵐ μ₁ ⊢ KL ⇝ KL′} {kR : flipᵐ ν₁ ⊢ KR ⇝ KR′}
    → Refl⇝ kL → IsTy A KL → IsTy A KL′
    → Refl⇝ kR → IsTy N₀ KR → IsTy N₀ KR′
    → IsTy A RL → IsTy N₀ RR → IsTy B SL → IsTy N₀ SR
    → 𝒪 d j w RY
        ((U ⟨ _♯_ {μ = flipᵐ μ} αL RL ⦃ cL ⦄ ↦ id {μ = μ} (＇ γL) ⟩
            ⟨ kL ↦ _♭_ {μ = μ₁} βL SL ⦃ uL ⦄ ⟩) · V)
        ((U′ ⟨ _♯_ {μ = flipᵐ ν} αR RR ⦃ cR ⦄ ↦ id {μ = ν} (＇ γR) ⟩
            ⟨ kR ↦ _♭_ {μ = ν₁} βR SR ⦃ uR ⦄ ⟩) · V′)
  second {d} eq zero {w} hX hY u u′ r i i′ rk t₁ t₂ rk′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-zero d w RY
  second {d} eq (suc j) {w} {δ} hX hY u u′ r i i′
      rk t₁ t₂ rk′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-pure d j w RY (β-⇒ (u 《 fun 》) (isTm-value i va))
      (β-⇒ (u′ 《 fun 》) (isTm-value i′ ($ _)))
      (settle d j w RY {C = λ M → (_ · M) ⟨ _ ⟩} {C′ = λ M → (_ · M) ⟨ _ ⟩}
        (λ s → ξ-⟨⟩ (ξ-·₂ (u 《 fun 》) (pure-step s) refl) refl)
        (λ s → ξ-⟨⟩ (ξ-·₂ (u′ 《 fun 》) (pure-step s) refl) refl)
        rk t₁ t₂ rk′ t₁′ t₂′ (isTm-value i va) (isTm-value i′ ($ _))
        (bare i) (bare i′) sealing)
    where
    leave : ∀ {w′} (e : w′ ⊒ w) {n′} → ∀ {V V′}
      → Value V → Value V′ → 𝒱 d n′ Yᵖ w′ (δ ↑ᴵ e) V V′ → _
    leave {w′} e {zero} v v′ q = 𝒪-zero d w′ RY
    leave {w′} e {suc n′} v v′ q =
      𝒪-keep d n′ w′ RY (ξ-⟨⟩ (pure-step (β-id v)) refl)
        (ξ-⟨⟩ (pure-step (β-id v′)) refl)
        (unseal d n′ ↔-here ⦃ _ ⦄ ⦃ _ ⦄ (At-↑ e hY) (isTy-ren _ tS)
          (isTy-ren _ tS′) v v′ (𝒱-down d (n≤1+n n′) Yᵖ w′ q))

    sealing : ∀ l → l ≤ j → ∀ {W W′} → Value W → Value W′
      → Proxied A a W → Proxied N₀ a₀ W′ → _
    sealing zero le v v′ y y′ = 𝒪-zero d w RY
    sealing (suc l) le v v′ y y′ =
      𝒪-keep d l w RY (ξ-⟨⟩ (pure-step (β-⇒ u v)) refl)
        (ξ-⟨⟩ (pure-step (β-⇒ u′ v′)) refl)
        (𝒪-bind d l w RY (cast _ ∷ cast _ ∷ []) (cast _ ∷ cast _ ∷ [])
          (apply d l X¹ Yᵖ w (𝒱-down d (≤-trans le (n≤1+n j)) gᵖ w r)
            (v 《 seal ⦃ _ ⦄ 》) (v′ 《 seal ⦃ _ ⦄ 》)
            (sealed-in d l x¹ ⦃ _ ⦄ ⦃ _ ⦄ hX tR tR′ (y , y′))
            (seal-typed ⦃ _ ⦄ hX tR′ (proxied-typed y′ tR′ ta₀)))
          (λ e le′ g g′ s → leave e g g′ (result d le′ Yᵖ e s)))

  -- the first application: F receives f under both binders' coercions
  first : ∀ {d} → d ≡ ≺ → ∀ j
      {w : World} {δ : Interp 2 2 (ΔL w) (ΔR w)} {αL αR βL βR}
    → At A N₀ RX w δ (suc zero) (suc zero) αL αR
    → At B N₀ RY w δ zero zero βL βR
    → ∀ {U U′ Fl Fr V V′} → Value U → Value U′ → 𝒱 d j p w δ U U′
    → IsTm f Fl → IsTm f₀ Fr → IsTm a V → IsTm a₀ V′
    → ∀ {μ μ₁ : Env∼ (ΔL w)} {ν ν₁ : Env∼ (storeR w)}
      {δL δR RL RR SL SR GL GL′ GR GR′ KL KL′ KR KR′}
      {oL : flipᵐ (flipᵐ μ) ‼ αL ≡ X♯} {oR : flipᵐ (flipᵐ ν) ‼ αR ≡ X♯}
      {cL : flipᵐ μ ‼ αL ≡ X♯} {cR : flipᵐ ν ‼ αR ≡ X♯}
      {sL : flipᵐ μ₁ ‼ βL ≡ X♯} {sR : flipᵐ ν₁ ‼ βR ≡ X♯}
      {uL : μ₁ ‼ βL ≡ X♯} {uR : ν₁ ‼ βR ≡ X♯}
      {gL : flipᵐ (flipᵐ μ₁) ⊢ GL ⇝ GL′} {gR : flipᵐ (flipᵐ ν₁) ⊢ GR ⇝ GR′}
      {kL : flipᵐ μ₁ ⊢ KL ⇝ KL′} {kR : flipᵐ ν₁ ⊢ KR ⇝ KR′}
    → Refl⇝ gL → IsTy A GL → IsTy A GL′
    → Refl⇝ gR → IsTy N₀ GR → IsTy N₀ GR′
    → Refl⇝ kL → IsTy A KL → IsTy A KL′
    → Refl⇝ kR → IsTy N₀ KR → IsTy N₀ KR′
    → IsTy A RL → IsTy N₀ RR → IsTy B SL → IsTy N₀ SR
    → 𝒪 d j w RY
        (((U ⟨ (_♭_ {μ = flipᵐ (flipᵐ μ)} αL RL ⦃ oL ⦄
                  ↦ id {μ = flipᵐ μ} (＇ βL))
                ↦ (_♯_ {μ = flipᵐ μ} αL RL ⦃ cL ⦄ ↦ id {μ = μ} (＇ δL)) ⟩
              ⟨ (gL ↦ _♯_ {μ = flipᵐ μ₁} βL SL ⦃ sL ⦄)
                ↦ (kL ↦ _♭_ {μ = μ₁} βL SL ⦃ uL ⦄) ⟩) · Fl) · V)
        (((U′ ⟨ (_♭_ {μ = flipᵐ (flipᵐ ν)} αR RR ⦃ oR ⦄
                  ↦ id {μ = flipᵐ ν} (＇ βR))
                ↦ (_♯_ {μ = flipᵐ ν} αR RR ⦃ cR ⦄ ↦ id {μ = ν} (＇ δR)) ⟩
              ⟨ (gR ↦ _♯_ {μ = flipᵐ ν₁} βR SR ⦃ sR ⦄)
                ↦ (kR ↦ _♭_ {μ = ν₁} βR SR ⦃ uR ⦄) ⟩) · Fr) · V′)
  first {d} eq zero {w} hX hY u u′ r k k′ i i′ rg g₁ g₂ rg′ g₁′ g₂′
      rk t₁ t₂ rk′ t₁′ t₂′ tR tR′ tS tS′ = 𝒪-zero d w RY
  first {d} eq (suc zero) {w} hX hY u u′ r k k′ i i′ rg g₁ g₂ rg′ g₁′ g₂′
      rk t₁ t₂ rk′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-keep d zero w RY
      (ξ-·₁ (pure-step (β-⇒ (u 《 fun 》) (isTm-value k vf))) refl)
      (ξ-·₁ (pure-step (β-⇒ (u′ 《 fun 》) (isTm-value k′ (ƛ _)))) refl)
      (𝒪-zero d w RY)
  first {d} eq (suc (suc j)) {w} {δ} hX hY {V = V} {V′} u u′ r k k′ i i′
      rg g₁ g₂ rg′ g₁′ g₂′ rk t₁ t₂ rk′ t₁′ t₂′ tR tR′ tS tS′ =
    𝒪-keep d (suc j) w RY
      (ξ-·₁ (pure-step (β-⇒ (u 《 fun 》) (isTm-value k vf))) refl)
      (ξ-·₁ (pure-step (β-⇒ (u′ 《 fun 》) (isTm-value k′ (ƛ _)))) refl)
      (𝒪-keep d j w RY
        (ξ-·₁ (ξ-⟨⟩ (pure-step (β-⇒ u (isTm-value k vf 《 fun 》))) refl) refl)
        (ξ-·₁ (ξ-⟨⟩ (pure-step (β-⇒ u′ (isTm-value k′ (ƛ _) 《 fun 》))) refl)
          refl)
        (𝒪-bind d j w RY (cast _ ∷ cast _ ∷ app₁ V ∷ [])
          (cast _ ∷ cast _ ∷ app₁ V′ ∷ [])
          (apply d j gᵖ gᵖ w (𝒱-down d (n≤1+n (suc j)) p w r)
            (isTm-value k vf 《 fun 》 《 fun 》)
            (isTm-value k′ (ƛ _) 《 fun 》 《 fun 》)
            (fun𝒱 eq j hX hY k k′ rg g₁ g₂ rg′ g₁′ g₂′ tR tR′ tS tS′)
            (fun-typed hX hY k′ rg′ g₁′ g₂′ tR′ tS′))
          (λ {w′} e {n′} le g g′ s →
            second eq n′ (At-↑ e hX) (At-↑ e hY) g g′ (result d le gᵖ e s)
              (isTm-ren _ i) (isTm-ren _ i′)
              (Refl-ren _ _ rk) (isTy-ren _ t₁) (isTy-ren _ t₂)
              (Refl-ren _ _ rk′) (isTy-ren _ t₁′) (isTy-ren _ t₂′)
              (isTy-ren _ tR) (isTy-ren _ tR′)
              (isTy-ren _ tS) (isTy-ren _ tS′))))

  cX : (T : Ty 0) → _ ⊢ `∀ CBody ⇝ replaceTy zero (⇑ᵗ T) (`∀ CBody)
  cX T = 〖 zero , ⇑ᵗ T ↑ `∀ CBody 〗♯

  cY : (T S : Ty 0) → _ ⊢ CInst T ⇝ replaceTy zero (⇑ᵗ S) (CInst T)
  cY T S = 〖 zero , ⇑ᵗ S ↑ CInst T 〗♯

  c𝒪 : (∀ n → ℰ ≺ n (∀⊑∀ (∀⊑∀ p)) w₀ closedI F F)
    → ∀ n
    → 𝒪 ≺ n w₀ RY (cApp₂ F A B · f · a) (cApp₂ F N₀ N₀ · f₀ · a₀)
  c𝒪 hF =
    atPair A N₀ RX RY (∀⊑∀ p) Fl Fr (cX A) (cX N₀) ≺ (K refl) hF
    where
    Fl Fr : Frames 0
    Fl = bodyν B (cY A B) ∷ app₁ f ∷ app₁ a ∷ []
    Fr = bodyν N₀ (cY N₀ N₀) ∷ app₁ f₀ ∷ app₁ a₀ ∷ []

    -- the outer binder's reveal, then the inner binder
    K : ∀ {d} → d ≡ ≺ → Reveals A N₀ RX RY (∀⊑∀ p) Fl Fr (cX A) (cX N₀) d
    K {d} eq {w = w} {zero} ρ ρ′ π π′ h u u′ r = 𝒪-zero d w RY
    K {d} eq {w = w} {suc k} ρ ρ′ π π′ {δ} h {U} {U′} u u′ r = go k refl
      where
      open Fresh B N₀ RY w
        {renameᵗ (toRenameᵗ π′)
          (renameᵗ (toRenameᵗ (id↪ᵗ ∘↪ wk↪ᵗ)) (renameᵗ (toRenameᵗ ρ′) N₀))}
        (isTy-ren _ (isTy-ren _ (isTy-ren _ isTy₀)))

      clause : ∀ d → 𝒱 d (suc k) (∀⊑∀ p) w δ U U′
        → allPair d (suc k) p w δ U U′
      clause ≺ r₁ = r₁
      clause ≻ r₁ = r₁

      -- the clause's body is read at the stage left after the
      -- allocation and `β-∀•`; the new left name's tag depends on it
      go : ∀ j → j ≡ k → 𝒪 d (suc j) w RY _ _
      go zero refl =
        𝒪-pair d zero w RY np (proj₁
            (clause d r (⊒-refl w) (≤′-step ≤′-refl) np))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ []) (more (ν-step (u 《 all 》)) none))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ [])
            (more (ν-step (u′ 《 all 》)) none))
          (𝒪-zero d (pairW w np _) RY)
      go (suc l) refl =
        𝒪-pair d (suc l) w RY np t
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ []) (more (ν-step (u 《 all 》)) none))
          (plugs-steps (app₁ _ ∷ app₁ _ ∷ [])
            (more (ν-step (u′ 《 all 》)) none))
          inner
        where
        bodies = clause d r (⊒-refl w) (≤′-step (≤′-step ≤′-refl)) np
        t = proj₁ bodies

        inner : 𝒪 d (suc l) (pairW w np t) RY _ _
        inner =
         𝒪-keep d l (pairW w np t) RY
          (ξ-·₁ (ξ-·₁ (ξ-⟨⟩ (pure-step (β-∀• u)) refl) refl) refl)
          (ξ-·₁ (ξ-·₁ (ξ-⟨⟩ (pure-step (β-∀• u′)) refl) refl) refl)
          (𝒪-bind d l (pairW w np t) RY
            (cast _ ∷ cast _ ∷ app₁ _ ∷ app₁ _ ∷ [])
            (cast _ ∷ cast _ ∷ app₁ _ ∷ app₁ _ ∷ [])
            (ℰᵍ-≡ (cong _• (renameᵗᵐ-id U)) (cong _• (renameᵗᵐ-id U′))
              (proj₂ bodies))
            (λ e le v v′ s →
              first eq _ (At-↑ e (At-old np _ h)) (At-↑ e (at-new _ _)) v v′
                (𝒱≤-cast d (≤′-trans le (≤′-step (≤′-step ≤′-refl))) ≤′-refl
                  p _ s)
                (tm (tmArg ρ π)) (ε↪ᵗ , refl)
                (tm (tmArg ρ π)) (ε↪ᵗ , refl)
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-gen zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-fresh A _))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-gen zero (⇑ᵗ N₀) suc N₀ ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-fresh N₀ _))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-con zero (⇑ᵗ B) suc A ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-fresh A _)) (ty (isTy-ren suc isTy₀))
                (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _ (Refl-ren _ _
                  (refl-con zero (⇑ᵗ N₀) suc N₀ ⦃ _ ⦄ (λ Y ()))))))
                (ty (isTy-fresh N₀ _)) (ty (isTy-ren suc isTy₀))
                (isTy-ren _ (isTy-ren _ (isTy-ren _
                  (isTy-ren suc (isTy-ren suc isTy₀)))))
                (isTy-ren _ (isTy-ren _ (isTy-ren _
                  (isTy-ren suc (isTy-ren suc isTy₀)))))
                (ty (isTy-ren suc isTy₀)) (ty (isTy-ren suc isTy₀))))
          where
          -- the frames are renamed four times, the arguments five
          tm : ∀ {c m₁ m₂ m₃} {ρ₁ : m₁ ↪ᵗ m₂} {ρ₂ : m₂ ↪ᵗ m₃} {M}
            → IsTm c M → IsTm c (renameᵗᵐ ρ₂ (renameᵗᵐ ρ₁ M))
          tm i = isTm-ren _ (isTm-ren _ i)

          ty : ∀ {S m₁ m₂ m₃ m₄ m₅} {f₁ : m₁ ⇒ʳ m₂} {f₂ : m₂ ⇒ʳ m₃}
              {f₃ : m₃ ⇒ʳ m₄} {f₄ : m₄ ⇒ʳ m₅} {R}
            → IsTy S R
            → IsTy S (renameᵗ f₄ (renameᵗ f₃ (renameᵗ f₂ (renameᵗ f₁ R))))
          ty i = isTy-ren _ (isTy-ren _ (isTy-ren _ (isTy-ren _ i)))

------------------------------------------------------------------------
-- The theorem, for compiled programs
------------------------------------------------------------------------

comp : ∀ {M : G.GTerm zero} (M⊢ : zero ∣ᴳ [] ⊢ M ⦂ `∀ (`∀ CBody))
    {A B : Ty 0} {f a : Term 0} {m : ℕ}
    {χs : StoreChanges 0 m} {W : Term m}
  → Value f → Value a → ∅⊢ f ⦂ (A ⇒ B) → ∅⊢ a ⦂ A
  → cApp₂ (compileᴱ M⊢) A B · f · a —↠[ χs ] W → Value W
  → Answer A f a W
comp M⊢ {A} {B} {f} {a} vf va tf ta r v
    with observe≺ (Answers A f a)
           (Compᴾ.c𝒪 {B = B} vf va tf ta (⊢ƛ (⊢$ (κℕ 0))) (⊢$ (κℕ 0))
             (reflℰ M⊢ ≺)) r v 0
comp M⊢ vf va tf ta r v | n , χs′ , W′ , r′ , v′ , i , i′ = i
