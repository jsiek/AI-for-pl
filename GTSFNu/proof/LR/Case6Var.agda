module proof.LR.Case6Var where

-- File Charter:
--   * The cast lemma at the variables under case 6's bodies
--     (notes/step2-design.md, F2; `Case6`): the left binder X is paired
--     with the right's new name α″ in the source (`pair Φs`), and
--     left-only against the right's `inst` variable in the target
--     (`gonly Φt`).  `VarI-ext6` is VarI under these binders from VarI
--     before them; `VarI-ext6F` is its flip (a function's domain).  The
--     old variables move along the weakenings as in `VarI-extP`.
--   * The new variable's one case that is not absurd, `genTo`
--     (`unsealRel`): the left cast `id α` takes `β-id`; the right value,
--     sealed by α″ in the source's pair entry, is unsealed by the right
--     cast `α″ ♭ ★` (`seal-unseal`), and its contents are related at the
--     target's left-only entry, the same entry without that seal.
--     Example: source entry `seals α [] (rseal α″ ∷ []) c`, values
--     `V ⟨ α ♯ R ⟩` against `W ⟨ α″ ♯ ★ ⟩`; after the steps, `V ⟨ α ♯ R ⟩`
--     against `W` at `seals α [] [] c`.
--   * Its flip, `genFrom` (`sealRel`): the right cast is the seal
--     `α″ ♯ ★`, so `W ⟨ α″ ♯ ★ ⟩` is a value; the target's pair entry is
--     the source's left-only entry with that seal.
--   * In `≻`, an entry with no right wrapper reads its contents by `G` at
--     the same stage, one with a wrapper one stage down (`modeOf`): the
--     right's unseal step pays for the difference (`𝒱≻★-G`).
--   * Preimages of the bodies' right types (`PreB-σ`, `PreB-⇑`), and an
--     environment's `inst` extension agrees with it (`agree-inst`,
--     `instAgree`).

open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Vec using (Vec) renaming (_∷_ to _∷ᵛ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Types
open import Consistency
import Coercion as C
open import Coercion using (⌈_⌉ˢ; SealEnv; Sealed; kept; sealed⁺; sealed⁻;
  tagVar; projVar)
open import CastTerms using (Term; Value; _⟨_⟩; _《_》; ƛ_; Λ_; $; `_; _·_;
  ν:=_∙_⟨_⟩; _•; _⊕[_]_; blame; seal; inj; fun; all; νᵥ)
open import Reduction using (_—→_; β-id; seal-unseal)
open import proof.ImprecisionConsistency using (toRenameᵗ-injective)
open import proof.TypeInTermSubst using (toRename-wk-eq)
open import proof.LR.Precision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.WorldProps using (pairW⊒)
open import proof.LR.InterpProps using (entry-≡)
open import proof.LR.Monotone using (𝒱-down)
open import proof.LR.Expression using (ℰ-stepL; ℰ-stepR; ℰ-value)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-steps?; step; stay)
open import proof.LR.SubstLemma using (to; from; 𝒱-XY; 𝒱-X★; 𝒱≻★-G)
open import proof.LR.ConvLemma using (PreB; preB; pre≡)
open import proof.LR.CastSubst using (renAfter; Agree; aself; ato; afrom;
  acto; acfrom; agree-ren; ren-≅; irr; hrefl; ≅-sym)
open import proof.LR.CastLemma using (castˢ; EnvAt; envAt; evE; evC;
  keepE; keepC; sealE; atE; VarI; CastRel; CastRel-map; ★⊑★-at; toW;
  fromW; toW-≅; fromW-≅; ≅ᶜ-⟨⟩ˢ; ren≡★)
open import proof.LR.Case6 using (rightStar; pairEntryOf)

------------------------------------------------------------------------
-- Entries: the left seals peeled, and the way back
------------------------------------------------------------------------

-- the left value inside an entry's left seals, its right part, and the
-- way back at any stage, mode and right wrappers
peelL-out : ∀ d n w m Xs Ys (c : Desc (ΔL w) (ΔR w)) {V Vr}
  → peelL d n w m Xs Ys c V Vr
  → Σ[ U ∈ Term (ΔL w) ] (peelR d n w m Ys c U Vr
      × (∀ {n′ m′ Ys′ Vr′} → peelR d n′ w m′ Ys′ c U Vr′
           → peelL d n′ w m′ Xs Ys′ c V Vr′))
peelL-out d n w m [] Ys c {V} r = V , r , (λ q → q)
peelL-out d n w m (X ∷ Xs) Ys c {V ⟨ s ⟩} (is , r) =
  proj₁ o , proj₁ (proj₂ o) , (λ q → is , proj₂ (proj₂ o) q)
  where
  o = peelL-out d n w m Xs Ys c r
peelL-out d n w m (X ∷ Xs) Ys c {` x₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {ƛ M₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {L₀ · M₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {Λ M₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {ν:= T₀ ∙ L₀ ⟨ c₀ ⟩} ()
peelL-out d n w m (X ∷ Xs) Ys c {V₀ •} ()
peelL-out d n w m (X ∷ Xs) Ys c {$ κ₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {L₀ ⊕[ op₀ ] M₀} ()
peelL-out d n w m (X ∷ Xs) Ys c {blame} ()

entry-out : ∀ d n w {X Xs Ys} (c : Desc (ΔL w) (ΔR w)) {Vl Vr}
  → Value Vl → entry d n w (seals X Xs Ys c) Vl Vr
  → Σ[ U ∈ Term (ΔL w) ] (peelR d n w (modeOf d Ys) Ys c U Vr
      × (∀ {n′ Ys′ Vr′} → peelR d n′ w (modeOf d Ys′) Ys′ c U Vr′
           → entry d n′ w (seals X Xs Ys′ c) Vl Vr′))
entry-out d n w {Xs = Xs} {Ys} c (v 《 i 》) (is , r) =
  proj₁ o , proj₁ (proj₂ o) , (λ q → is , proj₂ (proj₂ o) q)
  where
  o = peelL-out d n w (modeOf d Ys) Xs Ys c r
entry-out d n w c (ƛ N) ()
entry-out d n w c (Λ v) ()
entry-out d n w c ($ κ) ()

-- a left-only entry's right values have type `★`, renamed
RightStar-ren : ∀ {ΘL ΘR ΘL′ ΘR′} (σL : ΘL ↪ᵗ ΘL′) (σR : ΘR ↪ᵗ ΘR′) Ys
    (c : Desc ΘL ΘR)
  → RightStar Ys c → RightStar (map (renameWrap σR) Ys) (renameDesc σL σR c)
RightStar-ren σL σR [] (desc p env envR) r = r
RightStar-ren σL σR (rseal Y ∷ Ys) c ()
RightStar-ren σL σR (rtag Y ∷ Ys) c r = r

-- in `≻`, `G` at a positive stage below a right type `★` is `𝒱` one
-- stage down, and conversely
G→𝒱 : ∀ {Δ Δ′} {Ψ : Corr Δ Δ′} {A} (q : Ψ ⊢ A ⊑ ★) j w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → G (suc j) q w δ V V′ → 𝒱 ≻ j q w δ V V′
G→𝒱 q j w r = 𝒱-down ≻ (n≤1+n j) q w (from (𝒱≻★-G j q w) r)

𝒱→G : ∀ {Δ Δ′} {Ψ : Corr Δ Δ′} {A} (q : Ψ ⊢ A ⊑ ★) j w
    {env : Vec (Entry (ΔL w) (ΔR w)) Δ} {envR : Vec (Ty (ΔR w)) Δ′}
    {V V′}
  → 𝒱 ≻ j q w (envI env envR) V V′
  → contents ≻ j w guarded (desc q env envR) V V′
𝒱→G q zero w r = tt
𝒱→G q (suc j) w r = to (𝒱≻★-G j q w) r

------------------------------------------------------------------------
-- The new variable: unsealing and sealing at α″
------------------------------------------------------------------------

-- the right cast `α″ ♭ ★` unseals a value sealed by α″ at `★`
unsealStep : ∀ {Θ} {μ ν μ₀ : Env∼ Θ} (s : SealEnv μ ν) {Y : TyVar Θ} {u v}
    (x : Sealed u v) (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} ⦃ m : μ₀ ‼ Y ≡ X♯ ⦄ {W : Term Θ} → Value W
  → (W ⟨ C._♯_ {μ = μ₀} Y ★ ⦃ m ⦄ ⟩) ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩
    —→ W
unsealStep s kept refl νY () vW
unsealStep s sealed⁺ refl νY vX vW = seal-unseal ⦃ m′ = νY ⦄ vW
unsealStep s sealed⁻ () νY vX vW

-- the pair entry's right seal removed, after the right's unseal step
unsealFin : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z} (o : Ψ ∋ Z only)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Xs α} Ys (c : Desc (ΔL w) (ΔR w))
  → RightStar Ys c → leaf δ Z ≡ seals X Xs Ys c
  → ∀ {Y Y′ R′} → Y′ ≡ Y → R′ ≡ ★
  → ∀ {μ ν μ₀ : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′} {Vl U W} ⦃ m : μ₀ ‼ Y′ ≡ X♯ ⦄
  → Value Vl → Value W
  → peelR d k w (modeOf d (rseal α ∷ Ys)) Ys c U W
  → (∀ {n′ Ys′ Vr′} → peelR d n′ w (modeOf d Ys′) Ys′ c U Vr′
       → entry d n′ w (seals X Xs Ys′ c) Vl Vr′)
  → ℰ d k (X⊑★ o) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      ((W ⟨ C._♯_ {μ = μ₀} Y′ R′ ⦃ m ⦄ ⟩)
        ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
unsealFin ≺ k w o {δ = δ} Ys c rs lt refl refl s x eq νY vX vl vW pr back =
  ℰ-steps? ≺ k (X⊑★ o) w (step (β-id vl))
    (step (unsealStep s x eq νY vX vW)) vl vW
    (to (𝒱-X★ ≺ k o w {δ = δ}) (entry-≡ ≺ k w (sym lt) (back pr)))
unsealFin ≻ k w o {δ = δ} (W₀ ∷ Ys) c rs lt refl refl s x eq νY vX vl vW pr
    back =
  ℰ-steps? ≻ k (X⊑★ o) w (step (β-id vl))
    (step (unsealStep s x eq νY vX vW)) vl vW
    (to (𝒱-X★ ≻ k o w {δ = δ}) (entry-≡ ≻ k w (sym lt) (back pr)))
unsealFin ≻ zero w o {δ = δ} [] (desc q env envR) refl lt refl refl s x
    eq νY vX vl vW pr back =
  ℰ-zero ≻ (X⊑★ o) w
unsealFin ≻ (suc j) w o {δ = δ} [] (desc q env envR) refl lt refl refl s
    x eq νY vX vl vW pr back =
  ℰ-stepL ≻ (suc j) (X⊑★ o) w (β-id vl)
    (ℰ-stepR ≻ j (X⊑★ o) w (unsealStep s x eq νY vX vW)
      (ℰ-value ≻ j (X⊑★ o) w vl vW
        (to (𝒱-X★ ≻ j o w {δ = δ})
          (entry-≡ ≻ j w (sym lt) (back (𝒱→G q j w pr))))))

-- `genTo` at the new variable, at entries in the descriptor's form
unsealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z} (o : Ψ ∋ Z only)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Xs α} Ys (c : Desc (ΔL w) (ΔR w))
  → RightStar Ys c → leaf δ Z ≡ seals X Xs Ys c
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ α
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → entry d k w (seals X Xs (rseal α ∷ Ys) c) Vl Vr
  → ℰ d k (X⊑★ o) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 seal 》) a =
  unsealFin d k w o Ys c rs lt
    (toRenameᵗ-injective (ιʷ w) (trans (proj₁ (proj₁ (proj₁ (proj₂ o′))))
      (sym αeq)))
    (ren≡★ (toRenameᵗ (ιʷ w))
      (trans (proj₂ (proj₁ (proj₁ (proj₂ o′)))) (rightStar Ys c rs)))
    s x eq νY vX vl vW (proj₂ (proj₁ (proj₂ o′))) (proj₂ (proj₂ o′))
  where
  o′ = entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (ƛ N) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (ƛ N) a | U , () , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (Λ v) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (Λ v) a | U , () , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl ($ κ) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl ($ κ) a | U , () , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 inj 》) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 inj 》) a
    | U , (() , pr) , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 fun 》) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 fun 》) a
    | U , (() , pr) , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 all 》) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 all 》) a
    | U , (() , pr) , back
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 νᵥ ne gs 》) a
    with entry-out d k w c vl a
unsealRel d k w o Ys c rs lt αeq s x eq νY vX vl (vW 《 νᵥ ne gs 》) a
    | U , (() , pr) , back

-- the source's contents read behind one more right wrapper
toLater : ∀ d k w {W₀} Ys (c : Desc (ΔL w) (ΔR w)) → RightStar Ys c
  → ∀ {U V} → peelR d k w (modeOf d Ys) Ys c U V
  → peelR d k w (modeOf d (W₀ ∷ Ys)) Ys c U V
toLater ≺ k w Ys c rs r = r
toLater ≻ zero w [] (desc q env envR) refl r = tt
toLater ≻ (suc j) w [] (desc q env envR) refl r = G→𝒱 q j w r
toLater ≻ k w (W₁ ∷ Ys) c rs r = r

-- `genFrom` at the new variable, at entries in the descriptor's form
sealRel : ∀ d k w {Δ Δ′} {Ψ : Corr Δ Δ′} {Z Y₀} (x₀ : Ψ ∋ Z ↔ Y₀)
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {X Xs α} Ys (c : Desc (ΔL w) (ΔR w))
  → RightStar Ys c → leaf δ Z ≡ seals X Xs (rseal α ∷ Ys) c
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ α
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Bns} {μL : Env∼ (ΔL w)} {Z′} {Vl Vr} → Value Vl → Value Vr
  → entry d k w (seals X Xs Ys c) Vl Vr
  → ℰ d k (X⊑Y x₀) w δ (Vl ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (Vr ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
sealRel d k w x₀ Ys c rs lt αeq s kept refl νY () vl vr a
sealRel d k w x₀ Ys c rs lt αeq s sealed⁺ () νY vX vl vr a
sealRel d k w x₀ Ys c rs lt αeq s sealed⁻ refl νY vX vl vr a =
  ℰ-steps? d k (X⊑Y x₀) w (step (β-id vl)) stay vl (vr 《 seal ⦃ νY ⦄ 》)
    (to (𝒱-XY d k x₀ w) (entry-≡ d k w (sym lt)
      (proj₂ (proj₂ o′)
        ((αeq , sym (rightStar Ys c rs)) ,
         toLater d k w Ys c rs (proj₁ (proj₂ o′))))))
  where
  o′ = entry-out d k w c vl a

-- the two cases at a new left-only entry and its pair entry sealed by β
genToNew : ∀ d k w {Δ Δ′} {Ψs Ψt : Corr Δ Δ′} {Z Y₀} (x₀ : Ψs ∋ Z ↔ Y₀)
    (o : Ψt ∋ Z only) {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘL ΘR}
    (σL : suc ΘL ↪ᵗ ΔL w) (σR : ΘR ↪ᵗ ΔR w) (β : TyVar ΘR)
    {E : Entry (suc ΘL) ΘR} (oe : OnlyEntry E)
  → leaf δs Z ≡ renameEntry σL σR (pairEntryOf β oe)
  → leaf δt Z ≡ renameEntry σL σR E
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ toRenameᵗ σR β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ X∼★) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Ans} {μL : Env∼ (ΔL w)} {Z′}
  → CastRel d k (X⊑Y x₀) (X⊑★ o) w δs δt
      (λ V → V ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (λ V → V ⟨ tagVar s x eq νY (id (＇ Y)) Ans ⟩)
genToNew d k w x₀ o σL σR β (only-entry {Ys = Ys} {c} wf rs) ls lt αeq s x
    eq νY vX vl vr a =
  unsealRel d k w o (map (renameWrap σR) Ys) (renameDesc σL σR c)
    (RightStar-ren σL σR Ys c rs) lt αeq s x eq νY vX vl vr
    (entry-≡ d k w ls (from (𝒱-XY d k x₀ w) a))

genFromNew : ∀ d k w {Δ Δ′} {Ψs Ψt : Corr Δ Δ′} {Z Y₀} (o : Ψs ∋ Z only)
    (x₀ : Ψt ∋ Z ↔ Y₀) {δs δt : Interp Δ Δ′ (ΔL w) (ΔR w)} {ΘL ΘR}
    (σL : suc ΘL ↪ᵗ ΔL w) (σR : ΘR ↪ᵗ ΔR w) (β : TyVar ΘR)
    {E : Entry (suc ΘL) ΘR} (oe : OnlyEntry E)
  → leaf δs Z ≡ renameEntry σL σR E
  → leaf δt Z ≡ renameEntry σL σR (pairEntryOf β oe)
  → ∀ {Y} → toRenameᵗ (ιʷ w) Y ≡ toRenameᵗ σR β
  → ∀ {μ ν : Env∼ (storeR w)} (s : SealEnv μ ν) {u v} (x : Sealed u v)
    (eq : u ≡ ★∼X) (νY : ν ‼ Y ≡ v) → v ≡ X♯
  → ∀ {Bns} {μL : Env∼ (ΔL w)} {Z′}
  → CastRel d k (X⊑★ o) (X⊑Y x₀) w δs δt
      (λ V → V ⟨ C.id {μ = μL} (＇ Z′) ⟩)
      (λ V → V ⟨ projVar s x eq νY (id (＇ Y)) Bns ⟩)
genFromNew d k w o x₀ σL σR β (only-entry {Ys = Ys} {c} wf rs) ls lt αeq s x
    eq νY vX vl vr a =
  sealRel d k w x₀ (map (renameWrap σR) Ys) (renameDesc σL σR c)
    (RightStar-ren σL σR Ys c rs) lt αeq s x eq νY vX vl vr
    (entry-≡ d k w ls (from (𝒱-X★ d k o w) a))

------------------------------------------------------------------------
-- VarI under the bodies' binders
------------------------------------------------------------------------

private
  mvXY : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Y₁ Z₂ Y₂} (x₁ : Ψ₁ ∋ Z₁ ↔ Y₁) (x₂ : Ψ₂ ∋ Z₂ ↔ Y₂)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑Y x₁) w δ₁ V V′ → 𝒱 d m (X⊑Y x₂) w δ₂ V V′
  mvXY d m w x₁ x₂ eq a =
    to (𝒱-XY d m x₂ w) (entry-≡ d m w eq (from (𝒱-XY d m x₁ w) a))

  mvX★ : ∀ d m {Δ₁ Δ₁′ Δ₂ Δ₂′} {Ψ₁ : Corr Δ₁ Δ₁′} {Ψ₂ : Corr Δ₂ Δ₂′} w
      {Z₁ Z₂} (o₁ : Ψ₁ ∋ Z₁ only) (o₂ : Ψ₂ ∋ Z₂ only)
      {δ₁ : Interp Δ₁ Δ₁′ (ΔL w) (ΔR w)} {δ₂ : Interp Δ₂ Δ₂′ (ΔL w) (ΔR w)}
      {V V′}
    → leaf δ₁ Z₁ ≡ leaf δ₂ Z₂
    → 𝒱 d m (X⊑★ o₁) w δ₁ V V′ → 𝒱 d m (X⊑★ o₂) w δ₂ V V′
  mvX★ d m w o₁ o₂ eq a =
    to (𝒱-X★ d m o₂ w) (entry-≡ d m w eq (from (𝒱-X★ d m o₁ w) a))

-- one more variable on both sides: X∼X on the left, any mode vR on the
-- right; the old variables are VarI before them, through agreeing
-- environments and equal entries
module _ {Δ Δ′} {Φs Φt : Corr Δ Δ′} (d : Dir) (w : World)
    {δ₁s δ₁t : Interp Δ Δ′ (ΔL w) (ΔR w)}
    {δ₂s δ₂t : Interp (suc Δ) (suc Δ′) (ΔL w) (ΔR w)} {ν : Env∼ Δ}
    {ν′ : Env∼ Δ′} {vR : Var∼} {νL₁ νL₂ νCL : Env∼ (ΔL w)}
    {νR₁ νR₂ νCR : Env∼ (storeR w)}
    {σL₁ : Δ ⇒ˢ ΔL w} {σL₂ : suc Δ ⇒ˢ ΔL w} {σR₁ : Δ′ ⇒ˢ storeR w}
    {σR₂ : suc Δ′ ⇒ˢ storeR w}
    {sL₁ : SubstEnv∼ ν νL₁ σL₁} {sR₁ : SubstEnv∼ ν′ νR₁ σR₁}
    {sL₂ : SubstEnv∼ (extᵐ ν) νL₂ σL₂}
    {sR₂ : SubstEnv∼ (vR ∷ᵛ ν′) νR₂ σR₂}
    {eL₁ : SealEnv νL₁ νCL} {eL₂ : SealEnv νL₂ νCL}
    {eR₁ : SealEnv νR₁ νCR} {eR₂ : SealEnv νR₂ νCR}
    (lvs : ∀ Z → leaf δ₁s Z ≡ leaf δ₂s (suc Z))
    (lvt : ∀ Z → leaf δ₁t Z ≡ leaf δ₂t (suc Z))
    (aL : Agree suc sL₁ sL₂) (aR : Agree suc sR₁ sR₂)
  where

  private
    vP : ∀ {Ψ : Corr (suc Δ) (suc Δ′)} {Z Y′} (x′ : Ψ ∋ suc Z ↔ suc Y′)
        (x : Φs ∋ Z ↔ Y′) {m V V′}
      → 𝒱 d m (X⊑Y x′) w δ₂s V V′ → 𝒱 d m (X⊑Y x) w δ₁s V V′
    vP x′ x = mvXY d _ w x′ x (sym (lvs _))

    uP : ∀ {Ψ : Corr (suc Δ) (suc Δ′)} {Z Y′} (x : Φt ∋ Z ↔ Y′)
        (x′ : Ψ ∋ suc Z ↔ suc Y′) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑Y x) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑Y x′) w′ (δ₂t ↑ᴵ e) V V′
    uP x x′ w′ e =
      mvXY d _ w′ x x′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    vO : ∀ {Ψ : Corr (suc Δ) (suc Δ′)} {Z} (o′ : Ψ ∋ suc Z only)
        (o : Φs ∋ Z only) {m V V′}
      → 𝒱 d m (X⊑★ o′) w δ₂s V V′ → 𝒱 d m (X⊑★ o) w δ₁s V V′
    vO o′ o = mvX★ d _ w o′ o (sym (lvs _))

    uO : ∀ {Ψ : Corr (suc Δ) (suc Δ′)} {Z} (o : Φt ∋ Z only)
        (o′ : Ψ ∋ suc Z only) {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (X⊑★ o) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (X⊑★ o′) w′ (δ₂t ↑ᴵ e) V V′
    uO o o′ w′ e =
      mvX★ d _ w′ o o′ (cong (renameEntry (ρL e) (ρR e)) (lvt _))

    starP : ∀ {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (★⊑★ {Φ = Φt}) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (★⊑★ {Φ = pair Φt}) w′ (δ₂t ↑ᴵ e) V V′
    starP w′ e a = ★⊑★-at d _ w′ a

    starG : ∀ {m} w′ (e : w′ ⊒ w) {V V′}
      → 𝒱 d m (★⊑★ {Φ = Φt}) w′ (δ₁t ↑ᴵ e) V V′
      → 𝒱 d m (★⊑★ {Φ = gonly Φt}) w′ (δ₂t ↑ᴵ e) V V′
    starG w′ e a = ★⊑★-at d _ w′ a

    selfL : ∀ Z V → castˢ eL₁ (SubstEnv∼.self sL₁ Z) V
      ≡ castˢ eL₂ (SubstEnv∼.self sL₂ (suc Z)) V
    selfL Z V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (aself aL Z))

    selfR : ∀ Y V → castˢ eR₁ (SubstEnv∼.self sR₁ Y) V
      ≡ castˢ eR₂ (SubstEnv∼.self sR₂ (suc Y)) V
    selfR Y V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (aself aR Y))

    toL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : VarTo★ u) V
      → castˢ eL₁ (toW sL₁ Z eq t) V ≡ castˢ eL₂ (toW sL₂ (suc Z) eq t) V
    toL Z eq t V = ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (toW-≅ aL Z eq eq t))

    toR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : VarTo★ u) V
      → castˢ eR₁ (toW sR₁ Y eq t) V ≡ castˢ eR₂ (toW sR₂ (suc Y) eq t) V
    toR Y eq t V = ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (toW-≅ aR Y eq eq t))

    fromL : ∀ Z {u} (eq : ν ‼ Z ≡ u) (t : ★ToVar u) V
      → castˢ eL₁ (fromW sL₁ Z eq t) V
        ≡ castˢ eL₂ (fromW sL₂ (suc Z) eq t) V
    fromL Z eq t V =
      ≅ᶜ-⟨⟩ˢ V eL₁ eL₂ refl (≅-sym (fromW-≅ aL Z eq eq t))

    fromR : ∀ Y {u} (eq : ν′ ‼ Y ≡ u) (t : ★ToVar u) V
      → castˢ eR₁ (fromW sR₁ Y eq t) V
        ≡ castˢ eR₂ (fromW sR₂ (suc Y) eq t) V
    fromR Y eq t V =
      ≅ᶜ-⟨⟩ˢ V eR₁ eR₂ refl (≅-sym (fromW-≅ aR Y eq eq t))

  -- the source pairs X with the right's variable, the target has X
  -- left-only against it (case 6's bodies)
  VarI-ext6 : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : vR ≡ v′) (t′ : VarTo★ v′)
         → CastRel d k (X⊑Y (↔-here {Φ = Φs}))
             (X⊑★ (only-gonly-here {Φ = Φt})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (toW sR₂ zero eq′ t′)))
    → VarI (pair Φs) (gonly Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-ext6 v nT) ↔-here () k
  VarI.selfP (VarI-ext6 v nT) (↔-pair {X = Z} {Y = Y′} x) (↔-gonly x′) k =
    CastRel-map d k w (vP (↔-pair x) x) (uP x′ (↔-gonly x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-ext6 v nT) ↔-here () k
  VarI.selfPL (VarI-ext6 v nT) (↔-pair {X = Z} x) (↔-gonly x′) k =
    CastRel-map d k w (vP (↔-pair x) x) (uP x′ (↔-gonly x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-ext6 v nT) (only-pair {X = Z} o) (only-gonly o′) k =
    CastRel-map d k w (vO (only-pair o) o) (uO o′ (only-gonly o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-ext6 v nT) ↔-here refl () eq′ t′ k
  VarI.toP (VarI-ext6 v nT) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (vP (↔-pair x) x) starG (toL Z eq t)
      (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-ext6 v nT) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-pair o) o) starG (toL Z eq t)
      (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-ext6 v nT) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-gonly x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-ext6 v nT) only-gonly-here refl () k
  VarI.fromO (VarI-ext6 v nT) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-gonly o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-ext6 v nT) ↔-here only-gonly-here eq′ t′ k = nT k eq′ t′
  VarI.genTo (VarI-ext6 v nT) (↔-pair {X = Z} {Y = Y′} x) (only-gonly o)
      eq′ t′ k =
    CastRel-map d k w (vP (↔-pair x) x) (uO o (only-gonly o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-ext6 v nT) (only-pair {X = Z} o)
      (↔-gonly {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-pair o) o) (uP x (↔-gonly x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

  -- the flip: the source has X left-only against the right's variable,
  -- the target pairs them
  VarI-ext6F : VarI Φs Φt d w δ₁s δ₁t sL₁ eL₁ sR₁ eR₁
    → (∀ k {v′} (eq′ : vR ≡ v′) (t′ : ★ToVar v′)
         → CastRel d k (X⊑★ (only-gonly-here {Φ = Φs}))
             (X⊑Y (↔-here {Φ = Φt})) w δ₂s δ₂t
             (castˢ eL₂ (SubstEnv∼.self sL₂ zero))
             (castˢ eR₂ (fromW sR₂ zero eq′ t′)))
    → VarI (gonly Φs) (pair Φt) d w δ₂s δ₂t sL₂ eL₂ sR₂ eR₂
  VarI.selfP (VarI-ext6F v nF) (↔-gonly {X = Z} {Y = Y′} x) (↔-pair x′) k =
    CastRel-map d k w (vP (↔-gonly x) x) (uP x′ (↔-pair x′)) (selfL Z)
      (selfR Y′) (VarI.selfP v x x′ k)
  VarI.selfPL (VarI-ext6F v nF) (↔-gonly {X = Z} x) (↔-pair x′) k =
    CastRel-map d k w (vP (↔-gonly x) x) (uP x′ (↔-pair x′)) (selfL Z)
      (λ V → refl) (VarI.selfPL v x x′ k)
  VarI.selfO (VarI-ext6F v nF) only-gonly-here () k
  VarI.selfO (VarI-ext6F v nF) (only-gonly {X = Z} o) (only-pair o′) k =
    CastRel-map d k w (vO (only-gonly o) o) (uO o′ (only-pair o′))
      (selfL Z) (λ V → refl) (VarI.selfO v o o′ k)
  VarI.toP (VarI-ext6F v nF) (↔-gonly {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (vP (↔-gonly x) x) starP (toL Z eq t)
      (toR Y′ eq′ t′) (VarI.toP v x eq t eq′ t′ k)
  VarI.toO (VarI-ext6F v nF) only-gonly-here refl () k
  VarI.toO (VarI-ext6F v nF) (only-gonly {X = Z} o) eq t k =
    CastRel-map d k w (vO (only-gonly o) o) starP (toL Z eq t)
      (λ V → refl) (VarI.toO v o eq t k)
  VarI.fromP (VarI-ext6F v nF) ↔-here refl () eq′ t′ k
  VarI.fromP (VarI-ext6F v nF) (↔-pair {X = Z} {Y = Y′} x) eq t eq′ t′ k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uP x (↔-pair x))
      (fromL Z eq t) (fromR Y′ eq′ t′) (VarI.fromP v x eq t eq′ t′ k)
  VarI.fromO (VarI-ext6F v nF) (only-pair {X = Z} o) eq t k =
    CastRel-map d k w (λ a → ★⊑★-at d k w a) (uO o (only-pair o))
      (fromL Z eq t) (λ V → refl) (VarI.fromO v o eq t k)
  VarI.genTo (VarI-ext6F v nF) (↔-gonly {X = Z} {Y = Y′} x) (only-pair o)
      eq′ t′ k =
    CastRel-map d k w (vP (↔-gonly x) x) (uO o (only-pair o)) (selfL Z)
      (toR Y′ eq′ t′) (VarI.genTo v x o eq′ t′ k)
  VarI.genFrom (VarI-ext6F v nF) only-gonly-here ↔-here eq′ t′ k =
    nF k eq′ t′
  VarI.genFrom (VarI-ext6F v nF) (only-gonly {X = Z} o)
      (↔-pair {Y = Y′} x) eq′ t′ k =
    CastRel-map d k w (vO (only-gonly o) o) (uP x (↔-pair x)) (selfL Z)
      (fromR Y′ eq′ t′) (VarI.genFrom v o x eq′ t′ k)

------------------------------------------------------------------------
-- Environments under the right's `inst` binder, read in a future
------------------------------------------------------------------------

-- an environment's `inst` extension has the environment's casts, shifted
agree-inst : ∀ {Δ Θ} {μ : Env∼ Δ} {νE : Env∼ Θ} {σ : Δ ⇒ˢ Θ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (renAfter {ν′ = instᵐ νE} suc (λ Y → refl) s)
      (inst-SubstEnv∼ s)
aself (agree-inst s) X = hrefl
ato (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.to-★ s X) e e′)
afrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.from-★ s X) e e′)
acto (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-to-★ s X) e e′)
acfrom (agree-inst s) X e e′ =
  ren-≅ (λ Y → refl) (λ Y → refl) (irr (SubstEnv∼.cross-from-★ s X) e e′)

-- environments that keep the modes under a binder keep them at the old
-- variables, along π
sucEnvAt : ∀ {Θ Θ′} {νE νC : Env∼ Θ} {u u′ : Var∼} {ρ : suc Θ ↪ᵗ Θ′}
    (π : Θ ↪ᵗ Θ′) → (∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
  → EnvAt ρ (u ∷ᵛ νE) (u′ ∷ᵛ νC) → EnvAt π νE νC
sucEnvAt π hπ k = envAt
  (λ X → trans (cong (evE k ‼_) (sym (hπ X))) (keepE k (suc X)))
  (λ X → trans (cong (evC k ‼_) (sym (hπ X))) (keepC k (suc X)))
  (sealE k)

-- there the `inst` extension has the casts of the environment
instAgree : ∀ {Θ Θ′} {νE νC : Env∼ Θ} {u′ : Var∼} {ρ : suc Θ ↪ᵗ Θ′}
    (π : Θ ↪ᵗ Θ′) (hπ : ∀ X → toRenameᵗ ρ (suc X) ≡ toRenameᵗ π X)
    (k : EnvAt ρ (instᵐ νE) (u′ ∷ᵛ νC)) {Δ} {μ : Env∼ Δ} {σ}
    (s : SubstEnv∼ μ νE σ)
  → Agree suc (atE (sucEnvAt π hπ k) s) (atE k (inst-SubstEnv∼ s))
instAgree {ρ = ρ} π hπ k s =
  agree-ren {ν₂ = evE k} {evE k} suc (toRenameᵗ ρ) (toRenameᵗ π)
    (λ Y → refl) (keepE k) (keepE (sucEnvAt π hπ k)) refl hπ
    (agree-inst s)

------------------------------------------------------------------------
-- Preimages of the bodies' right types
------------------------------------------------------------------------

PreB-σ : ∀ {Δ′} {w : World} {ρ : Δ′ ⇒ˢ ΔR w} {σ σ′ : Δ′ ⇒ˢ storeR w} {B}
  → (∀ Y → σ Y ≡ σ′ Y) → PreB w ρ σ B → PreB w ρ σ′ B
pre≡ (PreB-σ {w = w} {B = B} eqs h) =
  trans (pre≡ h) (cong (renameᵗ (toRenameᵗ (ιʷ w))) (substᵗ-cong B eqs))

-- a type that does not mention the new right name
PreB-⇑ : ∀ {w : World} (np : NewPair w) (t : Tag (suc (ΔL w)) (ΔRᴺ np))
    {Δ′} {ρ : Δ′ ⇒ˢ ΔR w} {σ : Δ′ ⇒ˢ storeR w} {B}
  → PreB w ρ σ B
  → PreB (pairW w np t)
      ((＇ βᴺ np) •ˢ (λ Y → renameᵗ (toRenameᵗ (ρᴺ np)) (ρ Y)))
      (extsᵗ σ) (⇑ᵗ B)
pre≡ (PreB-⇑ {w} np t {ρ = ρ} {σ} {B} pb) =
  trans (substᵗ-rename _ suc B)
    (trans (sym (renameᵗ-subst (toRenameᵗ (ρᴺ np)) ρ B))
      (trans (cong (renameᵗ (toRenameᵗ (ρᴺ np))) (pre≡ pb))
        (trans (renameᵗ-comp (toRenameᵗ (ιʷ w)) (toRenameᵗ (ρᴺ np))
                 (substᵗ σ B))
          (trans (renameᵗ-cong (substᵗ σ B) eι)
            (trans (sym (renameᵗ-comp suc ι₀ (substᵗ σ B)))
              (cong (renameᵗ ι₀) (sym (substᵗ-shift σ B))))))))
  where
  ι₀ = toRenameᵗ (ιʷ (pairW w np t))

  eι : ∀ Y → toRenameᵗ (ρᴺ np) (toRenameᵗ (ιʷ w) Y) ≡ ι₀ (suc Y)
  eι Y = trans (coh (pairW⊒ w np t) Y) (cong ι₀ (toRename-wk-eq Y))
