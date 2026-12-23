module proof.LR.Case6Var where

-- File Charter:
--   * Unsealing and sealing a right value at a variable whose source
--     and target entries differ by one right seal (used by
--     `proof.LR.LinkToOnly`).  `unsealRel`: the left cast `id α` takes
--     `β-id`; the right value, sealed by α″ in the source's pair entry,
--     is unsealed by the right
--     cast `α″ ♭ ★` (`seal-unseal`), and its contents are related at the
--     target's left-only entry, the same entry without that seal.
--     Example: source entry `seals α [] (rseal α″ ∷ []) c`, values
--     `V ⟨ α ♯ R ⟩` against `W ⟨ α″ ♯ ★ ⟩`; after the steps, `V ⟨ α ♯ R ⟩`
--     against `W` at `seals α [] [] c`.
--   * Its flip, `sealRel`: the right cast is the seal `α″ ♯ ★`, so
--     `W ⟨ α″ ♯ ★ ⟩` is a value; the target's pair entry is the source's
--     left-only entry with that seal.
--   * In `≻`, an entry with no right wrapper reads its contents by `G` at
--     the same stage, one with a wrapper one stage down (`modeOf`): the
--     right's unseal step pays for the difference (`𝒱≻★-G`).
--   * A preimage of a body's right type (`PreB-⇑`), and an
--     environment's `inst` extension agrees with it (`agree-inst`,
--     `instAgree`).

open import Level using (lift)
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
open import proof.LR.LemmaL using (rightStar; pairEntryOf)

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
RightStar-ren σL σR [] (atom A A′ R ρl ρr) r = r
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

-- the contents of a core into `★`, read by either mode in `≻`
later→guarded : ∀ j w (c : Desc (ΔL w) (ΔR w)) → CoreStar c → ∀ {V V′}
  → contents ≻ (suc j) w later c V V′ → contents ≻ j w guarded c V V′
later→guarded j w (desc q env envR) refl r = 𝒱→G q j w r
later→guarded zero w (atom A A′ R ρl ρr) eq r = tt
later→guarded (suc j) w (atom A A′ R ρl ρr) eq (lift r) =
  lift (atomDown R r)

guarded→later : ∀ j w (c : Desc (ΔL w) (ΔR w)) → CoreStar c → ∀ {V V′}
  → contents ≻ j w guarded c V V′ → contents ≻ j w later c V V′
guarded→later zero w c eq r = tt
guarded→later (suc j) w (desc q env envR) refl r = G→𝒱 q j w r
guarded→later (suc j) w (atom A A′ R ρl ρr) eq r = r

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
unsealFin ≻ zero w o {δ = δ} [] c rs lt refl refl s x
    eq νY vX vl vW pr back =
  ℰ-zero ≻ (X⊑★ o) w
unsealFin ≻ (suc j) w o {δ = δ} [] c rs lt refl refl s
    x eq νY vX vl vW pr back =
  ℰ-stepL ≻ (suc j) (X⊑★ o) w (β-id vl)
    (ℰ-stepR ≻ j (X⊑★ o) w (unsealStep s x eq νY vX vW)
      (ℰ-value ≻ j (X⊑★ o) w vl vW
        (to (𝒱-X★ ≻ j o w {δ = δ})
          (entry-≡ ≻ j w (sym lt) (back (later→guarded j w c rs pr))))))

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
toLater ≻ k w [] c rs r = guarded→later k w c rs r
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
