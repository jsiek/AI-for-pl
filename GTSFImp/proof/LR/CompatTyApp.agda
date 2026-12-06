module proof.LR.CompatTyApp where

-- File Charter:
--   * The compatibility lemmas for the type applications `•⊑•` and
--     `•⊑` of `proof.LR.CastPrecision` (notes/logrel-dgg.md, Section 7,
--     "Compatibility lemmas").
--   * The operators run to values related at `∀⊑∀ p` (a bind); the pair
--     clause is used at the descriptor `desc q env envR` of the rule's
--     premise `q : T ⊑ T′`, read through the interpretation's own
--     entries (`env`, its types `envR`): its types are the programs'
--     type arguments, and it is well formed because the fundamental
--     lemma's entries are right-sealed by their partners (`FundI`).
--   * The substitution lemma's instance `𝒱-tyapp` turns the body at p,
--     with the bound variable's leaf the descriptor's, into r.  It holds
--     at positive stages below the clause's; both sides' type
--     applications take a counted step before a value is reached, so the
--     values are read below the clause's stage (`ℰᵍ-map<`).
--   * `•⊑`: the left-only clause at the same descriptor (`Inst`), and
--     `𝒱-tyappO`.  In `≺` the left steps first (`ℰᵍ-mapL<`); in `≻`
--     the right takes no step, so a value is read at the clause's own
--     stage, which `𝒱-tyappO` covers (its bound is one above).  Into
--     `★` in `≻` the clause is the guarded one (`allOnlyG`), its leaf
--     one stage down; its body `Gᵇ` reads one stage down too, so the
--     substitution lemma `Gᵇ-subst` applies at the clause's stage.

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _≤_; _<_; s≤s; z≤n; _≤′_; ≤′-refl; _+_)
  renaming (zero to zeroℕ; suc to sucℕ)
open import Data.Nat.Properties using (≤′⇒≤; ≤⇒≤′; m≤n+m; +-identityʳ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Vec using (Vec; lookup; tabulate)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Types
open import Consistency using (_↪ᵗ_; toRenameᵗ; keep; id↪ᵗ)
open import CastTerms using (Term; Value; _⦂∀_[_]; renameᵗᵐ; ⊢•)
open import proof.DGG.CenterRename using (_∘↪_; toRenameᵗ-∘)
open import proof.TermRename using (renameᵗᵐ-id)
open import proof.TypeInTermSubst using (toRename-id-eq)
open import proof.LR.Precision hiding (back)
open import proof.LR.CastPrecision
open import proof.LR.Desc
open import proof.LR.World
open import proof.LR.Relation
open import proof.LR.Steps using (_—→^_[_]_; none; more)
open import proof.LR.Frame using (tyApp)
open import proof.LR.Semantic
open import proof.LR.WorldProps using (⊒-refl; renameTy-∘)
open import proof.LR.CastSubst using (subst-varᵗ)
open import proof.LR.InterpProps using (_≈ᴵ_; δl≡; δr≡; leaf≈; _≈ˡ_;
  syn≈; ↑ᴵ-resp; ↑ᴵ-refl; ≈ᴵ-sym; 𝒱-resp; ℰᵍ-≡)
open import proof.LR.Monotone using (𝒱≤-cast; Gᵇ≤→Gᵇ)
open import proof.LR.Expression using (ℰ-bind₂)
open import proof.LR.SubstLemma using (to; 𝒱-tyapp; 𝒱-tyappO; ℰᵍ-map⁺;
  Gᵇ-subst; SubI-↑; SubI-singleO)
open import proof.LR.PrecisionSubst using (singleOˢ; substᵖ)
open import proof.LR.PrecisionUnique using (⊑-unique)
open import proof.LR.ConvBase using (ℰ-zero; ℰ-≡)
open import proof.LR.CompatBase

private
  variable
    Δ Δ′ : TyCtx

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

lookup-tab : ∀ {A : Set} {k} (f : TyVar k → A) (i : TyVar k)
  → lookup (tabulate f) i ≡ f i
lookup-tab f zero = refl
lookup-tab f (suc i) = lookup-tab (λ j → f (suc j)) i

𝒱∀ : ∀ d n {Φ : Corr Δ Δ′} {A B} (p : pair Φ ⊢ A ⊑ B) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → 𝒱 d n (∀⊑∀ p) w δ V V′ → allPair d n p w δ V V′
𝒱∀ ≺ n p w r = r
𝒱∀ ≻ n p w r = r

-- a type read at store variables is the renamed type
var-ty : ∀ {Θ Θ′} (η : Θ ↪ᵗ Θ′) {σ : Θ ⇒ˢ Θ′}
  → (∀ X → σ X ≡ ＇ toRenameᵗ η X) → (A : Ty Θ)
  → substᵗ σ A ≡ renameᵗ (toRenameᵗ η) A
var-ty η h A = trans (substᵗ-cong A h) (subst-varᵗ (toRenameᵗ η) A)

-- and under a binder
var-ty∀ : ∀ {Θ Θ′} (η : Θ ↪ᵗ Θ′) {σ : Θ ⇒ˢ Θ′}
  → (∀ X → σ X ≡ ＇ toRenameᵗ η X) → (A : Ty (sucℕ Θ))
  → substᵗ (extsᵗ σ) A ≡ renameᵗ (toRenameᵗ (keep η)) A
var-ty∀ η {σ} h A = var-ty (keep η) h′ A
  where
  h′ : ∀ X → extsᵗ σ X ≡ ＇ toRenameᵗ (keep η) X
  h′ zero = refl
  h′ (suc X) = cong (renameᵗ suc) (h X)

-- the identity embedding after η
id∘ : ∀ {Θ Θ′} (η : Θ ↪ᵗ Θ′) X → toRenameᵗ (id↪ᵗ ∘↪ η) X ≡ toRenameᵗ η X
id∘ η X = trans (toRenameᵗ-∘ id↪ᵗ η X) (toRename-id-eq _)

-- the expression relation, its values read at positive stages strictly
-- below n: both sides are type applications, so each takes a step
-- before reaching a value
ℰᵍ-map< : ∀ d n w {VR VR′ : VRel n w} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {Bl : Ty (sucℕ (ΔL w))} {Tl : Ty (ΔL w)}
    {Br : Ty (sucℕ (storeR w))} {Tr : Ty (storeR w)}
  → (∀ {n′} (le : n′ ≤′ n) → zeroℕ < n′ → n′ < n → ∀ w′ (e : w′ ⊒ w) V V′
       → VR le w′ e V V′ → VR′ le w′ e V V′)
  → ℰᵍ d n w VR (Ml ⦂∀ Bl [ Tl ]) (Mr ⦂∀ Br [ Tr ])
  → ℰᵍ d n w VR′ (Ml ⦂∀ Bl [ Tl ]) (Mr ⦂∀ Br [ Tr ])
ℰᵍ-map< ≺ n w f (inj₁ r) = inj₁ r
ℰᵍ-map< ≺ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map< ≺ n w f (inj₂ (inj₂ (zeroℕ , n′ , le , ΔL′ , χsL , Vl , ΔR′ ,
    χsR , Vr , eq , none , sr , () , vr , a)))
ℰᵍ-map< ≺ n w f (inj₂ (inj₂ (sucℕ k , zeroℕ , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , eq , sl , sr , vl , vr , a))) =
  inj₁ (ΔL′ , χsL , Vl ,
    subst (λ j → _ —→^ j [ χsL ] Vl) (trans (sym (+-identityʳ _)) eq) sl)
ℰᵍ-map< ≺ n w f (inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags ,
    ok , v))) =
  inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le (s≤s z≤n) (s≤s (m≤n+m (sucℕ m) k)) _ _ _ _ v))
ℰᵍ-map< ≻ n w f (inj₁ r) = inj₁ r
ℰᵍ-map< ≻ n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-map< ≻ n w f (inj₂ (inj₂ (zeroℕ , n′ , le , ΔL′ , χsL , Vl , ΔR′ ,
    χsR , Vr , eq , sl , none , vl , () , a)))
ℰᵍ-map< ≻ n w f (inj₂ (inj₂ (sucℕ k , zeroℕ , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , eq , sl , sr , vl , vr , a))) =
  inj₁ (ΔR′ , χsR , Vr ,
    subst (λ j → _ —→^ j [ χsR ] Vr) (trans (sym (+-identityʳ _)) eq) sr)
ℰᵍ-map< ≻ n w f (inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags ,
    ok , v))) =
  inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le (s≤s z≤n) (s≤s (m≤n+m (sucℕ m) k)) _ _ _ _ v))

tyapp-≡ : ∀ {Θ} {M M′ : Term Θ} {B B′ : Ty (sucℕ Θ)} {T T′ : Ty Θ}
  → M ≡ M′ → B ≡ B′ → T ≡ T′ → M ⦂∀ B [ T ] ≡ M′ ⦂∀ B′ [ T′ ]
tyapp-≡ refl refl refl = refl

-- the descriptor of the premise q, over the interpretation's own entries,
-- at the reflexive extension
module Inst {Φ : Corr Δ Δ′} {T T′} (q : Φ ⊢ T ⊑ T′) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  e₀ = ⊒-refl w
  δ′ = δ ↑ᴵ e₀
  f′ = FundI-↑ f e₀
  ι = ιʷ w
  env = tabulate (ent f′)
  envR = tabulate (δr δ′)
  cd = desc q env envR

  entL′ : ∀ X → entryTy (lookup env X) ≡ ＇ toRenameᵗ ηL X
  entL′ X = trans (cong entryTy (lookup-tab (ent f′) X))
    (trans (entL f′ X) (cong ＇_ (id∘ ηL X)))

  hδ : δ′ ≈ᴵ envI env envR
  δl≡ hδ X = trans (δl≡ f′ X)
    (trans (cong ＇_ (id∘ ηL X)) (sym (entL′ X)))
  δr≡ hδ Y = sym (lookup-tab (δr δ′) Y)
  leaf≈ hδ X =
    subst (_≈ˡ syn (lookup env X)) (sym (leaf≡ f′ X))
      (syn≈ (sym (lookup-tab (ent f′) X)))

  wf : WFDesc cd
  wf = (λ {Z} {Y′} x →
         subst₂ RSealed (sym (lookup-tab (ent f′) Z))
           (trans (sym (δr≡ f′ Y′)) (sym (lookup-tab (δr δ′) Y′)))
           (rsealP f′ x)) ,
       (λ o → ⊥-elim (noOrphan f′ o))

  δr-var : ∀ Y → δr δ′ Y ≡ ＇ toRenameᵗ (ι ∘↪ ηR) Y
  δr-var Y = trans (δr≡ f′ Y)
    (cong ＇_ (trans (cong (toRenameᵗ ι) (id∘ ηR Y))
      (sym (toRenameᵗ-∘ ι ηR Y))))

  -- the left type application of the clause is the program's
  eqLeft : ∀ (A : Ty (sucℕ Δ)) Vl
    → renameᵗᵐ (ρL e₀) Vl ⦂∀ substᵗ (extsᵗ (δl δ′)) A [ leftTyS (plain cd) ]
      ≡ Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A [ renameᵗ (toRenameᵗ ηL) T ]
  eqLeft A Vl =
    tyapp-≡ (renameᵗᵐ-id Vl)
      (var-ty∀ ηL (λ X → trans (δl≡ f′ X) (cong ＇_ (id∘ ηL X))) A)
      (var-ty ηL entL′ T)

  -- δ at the reflexive extension, in a future
  back : ∀ d k {Ψ : Corr Δ Δ′} {C C′} (s : Ψ ⊢ C ⊑ C′) {w″} (e″ : w″ ⊒ w)
      {V V′}
    → 𝒱 d k s w″ (δ′ ↑ᴵ e″) V V′ → 𝒱 d k s w″ (δ ↑ᴵ e″) V V′
  back d k s {w″} e″ =
    𝒱-resp d k s w″ (↑ᴵ-resp {δ = δ′} {δ′ = δ} (↑ᴵ-refl {w = w} δ) e″)

------------------------------------------------------------------------
-- Values related at `∀⊑∀`, instantiated at the premise's types
------------------------------------------------------------------------

module _ (d : Dir) (n : ℕ) {Φ : Corr Δ Δ′} {T T′ A B}
    (q : Φ ⊢ T ⊑ T′) (p : pair Φ ⊢ A ⊑ B)
    (r : Φ ⊢ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  open Inst q f

  private
    T₀ = renameᵗ (toRenameᵗ ηR) T′
    B₀ = renameᵗ (toRenameᵗ (keep ηR)) B

    eqT : rightTyS (plain cd) ≡ renameᵗ (toRenameᵗ ι) T₀
    eqT = trans (substᵗ-cong T′ (lookup-tab (δr δ′)))
      (trans (var-ty (ι ∘↪ ηR) δr-var T′) (sym (renameTy-∘ ι ηR T′)))

    eqB : substᵗ (extsᵗ (δr δ′)) B ≡ renameᵗ (toRenameᵗ (keep ι)) B₀
    eqB = trans (var-ty∀ (ι ∘↪ ηR) δr-var B)
      (sym (renameTy-∘ (keep ι) (keep ηR) B))

    conv : ∀ {k} (le : k ≤′ n) → zeroℕ < k → k < n → ∀ w″ (e″ : w″ ⊒ w)
      V V′
      → 𝒱≤ d (≤′-trans le ≤′-refl) p w″
          (extPairI (leftTyS (plain cd)) (rightTyS (plain cd))
            (sem (leafBelowS d (≤′-refl {n}) (plain cd))) δ′ ↑ᴵ e″) V V′
      → 𝒱≤ d le r w″ (δ ↑ᴵ e″) V V′
    conv {k} le pos lt w″ e″ V V′ x =
      𝒱≤-cast d ≤′-refl le r w″
        (back d k r e″
          (to (𝒱-tyapp d {n′ = n} {n = n} ≤′-refl q p r env envR hδ e″
                pos lt)
            (𝒱≤-cast d (≤′-trans le ≤′-refl) ≤′-refl p w″ x)))

  tyAppPair : ∀ {Vl Vr} → allPair d n p w δ Vl Vr
    → ℰ d n r w δ
        (Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A [ renameᵗ (toRenameᵗ ηL) T ])
        (Vr ⦂∀ renameᵗ (toRenameᵗ (keep ηR)) B [ renameᵗ (toRenameᵗ ηR) T′ ])
  tyAppPair {Vl} {Vr} a =
    ℰᵍ-≡ (eqLeft A Vl) (tyapp-≡ (renameᵗᵐ-id Vr) refl refl)
      (ℰᵍ-map< d n w conv (a e₀ ≤′-refl (plain cd) wf T₀ eqT B₀ eqB))

------------------------------------------------------------------------
-- •⊑•
------------------------------------------------------------------------

compat-•⊑• : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ T T′ A B p}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ `∀ A ⊑ `∀ B ∶ ∀⊑∀ p
  → (q : Φ ⊢ T ⊑ T′) (r : Φ ⊢ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ)
  → Φ ∣ γ ⊨ M ⦂∀ A [ T ] ⊑ M′ ⦂∀ B [ T′ ] ⦂ A [ T ]ᵗ ⊑ B [ T′ ]ᵗ ∶ r
typedR (compat-•⊑• h q r) = ⊢• (typedR h)
run (compat-•⊑• {T = T} {T′} {A} {B} {p} h q r) d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n (∀⊑∀ p) r w
    (just (tyApp (renameᵗ (toRenameᵗ (keep ηL)) A)
      (renameᵗ (toRenameᵗ ηL) T)))
    (just (tyApp (renameᵗ (toRenameᵗ (keep ηR)) B)
      (renameᵗ (toRenameᵗ ηR) T′)))
    (run h d n w ηL ηR δ f σL σR G) K
  where
  K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (∀⊑∀ p) w′ (δ ↑ᴵ e) Vl Vr
    → ℰ d n′ r w′ (δ ↑ᴵ e)
        (Vl ⦂∀ renameᵗ (toRenameᵗ (keep (ρL e)))
                 (renameᵗ (toRenameᵗ (keep ηL)) A)
           [ renameᵗ (toRenameᵗ (ρL e)) (renameᵗ (toRenameᵗ ηL) T) ])
        (Vr ⦂∀ renameᵗ (toRenameᵗ (keep (ρS e)))
                 (renameᵗ (toRenameᵗ (keep ηR)) B)
           [ renameᵗ (toRenameᵗ (ρS e)) (renameᵗ (toRenameᵗ ηR) T′) ])
  K {w′} e {n′} le vl vr a =
    ℰᵍ-≡
      (tyapp-≡ refl (sym (renameTy-∘ (keep (ρL e)) (keep ηL) A))
        (sym (renameTy-∘ (ρL e) ηL T)))
      (tyapp-≡ refl (sym (renameTy-∘ (keep (ρS e)) (keep ηR) B))
        (sym (renameTy-∘ (ρS e) ηR T′)))
      (tyAppPair d n′ q p r (FundI-↑ f e) (𝒱∀ d n′ p w′ a))

------------------------------------------------------------------------
-- Values related at `∀⊑`, the left instantiated at the premise's type
------------------------------------------------------------------------

-- `ℰᵍ-map<` in `≺` with the left a type application
ℰᵍ-mapL< : ∀ n w {VR VR′ : VRel n w} {Ml : Term (ΔL w)}
    {Mr : Term (storeR w)} {Bl : Ty (sucℕ (ΔL w))} {Tl : Ty (ΔL w)}
  → (∀ {n′} (le : n′ ≤′ n) → zeroℕ < n′ → n′ < n → ∀ w′ (e : w′ ⊒ w) V V′
       → VR le w′ e V V′ → VR′ le w′ e V V′)
  → ℰᵍ ≺ n w VR (Ml ⦂∀ Bl [ Tl ]) Mr
  → ℰᵍ ≺ n w VR′ (Ml ⦂∀ Bl [ Tl ]) Mr
ℰᵍ-mapL< n w f (inj₁ r) = inj₁ r
ℰᵍ-mapL< n w f (inj₂ (inj₁ b)) = inj₂ (inj₁ b)
ℰᵍ-mapL< n w f (inj₂ (inj₂ (zeroℕ , n′ , le , ΔL′ , χsL , Vl , ΔR′ ,
    χsR , Vr , eq , none , sr , () , vr , a)))
ℰᵍ-mapL< n w f (inj₂ (inj₂ (sucℕ k , zeroℕ , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , eq , sl , sr , vl , vr , a))) =
  inj₁ (ΔL′ , χsL , Vl ,
    subst (λ j → _ —→^ j [ χsL ] Vl) (trans (sym (+-identityʳ _)) eq) sl)
ℰᵍ-mapL< n w f (inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl ,
    ΔR′ , χsR , Vr , refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags ,
    ok , v))) =
  inj₂ (inj₂ (sucℕ k , sucℕ m , le , ΔL′ , χsL , Vl , ΔR′ , χsR , Vr ,
    refl , sl , sr , vl , vr , Δ₁ , p₁ , ρ , st , tags , ok ,
    f le (s≤s z≤n) (s≤s (m≤n+m (sucℕ m) k)) _ _ _ _ v))

-- the guarded body, at a body that is not a variable, is `𝒱`
Gᵇ→𝒱 : ∀ i {Φ : Corr Δ Δ′} {C} (r : Φ ⊢ C ⊑ ★) w
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} {V V′}
  → Gᵇ ≻ (sucℕ i) r w δ V V′ → 𝒱 ≻ (sucℕ i) r w δ V V′
Gᵇ→𝒱 i ★⊑★ w ()
Gᵇ→𝒱 i (⇒⊑★ p q) w g = g
Gᵇ→𝒱 i ι⊑★ w ()
Gᵇ→𝒱 i (X⊑★ x) w ()
Gᵇ→𝒱 i (∀⊑ a z p) w g = g
Gᵇ→𝒱 i ∀★⊑★ w g = g
Gᵇ→𝒱 i (∀⊑★ ns p) w g = g
Gᵇ→𝒱 i bot⊑★ w ()

module _ {Φ : Corr Δ Δ′} {T} (q : Φ ⊢ T ⊑ ★) {w : World} {ηL ηR}
    {δ : Interp Δ Δ′ (ΔL w) (ΔR w)} (f : FundI Φ w ηL ηR δ) where

  open Inst q f

  private
    oc : OnlyS (plain cd)
    oc = wf , refl

    -- `≺`: the left's type application is counted
    onlyL : ∀ n {A B} (p : only Φ ⊢ A ⊑ B) (r : Φ ⊢ A [ T ]ᵗ ⊑ B) {Vl Vr}
      → allOnly ≺ n p w δ Vl Vr
      → ℰ ≺ n r w δ
          (Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A
            [ renameᵗ (toRenameᵗ ηL) T ]) Vr
    onlyL n {A} p r {Vl} {Vr} a =
      ℰ-≡ ≺ n r w δ (eqLeft A Vl) (renameᵗᵐ-id Vr)
        (ℰᵍ-mapL< n w conv (a e₀ ≤′-refl (plain cd) oc))
      where
      conv : ∀ {k} (le : k ≤′ n) → zeroℕ < k → k < n → ∀ w″ (e″ : w″ ⊒ w)
        V V′
        → 𝒱≤ ≺ (≤′-trans le ≤′-refl) p w″
            (extOnlyI (leftTyS (plain cd))
              (sem (onlyLeafS ≺ (≤′-refl {n}) (plain cd))) δ′ ↑ᴵ e″) V V′
        → 𝒱≤ ≺ le r w″ (δ ↑ᴵ e″) V V′
      conv {k} le pos lt w″ e″ V V′ x =
        𝒱≤-cast ≺ ≤′-refl le r w″
          (back ≺ k r e″
            (to (𝒱-tyappO ≺ {n′ = n} {n = n} ≤′-refl q p r env envR hδ e″
                  pos lt)
              (𝒱≤-cast ≺ (≤′-trans le ≤′-refl) ≤′-refl p w″ x)))

    -- `≻`, into a type other than `★`: the right does not step
    onlyR : ∀ n {A B} (p : only Φ ⊢ A ⊑ B) (r : Φ ⊢ A [ T ]ᵗ ⊑ B) {Vl Vr}
      → allOnly ≻ n p w δ Vl Vr
      → ℰ ≻ n r w δ
          (Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A
            [ renameᵗ (toRenameᵗ ηL) T ]) Vr
    onlyR n {A} p r {Vl} {Vr} a =
      ℰ-≡ ≻ n r w δ (eqLeft A Vl) (renameᵗᵐ-id Vr)
        (ℰᵍ-map⁺ ≻ n w conv (a e₀ ≤′-refl (plain cd) oc))
      where
      conv : ∀ {k} (le : k ≤′ n) → zeroℕ < k → ∀ w″ (e″ : w″ ⊒ w) V V′
        → 𝒱≤ ≻ (≤′-trans le ≤′-refl) p w″
            (extOnlyI (leftTyS (plain cd))
              (sem (onlyLeafS ≻ (≤′-refl {n}) (plain cd))) δ′ ↑ᴵ e″) V V′
        → 𝒱≤ ≻ le r w″ (δ ↑ᴵ e″) V V′
      conv {k} le pos w″ e″ V V′ x =
        𝒱≤-cast ≻ ≤′-refl le r w″
          (back ≻ k r e″
            (to (𝒱-tyappO ≻ {n′ = n} {n = n} ≤′-refl q p r env envR hδ e″
                  pos (s≤s (≤′⇒≤ le)))
              (𝒱≤-cast ≻ (≤′-trans le ≤′-refl) ≤′-refl p w″ x)))

    -- `≻` into `★`: the guarded clause, its leaf one stage down
    onlyG : ∀ j {A} (a : NonVar A) (p : only Φ ⊢ A ⊑ ★)
        (r : Φ ⊢ A [ T ]ᵗ ⊑ ★) {Vl Vr}
      → allOnlyG ≻ (sucℕ j) p w δ Vl Vr
      → ℰ ≻ (sucℕ j) r w δ
          (Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A
            [ renameᵗ (toRenameᵗ ηL) T ]) Vr
    onlyG j {A} a p r {Vl} {Vr} g =
      ℰ-≡ ≻ (sucℕ j) r w δ (eqLeft A Vl) (renameᵗᵐ-id Vr)
        (ℰᵍ-map⁺ ≻ (sucℕ j) w conv (g e₀ ≤′-refl (plain cd) oc))
      where
      conv : ∀ {m} (le : m ≤′ sucℕ j) → zeroℕ < m → ∀ w″ (e″ : w″ ⊒ w)
        V V′
        → Gᵇ≤ ≻ (≤′-trans le ≤′-refl) p w″
            (extOnlyI (leftTyS (plain cd))
              (sem (onlyLeafS ≻ (≤′-refl {j}) (plain cd))) δ′ ↑ᴵ e″) V V′
        → 𝒱≤ ≻ le r w″ (δ ↑ᴵ e″) V V′
      conv {zeroℕ} le () w″ e″ V V′ x
      conv {sucℕ i} le (s≤s z≤n) w″ e″ V V′ x =
        𝒱≤-cast ≻ ≤′-refl le r w″
          (back ≻ (sucℕ i) r e″
            (Gᵇ→𝒱 i r w″
              (subst (λ r′ → Gᵇ ≻ (sucℕ i) r′ w″ (δ′ ↑ᴵ e″) V V′)
                (⊑-unique (substᵖ (singleOˢ q) p) r)
                (to (Gᵇ-subst ≻ (sucℕ i) (singleOˢ q) a p w″
                      (SubI-↑ (SubI-singleO ≻ (≤′-refl {j}) q env envR hδ)
                        e″)
                      (≤′⇒≤ le))
                  (Gᵇ≤→Gᵇ ≻ (≤′-trans le ≤′-refl) p w″ x)))))

  tyAppOnly : ∀ d n {A B} (a : NonVar A) (z : zero ∈ᵗ A)
      (p : only Φ ⊢ A ⊑ B) (r : Φ ⊢ A [ T ]ᵗ ⊑ B) {Vl Vr}
    → 𝒱 d n (∀⊑ a z p) w δ Vl Vr
    → ℰ d n r w δ
        (Vl ⦂∀ renameᵗ (toRenameᵗ (keep ηL)) A
          [ renameᵗ (toRenameᵗ ηL) T ]) Vr
  tyAppOnly ≺ n {B = ★} a z p r (i , v) = onlyL n p r v
  tyAppOnly ≺ n {B = ＇ Y} a z p r v = onlyL n p r v
  tyAppOnly ≺ n {B = ‵ ι} a z p r v = onlyL n p r v
  tyAppOnly ≺ n {B = B₁ ⇒ B₂} a z p r v = onlyL n p r v
  tyAppOnly ≺ n {B = `∀ B₁} a z p r v = onlyL n p r v
  tyAppOnly ≻ zeroℕ {B = ★} a z p r v = ℰ-zero ≻ r w
  tyAppOnly ≻ (sucℕ j) {B = ★} a z p r (i , v) = onlyG j a p r v
  tyAppOnly ≻ n {B = ＇ Y} a z p r v = onlyR n p r v
  tyAppOnly ≻ n {B = ‵ ι} a z p r v = onlyR n p r v
  tyAppOnly ≻ n {B = B₁ ⇒ B₂} a z p r v = onlyR n p r v
  tyAppOnly ≻ n {B = `∀ B₁} a z p r v = onlyR n p r v

------------------------------------------------------------------------
-- •⊑
------------------------------------------------------------------------

compat-•⊑ : ∀ {Φ : Corr Δ Δ′} {γ : PrecCtx Φ} {M M′ T A B p Anv z∈A}
  → Φ ∣ γ ⊨ M ⊑ M′ ⦂ `∀ A ⊑ B ∶ ∀⊑ Anv z∈A p
  → (q : Φ ⊢ T ⊑ ★) (r : Φ ⊢ A [ T ]ᵗ ⊑ B)
  → Φ ∣ γ ⊨ M ⦂∀ A [ T ] ⊑ M′ ⦂ A [ T ]ᵗ ⊑ B ∶ r
typedR (compat-•⊑ h q r) = typedR h
run (compat-•⊑ {T = T} {A} {p = p} {Anv} {z∈A} h q r)
    d n w ηL ηR δ f σL σR G =
  ℰ-bind₂ d n (∀⊑ Anv z∈A p) r w
    (just (tyApp (renameᵗ (toRenameᵗ (keep ηL)) A)
      (renameᵗ (toRenameᵗ ηL) T)))
    nothing (run h d n w ηL ηR δ f σL σR G) K
  where
  K : ∀ {w′} (e : w′ ⊒ w) {n′} → n′ ≤ n → ∀ {Vl Vr}
    → Value Vl → Value Vr → 𝒱 d n′ (∀⊑ Anv z∈A p) w′ (δ ↑ᴵ e) Vl Vr
    → ℰ d n′ r w′ (δ ↑ᴵ e)
        (Vl ⦂∀ renameᵗ (toRenameᵗ (keep (ρL e)))
                 (renameᵗ (toRenameᵗ (keep ηL)) A)
           [ renameᵗ (toRenameᵗ (ρL e)) (renameᵗ (toRenameᵗ ηL) T) ]) Vr
  K {w′} e {n′} le vl vr a =
    ℰᵍ-≡
      (tyapp-≡ refl (sym (renameTy-∘ (keep (ρL e)) (keep ηL) A))
        (sym (renameTy-∘ (ρL e) ηL T)))
      refl
      (tyAppOnly q (FundI-↑ f e) d n′ Anv z∈A p r a)
