# Relational parametricity for GTSFNu: design note

Step 3 of [plan.md](plan.md).  A port of GTSFImp's parametricity proof
(`GTSFImp/notes/parametricity.md`, PR #247) to GTSFNu's cast calculus,
following the paper check [param-paper-check.md](param-paper-check.md)
(cited below as "the paper check").  The graduality relation
(`proof/LR/`) is not modified.


## 1. Status and progress

`make check` passes (`--safe`, no postulates, no holes).

- [x] Worlds, interpretations, the relation (`ParamWorld`,
  `ParamRelation`, `Resizing`)
- [x] Weakening, monotonicity, renaming (`Wk`, `Mono`, `Ren`)
- [x] Stored relations and pair uniqueness (`Pairs`)
- [x] The expression lemmas and the bind lemma (`Expr`, `Bind`,
  `PlugInv`)
- [x] The cast lemma (`CastVar`, `CastTag`, `CastInj`, `CastFun`,
  `CastAll`, `CastBind`, `CastLemma`)
- [x] Compatibility and the fundamental theorem (`Compat`,
  `CompatCast`, `Fundamental`, `Parametricity`)
- [x] `parametricity-compileᴱ`
- [x] Free theorems, exact: identity, choice, constant, empty,
  iteration at the identity (`FreeKit`, `FreeTheorems`)
- [x] `free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`), alternative (a) of the paper
  check, Section 3: the first argument under reflexive proxies
  (Section 10)


## 2. What changed from GTSFImp

The paper check's design, as built:

- An interpretation is a vector of name pairs (`Interp Δ m n`).
- The variable clause is GTSFImp's `Sealed`, read exactly: no `R≈`,
  `Close`, `IdStep`, `Refl`, `SealFree` or semantic entries.
- The `∀` clause quantifies over the newest name pair on each side and
  an arbitrary stored relation (`newPair w′ r`).
- The binder `να:=A. L α ⟨c⟩` is one compatibility lemma (`compat-ν`):
  the bind lemma, `ν-step` on both sides, pairing the new names with
  `𝒱⟦A⟧ρ`, the value's `∀` clause, the cast lemma, then renaming.  The
  cast lemma's `ν̅` row is the same binder proof at `★` (`binderV`).

Deleted relative to GTSFImp's `proof/Param` (14 modules): the reveal
lemmas (`Reveal`, `RevealKit`, `RevealPair`, `RevealR`,
`RevealSyntax`), the closure lemmas (`Closure`, `ClosureR`),
compositionality (`Comp`), the conversion and type-application
compatibility (`CompatConv`, `CompatTyApp`, `CompatTyAbs`), the
instantiation and generalization cast rows (`CastInst`, `CastGen`)
and `BindSide`.  Added: `CastBind` (the binder, shared by `compat-ν`
and the `ν̅` row).


## 3. Theorem statements

`Resizing` (`Resizing.agda`) is a module parameter, never a postulate;
its justification is GTSFImp's note, Section 3.

```agda
fundamental : (res : Resizing) {Δ : ℕ} {Γ : TermCtx Δ} {M : Term Δ}
  {A : Ty Δ}
  → ⟨ Δ , liftsᵗ Δ , Γ ⟩ ⊢ M ⦂ A → Compat.Sem res Γ M A

parametricity : (res : Resizing) {M : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ M ⦂ A
  → (k : ℕ) → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A M M

parametricity-compileᴱ : (res : Resizing) {M : GTerm 0} {A : Ty 0}
  → (M⊢ : 0 ∣ [] ⊢ M ⦂ A)
  → (k : ℕ)
  → PR.ℰ res k ∅ʷ (PR.∅ᴵ res) A (compileᴱ M⊢) (compileᴱ M⊢)

free-id : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m} {W : Term m}
  {F V : Term 0} {A : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩ ⊢ F ⦂ `∀ (＇ zero ⇒ ＇ zero)
  → Value V
  → tyApp F (＇ zero ⇒ ＇ zero) A · V —↠[ χs ] W → Value W
  → W ≐ wkTm (0≼ m) V
```

`Sem Γ M A` closes M with name pairs paired in the world and related
values.  `tyApp F B A` is the elaborator's binder
`να:=A. F α ⟨〖α, A ↑ B〗⟩`.  `free-id` is exact at every closed A and
for every value V, typed or not: the paper check's run 1
(`(να:=ℕ⇒ℕ. f α ⟨α♯ → α♭⟩) · g` returns `g`) is an instance.
`free-id-compileᴱ` is `free-id` for `compileᴱ F⊢`.  The other free
theorems are in Section 9.


## 4. The relation

A world at stage k and store sizes m, n (`World k m n`) lists name
pairs, each carrying a stored relation; truncation `⌊ w ⌋` goes one
stage down.  `𝒱 k w ρ A V V′` and `ℰ k w ρ A M M′` are by stage:

- `𝒱 (suc k) w ρ (＇ X)`: `Sealed w (σL ρ X) (σR ρ X)`, both values
  sealed at the pair, payloads related by the pair's relation;
- the function clause quantifies over extensions `w′ ⊒ w` and related
  arguments; the `∀` clause over extensions and a relation `r` for the
  new pair (`newPair w′ r`, `extᴵ (ρ ↑ᴵ e)`);
- `ℰ (suc k)`: a value on the left gives a right run to a related
  value in an extension; blame gives blame; a step goes one stage
  down.

Example: at `ρ = (α, α′) ∷ []` with α, α′ paired with relation r,
`V = U ⟨α♯T⟩` and `V′ = U′ ⟨α′♯T′⟩` are related at `＇ zero` when
`(T, T′, U, U′)` is in r.

Monotonicity (`mono𝒱`) and renaming (`Ren`) are as in GTSFImp, with
interpretations weakened by `wkᴵ`.


## 5. Stored relations

A pair stores `restrictS S κ k` for a semantic relation S with a
Kripke proof κ (`Pairs`).  Pair uniqueness (`pair-unique`) makes any
two stored relations of one pair equal, so a reader of a sealed value
gets the producer's relation.


## 6. The fundamental theorem

By induction on typing, with one compatibility lemma per rule
(`Compat`, `CompatCast`).  The bind lemma (`ℰ-bind`) moves through
evaluation frames.  `V •` is not typed in a source-shaped context, so
it has no case.


## 7. The cast lemma

By structural induction on validity (`liftsᵗ Δ ⊢♯ c`): identity,
function, `∀ᶜ`, tags and projections, `ν̅` (the binder at `★`), `νᶜ`,
seals and unseals, `bot`.  No row inspects an arbitrary relation
(the paper check, Section 7).


## 8. Size

Clean build of `GTSFNu` (all `*.agdai` deleted, then `make check`):
192 s.

The parametricity development is 5,690 lines in 24 files (top-level
`ParamWorld`, `ParamRelation`, `Parametricity`, `FreeTheorems`,
`Resizing`, and `proof/Param/`), against GTSFImp's 9,847 lines in 37
files.  The free theorems are 1,529 of the 5,690 (`FreeKit` 896,
`proof/Param/FreeTheorems` 545, top-level `FreeTheorems` 88); `free-k`
added 380 lines.


## 9. Free theorems

**Definition: results related by a postcondition.**  The binder's
result type is closed, so `ℰ`'s postcondition `𝒱⟦A⟧` cannot say
"returns V".  `FreeKit` defines `𝒪 k Q M M′`: if M returns a value
within k steps then M′ returns a value and Q holds of the two.  `𝒪`
moves through frames (`𝒪-frame`) and follows from `ℰ` where related
values satisfy Q (`ℰ-𝒪`); `adequate` reads Q off a terminating run.

**Definition: the chosen relation.**  The binder's pair carries
`SealR` of `Chosen A A′ P`: sealed at the closed types A, A′, with
payloads related by P, any relation closed under weakening.  The five
theorems below take `P = Lift P₀`, weakenings of closed values related
by P₀; `free-k` takes another (Section 10).  The binder lemma
`binder𝒪` uses the term's own `∀` clause at that pair; the reveal's
seals and unseals are handled by `seal𝒱`, `unseal𝒪`, `apply𝒪`,
`applySeal`, `sealApp` and `idWrap𝒱`, at any variable pinned to the
pair (`At X`).

Example (`free-id`, `A = ℕ ⇒ ℕ`, `V = g`): the reveal is `α♯ ↦ α♭`;
`g ⟨α♯⟩` is related at `X` because `(g, g) ∈ P = {(V, V′) | V ≐ g}`;
the function clause returns `U ⟨α♯⟩` with `(U, U′)` in `Lift P`; `α♭`
opens it to `U = g`.

**As proved** (`FreeTheorems.agda`, `Parametricity.agda`), each for
every closed type and every value argument:

| theorem | type | conclusion |
|---|---|---|
| `free-id` | `∀X. X ⇒ X` | `W ≐ V` |
| `free-choice` | `∀X. X ⇒ X ⇒ X` | `W ≐ a ∨ W ≐ b` |
| `free-const` | `∀X. X ⇒ ι` | at any A, A′, a, a′: one constant κ |
| `free-empty` | `∀X. X` | no run returns a value |
| `free-iter-id` | `∀X. (X ⇒ X) ⇒ X ⇒ X` | at `λx. x` and z: `W ≐ z` |
| `free-k` | `∀X. ∀Y. X ⇒ Y ⇒ X` | `IdWrap a W` (Section 10) |

The relational forms (`ident-rel`, `choice-rel`, `iter-rel`: two runs
at A and A′ with arguments related by P, results in `Lift P`) are in
`proof/Param/FreeTheorems.agda`.  GTSFImp's `*-atom` variants merge
into the exact forms.


## 10. `free-k`: the first argument under reflexive proxies

Example (the paper check, run 2): `k2 [ℕ⇒ℕ] [𝔹] g true` returns
`g ⟨p⟩ ⟨p⟩` with `p = id_ℕ ↦ id_ℕ`.  The outer binder's coercion, at
`⇑A ⇒ Y ⇒ ⇑A`, is `q⁻ ↦ (β♯ ↦ q⁺)`.  The generator builds `q⁻` and
`q⁺` at `⇑A = ℕ ⇒ ℕ`, which has no occurrence of Y, and gives
`q⁻ = q⁺ = p`, not `id` (`id` is only at atoms).  So `g` is wrapped
once on the way in (`g ⟨p⟩`) and once more on the way out.  At
`A = ι` the proxies are `id ι`, which step away, and the result is the
argument itself.

**Definition: reflexive proxies.**  `Refl⇝ q`: q is built from `id`
at atoms, `↦` and `∀ᶜ`.  `IdWrap V W`: W is V under zero or more such
coercions.  Run 2's result is `IdWrap g (g ⟨p⟩ ⟨p⟩)`.  `refl-gen`:
the generated coercions at a type with no occurrence of the variable
are reflexive.

```agda
free-k : (res : Resizing) {m : ℕ} {χs : StoreChanges 0 m}
  {W : Term m} {F a b : Term 0} {A B : Ty 0}
  → ⟨ 0 , store-empty , [] ⟩
      ⊢ F ⦂ `∀ (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero))
  → Value a → Value b
  → tyApp (tyApp F (`∀ (＇ suc zero ⇒ ＇ zero ⇒ ＇ suc zero)) A)
      (⇑ᵗ A ⇒ ＇ zero ⇒ ⇑ᵗ A) B · a · b —↠[ χs ] W
  → Value W
  → ∥ Kit.IdWrap res (wkTm (0≼ m) a) W ∥
```

**Proof** (`Kfun` in `proof/Param/FreeTheorems.agda`).  Two chosen
relations: X's pair carries "a and a′ under reflexive proxies"
(`Wrap a a′`), Y's pair carries any two values.

1. The inner binder (`binder𝒪`) gives `V ⟨∀ᶜ c⟩` with V related at
   `∀Y. X ⇒ Y ⇒ X` under X's pair.  The outer binder's `ν-step` and
   `β-∀•` reach `(V •) ⟨c⟩ ⟨q⁻ ↦ β♯ ↦ q⁺⟩`, with `V •` related at
   `X ⇒ Y ⇒ X` under both pairs (V's own `∀` clause at Y's pair).
2. `· a`: `a ⟨q⁻⟩` is a value or steps to a (`refl𝒪`); either way it
   is in `Wrap a a′`, so `c`'s `α♯` seals it at X (`applySeal`).
3. `· b`: `b ⟨β♯⟩ ⟨id β⟩` steps to `b ⟨β♯⟩`, related at Y
   (`idArgℰ`).
4. The result is sealed at X; `α♭` opens it to a payload in
   `Wrap a a′` (`unsealAt`), and `q⁺` adds at most one reflexive
   proxy (`refl𝒪`).

The kit was generalized, not copied: `ℰ-𝒪` keeps any invariant
(`Keep`, `Hyp`), `At X` pins any variable of an interpretation,
`Chosen` takes any relation closed under weakening, and `apply𝒪` takes
the application's `ℰ`.  The relation and the fundamental theorem are
unchanged.  `free-k` has no relational form and no `compileᴱ` form;
`Kfun` itself is relational (types A, A′, B, B′, arguments a, a′,
b, b′).
