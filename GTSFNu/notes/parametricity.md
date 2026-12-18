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
- [ ] `free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`), alternative (a) of the paper
  check, Section 3: not done (Section 10)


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

Clean build of `GTSFNu` (`make clean; make check`): 184 s.

The parametricity development is 5,310 lines in 24 files (top-level
`ParamWorld`, `ParamRelation`, `Parametricity`, `FreeTheorems`,
`Resizing`, and `proof/Param/`), against GTSFImp's 9,847 lines in 37
files.  The free theorems are 1,149 of the 5,310 (`FreeKit` 708,
`proof/Param/FreeTheorems` 369, top-level `FreeTheorems` 72).


## 9. Free theorems

**Definition: results related by a postcondition.**  The binder's
result type is closed, so `ℰ`'s postcondition `𝒱⟦A⟧` cannot say
"returns V".  `FreeKit` defines `𝒪 k Q M M′`: if M returns a value
within k steps then M′ returns a value and Q holds of the two.  `𝒪`
moves through frames (`𝒪-frame`) and follows from `ℰ` where related
values satisfy Q (`ℰ-𝒪`); `adequate` reads Q off a terminating run.

**Definition: the chosen relation.**  The binder's pair carries
`SealR A A′ P`: sealed at the closed types A, A′, with payloads that
are weakenings of closed values related by P (`Lift P`).  The binder
lemma `binder𝒪` uses the term's own `∀` clause at that pair; the
reveal's seals and unseals are handled by `seal𝒱`, `unseal𝒪`,
`apply𝒪`, `applySeal`, `sealApp` and `idWrap𝒱`.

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

The relational forms (`ident-rel`, `choice-rel`, `iter-rel`: two runs
at A and A′ with arguments related by P, results in `Lift P`) are in
`proof/Param/FreeTheorems.agda`.  GTSFImp's `*-atom` variants merge
into the exact forms.


## 10. `free-k`: not done

`free-k` (`∀X. ∀Y. X ⇒ Y ⇒ X`) is not exact (the paper check, run 2:
`k2 [ℕ⇒ℕ] [𝔹] g true` returns `g ⟨p⟩ ⟨p⟩`).  Alternative (a) was
chosen: the result is the first argument under reflexive proxies.
Its proof needs what the five theorems above do not:

- a payload relation closed under reflexive proxies at closed types
  (`a ⟨q⟩` for `q` built from `id` at atoms, `↦` and `∀ᶜ`), in place
  of `Lift P`;
- the inner binder's value `V ⟨∀ᶜ c⟩` carried through the outer
  binder: `ν-step`, the type application of a `∀ᶜ` proxy, and the
  value's `∀` clause at a second chosen pair;
- the chosen-pair kit (`Chosen` in `FreeKit`) for two variables.

None of this touches the relation or the fundamental theorem.
