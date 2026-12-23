# Design alternative (b): `id_A` at every type

> References to `ParamRelation.agda` and `proof/Param/` are to the retired
> parametricity relation, last at commit `c4b71b1a`.  Its `IdWrap` is now
> `Proxied` (`proof/LR/FreeK.agda`).

Recorded 2026-12-21 for a later decision; not scheduled.  It is
alternative (b) of [param-paper-check.md](param-paper-check.md),
Section 3, and GTSFImp's option (C) (`GTSFImp/notes/parametricity.md`,
Section 9).  It is c26's design: c26 types `id_A : A ⇒_Σ A` at every
`A` (`papers/cambridge26.lagda.md` 2477) and reduces
`V ⟨id_A⟩ —→ V` (2742).  Every rule quoted below was checked against
the Agda on `main` at the time of writing.

In this note `p` is the coercion `id_ℕ → id_ℕ`, and

    k2 = ΛX. ΛY. λx. λy. x     : ∀X. ∀Y. X ⇒ Y ⇒ X
    g  = λy. y                 : ℕ ⇒ ℕ


## 1. The example: run 2 of the paper check

`k2 [ℕ⇒ℕ] [𝔹] g true` compiles to two binders.  Today the second
binder's generated reveal, on `(ℕ⇒ℕ) ⇒ β ⇒ (ℕ⇒ℕ)`, is

    r₂ = p → β♯ → p

because the generator walks `ℕ ⇒ ℕ`, where `β` does not occur, down to
its atoms.  The run (checked, `notes/ParamNuRuns.agda`, `run2-result`)
returns

    g ⟨p⟩ ⟨p⟩

The first `p` wraps `g` on the way in, before `α♯` seals it; the second
wraps the result on the way out.  This is why `free-k`
(`FreeTheorems.agda`) concludes only `IdWrap g W` ("`W` is `g` under
reflexive proxies"), and why a free theorem that applies one argument to
another (composition, [idwrap-paper-check.md](idwrap-paper-check.md))
needs the lemma "values under reflexive proxies are related by `𝒱` to
the unwrapped values".

Under (b) the generator emits `id_{ℕ⇒ℕ}` there:

    r₂ = id_{ℕ⇒ℕ} → β♯ → id_{ℕ⇒ℕ}

The argument becomes `g ⟨id_{ℕ⇒ℕ}⟩`, which `β-id` turns into `g`
before `α♯` seals it, and the result `g ⟨id_{ℕ⇒ℕ}⟩` steps to `g`.  The
run returns exactly `g`.  So `free-k` holds exactly, with `R_X =
{(g, g)}`, and `Refl⇝`, `IdWrap`, `refl-gen`, `refl𝒪` and the
IdWrap ⊆ 𝒱 lemma are not needed.  Likewise composition
(`notes/IdWrapRuns.agda`, `comp2`): `F [ℕ⇒ℕ] [ℕ⇒ℕ] (λh. λx. h x) g`
returns `λx. (g ⟨p⟩ ⟨p⟩) x` today; under (b) both proxies are
`id_{ℕ⇒ℕ}` and step away before `f` is called, so it returns
`λx. g x`, which is what `f g` returns.


## 2. Syntax: `id` at every type

Today (`Coercion.agda` 58-61):

    id : ∀ {A}
      → Atom A
        ---------
      → μ ⊢ A ⇝ A

Under (b), the `Atom` premise is dropped:

    id : ∀ {A}
        ---------
      → μ ⊢ A ⇝ A

Consistency evidence (`Consistency.agda`) keeps `id` at atoms, so the
embedding `⌈_⌉` (`Coercion.agda` 190) still produces `id` only at atoms.


## 3. Reduction: `β-id` at every type

Today (`Reduction.agda` 193-196):

    β-id : ∀ {V : Term Δ} {μ : Env∼ Δ} {A : Ty Δ} {a : Atom A}
      → Value V
        ------------------------
      → V ⟨ id {μ = μ} a ⟩ —→ V

Under (b):

    β-id : ∀ {V : Term Δ} {μ : Env∼ Δ} {A : Ty Δ}
      → Value V
        ----------------------
      → V ⟨ id {μ = μ} ⟩ —→ V

`id_A` is never inert, so `V ⟨id_A⟩` is never a value and `β-⇒`,
`β-∀•` cannot fire on it: no new overlap.


## 4. The generator: `id_B` where its name does not occur

Today the reveal `〖 X , R ↑ B 〗` and the conceal `makeConceal X R B`
(`Coercion.agda` 434-458) recurse on `B` all the way down; at a type
without `X` they produce a proxy built from `id` at the atoms, `↦` and
`∀ᶜ`, for example (lines 443-445):

    〖 X , R ↑ A ⇒ B 〗 = makeConceal X R A ↦ 〖 X , R ↑ B 〗
    〖 X , R ↑ `∀ A 〗  = ∀ᶜ 〖 suc X , ⇑ᵗ R ↑ A 〗

Under (b), both functions first test whether `X` occurs in `B`; if it
does not, they return `id_B`.  Since then `replaceTy X R B ≡ B`, the
result is transported along that equation (a new lemma,
`replaceTy-∉`).  On run 2: `(ℕ⇒ℕ)⟪β↑𝔹⟫ = id_{ℕ⇒ℕ}` in place of `p`.


## 5. The catch: `id` at a ground type under a tag

**Example.**  `(λx.x) ⟨ id_{★⇒★} ! ⟩` is typed under (b), but it is
neither a value nor a redex:

* it is not a value, because `Inert`'s `inj` (`CastTerms.agda` 69-72)
  wants the tag's coercion to be `⌈ idᵍ ★⇒★ ⌉ = id_★ ↦ id_★`
  (`Consistency.agda` 334), not `id_{★⇒★}`;
* `ground` (`Reduction.agda` 206-213) does not fire, since its premise
  `A ≢ G` fails (`A = G = ★ ⇒ ★`);
* no other rule matches.

So progress fails.  The lemma that breaks is `to-ground⇝`
(`proof/TypeSafety/Progress.agda` 333-374): a coercion into a ground
`G` is `⌈ idᵍ G ⌉` or has source `≠ G`; `id_G` is a third case.  The
mirror image is `(λx.x) ⟨★⇒★ !⟩ ⟨？ id_{★⇒★}⟩`: `expand`
(`Reduction.agda` 215-222) needs `G ≢ B`, `tag-untag` (224-231) and
`tag-untag-bad` (233-240) need `？ ⌈ idᵍ G ⌉`, and `from-ground⇝`
(`Progress.agda` 376-) breaks.

The grounds are `＇ X`, `‵ ι`, `★ ⇒ ★` and `` `∀ ★ ``
(`Types.agda` 187-191).  At `＇ X` and `‵ ι`, `⌈ idᵍ G ⌉` already is
`id_G`, so only `★ ⇒ ★` and `` `∀ ★ `` are affected
(`⌈ idᵍ ∀★ ⌉ = ∀ᶜ id_★`, `Consistency.agda` 337).

No compiled program reaches this term: `⌈_⌉` produces `id` only at
atoms, the generator produces no tags, and `ground`/`expand` produce
`⌈ idᵍ G ⌉`.  But progress is stated for every typed term.  The catch is
GTSFNu's, not c26's: c26 has `G!` as a coercion of its own, composed
with `;`, where GTSFNu fuses the tag with the coercion before it.

**Fixes.**

* **(b1) Two rules more, one per side**, for `G = ★ ⇒ ★` and
  `G = ∀ ★`:

      V ⟨ id_G ! ⟩    —→  V ⟨ ⌈ idᵍ G ⌉ ! ⟩
      V ⟨ ？ id_G ⟩   —→  V ⟨ ？ ⌈ idᵍ G ⌉ ⟩

  They are disjoint from `ground` and `expand` (whose premises say the
  coercion's other end is not `G`).
* **(b2) `id_G` is the canonical tag.**  `inj`, `tag-untag` and
  `tag-untag-bad` use `id_G` in place of `⌈ idᵍ G ⌉`; the premises of
  `ground` and `expand` become "`c` is not `id_G`".  Then
  `V ⟨(id_★ ↦ id_★) !⟩` steps by `ground`, and `idᵍ`'s embedding is no
  longer the tag.

A third way, noted while checking: validity (`Coercion.agda` 381-391)
could reject `id` directly under `!` or `？` at `★ ⇒ ★` and `` `∀ ★ ``,
so that the stuck term is not typed.  No reduction creates such a
cast, so preservation would not need it.

**Recommendation: (b1)**, as a step of its own: it adds rules and
changes none, so `Inert`, the tag rows and the relation's `Inj` view
(`ParamRelation.agda` 89-98) stay as they are.


## 6. The other rules and definitions, checked

| where | under (b1) |
|---|---|
| `ground`, `Reduction.agda` 206-213 | unchanged |
| `expand`, 215-222 | unchanged |
| `tag-untag`, 224-231; `tag-untag-bad`, 233-240 | unchanged |
| `Inert`, `CastTerms.agda` 67-93 | unchanged; `id_A` is not inert at any `A` |
| validity `♯-id`, `Coercion.agda` 368-369 | drop the implicit `{a : Atom A}`; the other rules (365-418) are unchanged |
| `GenSafe`, `Coercion.agda` 343-357 | unchanged: an `id` cannot be a `ν` body (`⇑ᵗ A ⇝ B` with `zero ∈ᵗ B` would need `⇑ᵗ A ≡ B`), nor a `ν̅` body |
| `rename⇝`, `Coercion.agda` 291-293 | three `id` cases become one |
| generator, `Coercion.agda` 434-458 | changed (Section 4) |
| `Eval.agda`: `cast-redex?` (171), `idᵍ?` (40-48) | `β-id` at any type; the two new redexes |

Under (b2) the rows for `ground`, `expand`, `tag-untag`,
`tag-untag-bad`, `Inert` and `Eval`'s `idᵍ?` change too.


## 7. Proofs that would be touched

Grep counts over `GTSFNu/` (rough, overlapping): `β-id` 79 lines in 23
files; `Atom` 25 lines in 13 files; `idᵍ` 135 lines in 22 files.

* Type safety: `Progress` (`to-ground⇝`, `from-ground⇝`, the new
  rules, `cast-value-progress` at `♯-id`, line 561), `Preservation`,
  `proof/Reduction/Determinism`, `Eval`.
* The generator's typing and validity: `proof/CompileTyping`
  (`reveal-valid`), with `replaceTy-∉`.
* The DGG: the cast lemma and its rows that mention `id` or `Atom`
  (`proof/LR/CastLemma`, `CastInductionL`, `CastCases`, `CastSubst`,
  `EagerCast`, `IdentityCast`, `DropId`), and the lemmas over the
  generated reveal (`RevealSubst`, `Case7Body`, `Case7Gen`,
  `Case7Pair`, `ConvLemma`).
* Parametricity: `proof/Param/CastLemma` (`caseId`, lines 54-64, at
  any type), `CastTag` and `CastInj` (the new rules), `FreeKit` and
  `proof/Param/FreeTheorems` (`free-k` exact; `Refl⇝`, `IdWrap`,
  `refl-gen`, `refl𝒪` deleted).  `CastBind` takes any valid coercion,
  so it does not change.

No effort estimate is given.
