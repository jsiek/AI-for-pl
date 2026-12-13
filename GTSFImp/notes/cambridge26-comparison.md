# cambridge26 versus GTSFImp: can the DGG logical relation be ported?

Sources: `GTSF/cambridge26.lagda.md` (Siek, Thiemann, Wadler, version
25; cited below as c26 with line numbers) and `GTSFImp/notes/overview.md`
(cited as "overview", by section).  Line numbers are those of the
current files.

**Sides.**  This note writes **mp** for the more precise program and
**lp** for the less precise one.  In GTSFImp, `M ⊑ M′` puts mp on the
left and lp (primed) on the right.  In c26, `γ ⊢ M ⊒ M′ : p` puts lp
on the left and mp (primed) on the right, and a precision `p : A ⊒ B`
has the less precise type `A` on the left.  So GTSFImp's `∀⊑`
(`∀X.A ⊑ B`) is c26's `να.p : B ⊒ ∀X.A`.


# 1. Verdict

The test program (GTSFImp's Obstacle O1), reduced by hand in c26:

    V   = (λy.y) ⟨να.α!→α?⟩                   G ⊢→ V in both programs
    mp  : f [ℕ] allocates α₁:=ℕ, f [𝔹] allocates α₂:=𝔹 (at each call)
    lp  : V ⟨ν̅α.α♯→α♭⟩ allocates β₁:=★, once, before f is called;
          V β₁ ⊢→ (λy.y)⟨β₁!→β₁?⟩ allocates nothing

Inside `λy.y` the mp's `3` is tagged `α₁!` and its `true` is tagged
`α₂!`; the lp's `3⟨ℕ!⟩` and `true⟨𝔹!⟩` are both tagged `β₁!`.  So the
O1 timing exists in c26 too: the lp allocates first, and once for two
mp allocations (Section 3).  In GTSFImp the lp allocates two names
there (`β₁:=★` by `β-inst`, then `β₂:=β₁` by `β-gen`); in c26 it
allocates one.

* **The hypothesis is wrong as stated.**  `να.s` does not allocate when
  the coercion is applied: `V⟨να.s⟩` is a value (c26 2432), the
  counterpart of a GTSFImp `gen` value.  The eager one is `ν̅α.s`
  (c26 2720), the counterpart of `inst`.  The ⊒⟨ν⟩ paradox is not O1:
  it is a projection suspended under `να` (`να.(★→★)?;(α!→α?)`), which
  GTSFImp's typing excludes (`gen` needs a source type other than `★`,
  `Consistency.agda:297`).  The two are related only in that ⊒⟨ν⟩ was
  added to handle the first half of O1 (c26 Example 21, 2354: "demonstrates
  need for ⊒⟨ν⟩").
* **The paradox is worse than a proof obstacle.**  As the rules
  stand, c26's term narrowing relates an lp that blames to an mp that
  is a value (Section 3.3), so Catchup, and the gradual guarantee, fail
  for it.  c26's own proposed fix (c26 3458-3472: `να` only from a
  ground type) is GTSFImp's side condition on `gen`.
* **Port: feasible in outline, likely simpler in one place.**  In c26
  a type application `V α` never allocates; only `να:=A.N` binders do,
  once per instantiation site.  So the hypothetical re-runs that forced
  GTSFImp's replay (reserved right names) allocate nothing in c26, and
  replay is probably unnecessary (inference, Section 5).  The
  many-to-one partner map of GTSFImp's worlds is still needed (`α₁`
  and `α₂` both pair with `β₁`).  The cast lemma, the conversion
  lemmas and the codes must be redone for c26's coercions, and the
  fundamental lemma needs one-sided cast lemmas on both sides, because
  c26 has one-sided cast rules for mp and for lp.


# 2. Where names are allocated

## Three traces

**(a) A source type application.**  Both calculi allocate lazily, at
the type application, one name.

GTSFImp (overview Section 6; rules `β-Λ`, `β-reveal-⇒`, `β`,
`conceal-reveal`):

       (ΛX. λx. x) ⦂∀X.(X⇒X) [ℕ] · 42
    —→[α:=ℕ]  ((λx. x) ↑ (seal α ℕ ↦↑ unseal α ℕ)) · 42
    —→  ((λx. x) · (42 ↓ seal α ℕ)) ↑ unseal α ℕ
    —→  (42 ↓ seal α ℕ) ↑ unseal α ℕ
    —→  42

c26 (compiled as in c26 Example 8, 1531: `L A ~> να:=A. L α ⟨B[α♯]⟩`):

       (να:=ℕ. (ΛX.λx.x) α ⟨α♯→α♭⟩) 42
    —→_{α:=ℕ}  ((ΛX.λx.x) α ⟨α♯→α♭⟩) 42
    ⊢→  ((λx.x) ⟨α♯→α♭⟩) 42
    ⊢→  ((λx.x) (42⟨α♯⟩)) ⟨α♭⟩
    ⊢→  42⟨α♯⟩⟨α♭⟩
    ⊢→  42

GTSFImp's reduction generates the conversion `(α⇒α)⟪α↑ℕ⟫`; in c26
compilation places the coercion `α♯→α♭`, and the step `(ΛX.V) α` is
pure.

**(b) A cast from `∀` to a non-`∀` type, on a `Λ`.**  Both allocate
eagerly, at the cast.  GTSFImp allocates two names, c26 one.

GTSFImp (`instExample`, overview Section 6, with
`s↑ = seal α ★ ↦↑ unseal α ★`, `r↑ = seal β α ↦↑ unseal β α`):

       (ΛX. λx. x) ⟨ inst X. (？X ↦ X!) ⟩
    —→[α:=★]  ((ΛX. λx. x) ⦂∀X.(X⇒X) [α] ↑ s↑) ⟨ id ★ ↦ id ★ ⟩
    —→[β:=α]  (((λx. x) ↑ r↑) ↑ s↑) ⟨ id ★ ↦ id ★ ⟩

c26 (rule `V⟨ν̅α.c⟩ ⊢→ να:=★.(V α ⟨c[α]⟩)`, c26 2720):

       (ΛX.λx.x) ⟨ν̅α.α♯→α♭⟩
    ⊢→  να:=★. (ΛX.λx.x) α ⟨α♯→α♭⟩
    —→_{β₁:=★}  (ΛX.λx.x) β₁ ⟨β₁♯→β₁♭⟩
    ⊢→  (λx.x) ⟨β₁♯→β₁♭⟩

**(c) Instantiating a generalized value.**  One name in each, but
GTSFImp allocates it in `β-gen` itself, while in c26 the enclosing
binder allocated it and `(V⟨να.c⟩) α ⊢→ V⟨c[α]⟩` (c26 2719) reuses it.

GTSFImp (`genExample`, overview Section 6, `c = α! ↦ ？α`):

       ((λx. x) ⟨ gen X. (X! ↦ ？X) ⟩) ⦂∀X.(X ⇒ X) [ℕ] · 42
    —→[α:=ℕ]  ((λx. x) ⟨ c ⟩ ↑ (seal α ℕ ↦↑ unseal α ℕ)) · 42
    —↠  42

c26:

       (να₁:=ℕ. ((λx.x)⟨να.α!→α?⟩) α₁ ⟨α₁♯→α₁♭⟩) 42
    —→_{α₁:=ℕ}  (((λx.x)⟨να.α!→α?⟩) α₁ ⟨α₁♯→α₁♭⟩) 42
    ⊢→  ((λx.x)⟨α₁!→α₁?⟩ ⟨α₁♯→α₁♭⟩) 42
    ⊢↠  42

Combining (b) and (c) gives the difference that matters for O1: a
`gen`-cast value cast by `inst` allocates two names in GTSFImp
(`β₁:=★`, then `β₂:=β₁` in `β-gen`) and one in c26 (`β₁:=★`).

## Summary

    calculus  rule                      when                   lazy/eager
    --------  ------------------------  ---------------------  ----------
    GTSFImp   β-Λ                       type application       lazy
    GTSFImp   β-gen                     type application       lazy
    GTSFImp   β-reveal-∀, β-conceal-∀   type application,      lazy
                                        through a conversion
    GTSFImp   β-inst                    the cast runs          eager
    c26       να:=A binder              compiled type          lazy
                                        application L A
    c26       να:=★ from ν̅ (2720)       the cast runs          eager
    c26       (ΛX.V) α, (V⟨∀X.c⟩) α,    never: pure ⊢→         -
              (V⟨να.c⟩) α

GTSFImp allocates once per `∀` layer that an instantiation passes
through, and chains the names (`β := α`).  c26 allocates once per
instantiation site and passes the one name through the layers.


# 3. The hypothesis test

## 3.1 The O1 example in c26

Hand translation into c26, following c26 Examples 8 and 21 (no
compiler from a source language is defined in c26).  The bound name
of a coercion is written `α`; allocated names are `α₁`, `α₂` (mp) and
`β₁` (lp).

    V    =  (λy.y) ⟨να.α!→α?⟩            the value of G on both sides
    G    =  (λg.g) V
    mp   =  (λf. (λn. (να₂:=𝔹. f α₂ ⟨α₂♯→α₂♭⟩) true)
                 ((να₁:=ℕ. f α₁ ⟨α₁♯→α₁♭⟩) 3)) G
    lp   =  (λf. (λn. f (true⟨𝔹!⟩)) (f (3⟨ℕ!⟩))) (G ⟨ν̅α.α♯→α♭⟩)

mp:

       mp
    ⊢↠  (λn. (να₂:=𝔹. V α₂ ⟨α₂♯→α₂♭⟩) true)
          ((να₁:=ℕ. V α₁ ⟨α₁♯→α₁♭⟩) 3)                  β, β
    —→_{α₁:=ℕ}  (λn. …) ((V α₁ ⟨α₁♯→α₁♭⟩) 3)
    ⊢→  (λn. …) (((λy.y)⟨α₁!→α₁?⟩ ⟨α₁♯→α₁♭⟩) 3)          να
    ⊢↠  (λn. …) (3⟨α₁♯⟩⟨α₁!⟩⟨α₁?⟩⟨α₁♭⟩)             c→d, c→d, β
    ⊢↠  (λn. …) 3                                  G!G?, ♯♭
    ⊢→  (να₂:=𝔹. V α₂ ⟨α₂♯→α₂♭⟩) true
    —→_{α₂:=𝔹}  (V α₂ ⟨α₂♯→α₂♭⟩) true
    ⊢↠  true                     (inside λy.y: true⟨α₂♯⟩⟨α₂!⟩)

lp:

       lp
    ⊢↠  (λf. …) (V ⟨ν̅α.α♯→α♭⟩)                       β
    ⊢→  (λf. …) (νβ₁:=★. V β₁ ⟨β₁♯→β₁♭⟩)              ν̅
    —→_{β₁:=★}  (λf. …) (V β₁ ⟨β₁♯→β₁♭⟩)
    ⊢→  (λf. …) W,   W = (λy.y)⟨β₁!→β₁?⟩⟨β₁♯→β₁♭⟩      να
    ⊢→  (λn. W (true⟨𝔹!⟩)) (W (3⟨ℕ!⟩))
    ⊢↠  (λn. W (true⟨𝔹!⟩)) (3⟨ℕ!⟩)   (inside: 3⟨ℕ!⟩⟨β₁♯⟩⟨β₁!⟩)
    ⊢→  W (true⟨𝔹!⟩)
    ⊢↠  true⟨𝔹!⟩                     (inside: true⟨𝔹!⟩⟨β₁♯⟩⟨β₁!⟩)

Compare GTSFImp (overview Section 10, "Replay"): the mp allocates
`α₁:=ℕ`, `α₂:=𝔹`; the lp allocates `β₁:=★` and `β₂:=β₁`, and tags with
`β₂`.  The two calculi agree on the timing: the lp allocates before
the mp, and once for two mp allocations.

**Where c26 meets it.**  The simulation (c26 3844-3861) steps mp and
lets lp follow.  The lp's `ν̅` step happens while the mp argument is
the value `V`, so Catchup calls Left ν Widening, case `-⊒-`
(c26 4416-4444), which ends with rule ⊒⟨ν⟩.  c26 Example 21
(c26 2354-2397) is exactly this pair, with `x` for `y`, and its
derivation renames the lp name to the mp name with rule `split`.

The second half of O1 is the mp's later step
`V α₁ ⊢→ (λy.y)⟨α₁!→α₁?⟩`, with the relation to `W` derived by
⊒⟨ν⟩.  The gradual-guarantee sketch handles `(V′⟨να.p⟩) α` only when
the relation came from `+⊒` (c26 4992-5006); the ⊒⟨ν⟩ case is not
there.  It needs `W` (which mentions `β₁`) related to
`(λy.y)⟨α₁!→α₁?⟩`, and later to `(λy.y)⟨α₂!→α₂?⟩`.  If the mp keeps
the first result alive, both are needed at once:

    mp: (λf:∀X.X→X. (λg:ℕ→ℕ. (λn:𝔹. g 3) (f [𝔹] true)) (f [ℕ])) G
    lp: (λf:★→★.    (λg:★→★. (λn:★. g 3) (f true))     f)        G

While `f [𝔹] true` runs, the mp holds `g`, which tags at `α₁`, and runs
an instantiation that tags at `α₂`; the lp holds `W` twice, tagging at
`β₁`.  One lp name must correspond to two mp names.  The opening
message of c26 (c26 46-49) states this problem ("a type name on the
left that matches with a type name on the right might higher up in the
derivation need to match with a different type name on the right"),
and c26's tools for it are `split` (3619), `extend` (3614) and the
proposed `permute` (59-80).  Whether `split` derives the relations
above: not verified.

## 3.2 The paradox, reduced in both calculi

c26 (TODO, c26 1-12; Catchup example, c26 4623-4629).  Take
`V₀ = (λx.x)⟨(★→★)!⟩` and `s[α] = (★→★)?;(α!→α?)`.
`V₀⟨να.s[α]⟩` is a value.  Instantiating it:

       (να₁:=ℕ. (V₀⟨να.s[α]⟩) α₁ ⟨α₁♯→α₁♭⟩) 3
    —→_{α₁:=ℕ}  ((V₀⟨να.s[α]⟩) α₁ ⟨α₁♯→α₁♭⟩) 3
    ⊢→  (V₀⟨(★→★)?;(α₁!→α₁?)⟩ ⟨α₁♯→α₁♭⟩) 3              να
    ⊢→  (V₀⟨(★→★)?⟩⟨α₁!→α₁?⟩ ⟨α₁♯→α₁♭⟩) 3                ;
    ⊢→  ((λx.x)⟨α₁!→α₁?⟩ ⟨α₁♯→α₁♭⟩) 3                 G!G?
    ⊢↠  3

`V₀⟨s[α₁]⟩` takes two steps to become a value, so Catchup's ⊒⟨ν⟩ case
cannot apply its induction hypothesis.  With `V₀ = 3⟨ℕ!⟩` the value
`3⟨ℕ!⟩⟨να.s[α]⟩` blames when it is instantiated, not when it is cast.

GTSFImp.  The cast `gen X. ？(X! ↦ ？X) : ★ ∼ ∀X.X⇒X` is not
derivable: `gen` requires its source type to be other than `★`
(`Consistency.agda:297`, `A ≢ ★`), and `GenSafe` keeps projections out
of a suspended `gen` (overview Section 5).  The only cast at that type
projects first, and blames at the cast:

       3⟨(id ℕ)!⟩ ⟨ ？(gen X. (X! ↦ ？X)) ⟩
    —→  3⟨(id ℕ)!⟩ ⟨ ？(id ★ ↦ id ★) ⟩ ⟨ gen X. (X! ↦ ？X) ⟩     expand
    —→  blame                       tag-untag-bad, then blame-⟨⟩

(The overview writes the expanded projection as `？(id G)`; at
`G = ★⇒★` that is the reflexive cast `id ★ ↦ id ★`.)

## 3.3 A counterexample to Catchup as the rules stand

    lp  =  3⟨ℕ!⟩ ⟨(★→★)?⟩                       ⊢→ blame
    mp  =  3⟨ℕ!⟩ ⟨να.(★→★)?;(α!→α?)⟩            a value

Derivation, from c26's rules `⊒-` and `-⊒` (c26 3692-3710) and
reflexivity (3778):

    ⊢ 3⟨ℕ!⟩ ⊒ 3⟨ℕ!⟩ : id_★
    --------------------------------------------- ⊒-  r ≈ id_★ ⨾ t
    ⊢ 3⟨ℕ!⟩ ⊒ 3⟨ℕ!⟩⟨t⟩ : r
    --------------------------------------------- -⊒  s ⨾ q ≈ r
    ⊢ 3⟨ℕ!⟩⟨s⟩ ⊒ 3⟨ℕ!⟩⟨t⟩ : q

    t = r = να.(★→★)?;(α!→α?)  : ★ ⊒ ∀X.X→X
    s     = (★→★)?             : ★ ⊒ ★→★
    q     = να.α!→α?           : ★→★ ⊒ ∀X.X→X

`s ⨾ q` is `(★→★)?;να.(α!→α?)`, which has the endpoints of `r`, so
`s ⨾ q ≈ r` under c26's definition of `≈` (two narrowings are related
if their endpoints are equal, c26 235 and 3543-3550; c26 3452-3456
notes that both narrowings exist).  The mp is a value and the lp
blames, so no lp value catches up: Catchup fails, and so does part 1
of the gradual guarantee ("if mp returns a value then lp returns a
value").  Checked by hand against the cited rules; not
machine-checked.  With c26's proposed fix (3458-3472) the mp cast must
be `(★→★)?;να.(α!→α?)`, and the mp blames too.

## 3.4 Conclusion of the test

* O1 is present in c26 (3.1): confirmed.
* "`να.s` allocates when the coercion is applied, as `inst` does":
  wrong; `ν̅α.s` does, and `να.s` is lazy like `gen`.
* "The ⊒⟨ν⟩ paradox is O1 in simulation form": wrong.  The O1 example
  never meets the paradox (its body `α!→α?` gives a value).  The
  paradox is a projection under `να`; O1 is the timing of allocations.
  They share one rule: ⊒⟨ν⟩, introduced for O1's first half, is too
  permissive (3.3).


# 4. Rule-by-rule correspondence

Each entry gives the c26 item, the GTSFImp item, and a mark: SAME
(the two named items agree), DIFF (they differ as stated), or
ONLY-c26 / ONLY-GTSFImp (missing on the other side).

## Types

    c26 α (name, from a store) and X (bound)   GTSFImp X (one class)
      DIFF: c26 has two classes of type variable; GTSFImp has one,
      and a name is a type variable with a store entry `α := A`.
    c26 ι, ★, A→B, ∀X.B                         GTSFImp ι, ★, A⇒B, ∀X.A
      SAME: c26's and GTSFImp's type formers agree.
    c26 ground G ::= α | ι | ★→★               GTSFImp X | ι | ★⇒★ | ∀X.★
      DIFF: GTSFImp has the ground ∀X.★; c26 injects a ∀ into ★ only
      after instantiating it (by ν̅).
    c26 store Σ ::= ∅ | Σ, α:=A                GTSFImp Σ ::= ∅ | Σ, X | Σ, X:=A
      DIFF: GTSFImp's store also has entries for Λ-bound variables.

## Coercions (c26) and casts plus conversions (GTSFImp)

    c26 id_A                    GTSFImp id (A atomic), refl∼ A
      DIFF: c26's id is at any type and reduces away
      (`V⟨id_A⟩ ⊢→ V`); GTSFImp builds refl∼ A structurally.
    c26 c;d                     ONLY-c26
      GTSFImp has no sequencing; `c !` and `？ c` carry the
      composition with a tag or a projection.
    c26 c→d                     GTSFImp c ↦ d
      SAME: both are contravariant in the domain and are values.
    c26 ∀X.c                    GTSFImp ∀ᶜX. c
      SAME: both are values and allocate nothing; see β-∀ below.
    c26 να.c[α]  : A ⇒ ∀X.B     GTSFImp gen X. c : A ∼ ∀X.B
      DIFF: both are lazy (values), and both tag at the variable
      (c26 α!, α?; GTSFImp X!, ？X).  c26 allows A = ★ (the paradox)
      and the body α? (corner case, c26 3403-3441); GTSFImp requires
      A ≢ ★, B not a variable, and GenSafe for inertness.
    c26 ν̅α.c[α]  : ∀X.B ⇒ A     GTSFImp inst X. c : ∀X.A ∼ B
      DIFF: both are eager and allocate α:=★.  c26's body seals
      (α♯, α♭) and the instantiation V α is pure; GTSFImp closes the
      body at ★ (X! becomes id ★), puts the seals in the generated
      reveal A⟪α↑★⟫, and its instantiation may allocate again.
    c26 G!, G?                  GTSFImp (id G)!, ？(id G); c !, ？ c
      SAME: both are tag and projection; GTSFImp fuses a cast with
      them, and the rules ground/expand split it off.
    c26 α♯ : A ⇒ α (α:=A)       GTSFImp seal α A (a Conv↓, M ↓ c↓)
      DIFF: c26's seal is a coercion; GTSFImp's is a conversion, a
      separate syntactic class with its own term former.
    c26 α♭ : α ⇒ A              GTSFImp unseal α A (a Conv↑, M ↑ c↑)
      DIFF: as for α♯ and seal.
    ONLY-GTSFImp: bot-elim, bot-intro (∀X.X and ∀X.★), the generated
      conversions B⟪X↑R⟫, B⟪R↓X⟫, and the modes X∼X, X∼★, ★∼X, ★∼X∼★.
    ONLY-c26: duality (c26 3216-3239), `να.c[α!,α?]` dual to
      `ν̅α.c̅[α♭,α♯]`; blame labels ℓ.

## Values

    c26 λx.N, ΛX.V, κ           GTSFImp λx.N, ΛX.V, $κ
      SAME: c26's and GTSFImp's plain values agree.
    c26 V⟨c→d⟩, V⟨∀X.c⟩         GTSFImp V⟨c ↦ d⟩, V⟨∀ᶜX.c⟩
      SAME.
    c26 V⟨να.c⟩, any c          GTSFImp V⟨gen X. c⟩, c GenSafe
      DIFF: GTSFImp keeps projections out of the suspended body.
    c26 V⟨G!⟩                   GTSFImp V⟨(id G)!⟩
      SAME.
    c26 V⟨α♯⟩                   GTSFImp V ↓ seal α R
      SAME in role (a sealed value).
    ONLY-GTSFImp: V ↑ c↑ and V ↓ c↓ at ↦ and ∀ (conversion proxies).

## Reduction

    c26 κ⊕κ′, (λx.N) V          GTSFImp δ-⊕, β
      SAME.
    c26 V⟨id_A⟩ ⊢→ V            GTSFImp β-id
      SAME, except that GTSFImp's id is atomic.
    c26 V⟨c;d⟩ ⊢→ V⟨c⟩⟨d⟩       GTSFImp ground, expand
      DIFF: GTSFImp's ground and expand split a fused tag or
      projection; c26 splits a sequence.
    c26 (V⟨c→d⟩) W              GTSFImp β-⇒
      SAME.
    c26 (ΛX.V) α ⊢→ V[α]        GTSFImp β-Λ —→[α:=A] V[X:=α] ↑ B⟪α↑A⟫
      DIFF: c26's step is pure and takes a name; GTSFImp's takes any
      type, allocates, and generates the conversion.  c26's
      allocation is the separate binder rule below.
    c26 E[να:=A.V α⟨c⟩]         part of GTSFImp β-Λ, β-gen, β-reveal-∀,
        —→_{α:=A} E[V α⟨c⟩]      β-conceal-∀
      DIFF: c26 has one allocating rule; GTSFImp allocates inside each
      instantiation rule.
    c26 (V⟨∀X.c⟩) α             GTSFImp β-∀
      SAME: both push the type argument into the body, allocating
      nothing; c26's argument is a name.
    c26 (V⟨να.c⟩) α ⊢→ V⟨c[α]⟩  GTSFImp β-gen —→[α:=C]
                                  V⟨c[X:=α]⟩ ↑ B⟪α↑C⟫
      DIFF: GTSFImp allocates here and wraps a reveal; c26 reuses the
      caller's name and wraps nothing.
    c26 V⟨ν̅α.c⟩ ⊢→              GTSFImp β-inst —→[α:=★]
        να:=★.(V α⟨c[α]⟩)         ((V ⦂∀X.A [α]) ↑ A⟪α↑★⟫)⟨c[X:=★]⟩
      DIFF: both allocate α:=★ eagerly; GTSFImp's inner
      instantiation can allocate again (trace 2(b)).
    c26 V⟨G!⟩⟨G?⟩, V⟨G!⟩⟨H?⟩    GTSFImp tag-untag, tag-untag-bad
      SAME, except that c26's blame carries ℓ.
    c26 V⟨α♯⟩⟨α♭⟩ ⊢→ V          GTSFImp conceal-reveal
      SAME in role.
    c26 E[blame] —→ blame       GTSFImp blame-·₁, …, blame-⊕₂
      SAME.
    ONLY-GTSFImp: blame-bot-intro, β-reveal-⇒, β-conceal-⇒, id-reveal,
      id-conceal (c26 does these with c→d and id).

## Type precision

    c26 p : A ⊒ B, a narrowing  GTSFImp p : Φ ⊢ B ⊑ A, a derivation
      DIFF: c26's precision is itself a coercion (proof relevant,
      unique by c26 3279-3281 except for the case c26 3452-3456);
      GTSFImp's is a derivation, unique (`⊑-unique`).
    c26 id_X, ∀X.p              GTSFImp X⊑Y, ∀⊑∀
      SAME in role; c26 pairs a variable with itself.
    c26 να.p : B ⊒ ∀X.A         GTSFImp ∀⊑ : ∀X.A ⊑ B (X⊑★)
      SAME in role; GTSFImp requires A not a variable.
    c26 α!, α? inside να        GTSFImp X⊑★
      SAME in role.
    c26 ι?, (★→★)?;g            GTSFImp ι⊑★, ⇒⊑★
      SAME in role.
    c26 s;α♯ : A ⊒ α (α:=A)     ONLY-c26
      A precision between a type and a name via its binding.  GTSFImp
      handles names in the logical relation (codes), not in ⊑.
    ONLY-GTSFImp: ∀★⊑★, ∀⊑★ (X dead), bot-elim, bot⊑★.
    c26 composition s ⨾ t and ≈ (equal endpoints)  ONLY-c26
      GTSFImp has ⊑-trans but no side condition built from it.

## Contexts for term precision

    c26 γ ::= α:=p | α:=A | α:=☆ | X | x:p
    GTSFImp Φ ::= X⊑Y | X⊑★ | X dead, and γ ::= x : A ⊑ A′
      DIFF: c26's γ relates names by identity (α:=p: the name α on
      both sides, its bindings related by p; α:=A: mp only; α:=☆: lp
      only, bound to ★).  GTSFImp's term precision has no names; the
      worlds of the logical relation pair them by `partner`.
    c26 split, extend (3614-3622), permute (59-80)   ONLY-c26
      They rename the correspondence between lp and mp names.  In the
      logical relation this is a choice of partner when a name is
      allocated (`Arrive`, overview Section 10).

## Term precision

    c26 x⊒x, λ⊒λ, ·⊒·, κ⊒κ, ⊕⊒⊕   GTSFImp x⊑x, ƛ⊑ƛ, ·⊑·, κ⊑κ, ⊕⊑⊕
      SAME: congruences in both.
    c26 Λ⊒Λ                     GTSFImp Λ⊑Λ
      SAME.
    c26 ⊒Λ (mp Λ alone)         GTSFImp Λ⊑ (mp Λ alone, at ∀⊑)
      SAME in role; c26 extends γ with α:=★ by the "smart comma".
    c26 ⊒⟨ν⟩ (mp να value)      ONLY-c26
      GTSFImp relates a gen-cast value through ⟨⟩⊑⟨⟩ and the cast
      lemma, and the ∀⊑ clause of 𝒱.
    c26 ⊒—→ (3657-3660)         ONLY-c26
    c26 α⊒α                     GTSFImp •⊑•
      SAME in role; c26's argument is a name in γ.
    c26 ⊒α (mp applies alone)   GTSFImp •⊑ (mp applies alone)
      SAME in role.
    c26 ν⊒ν, ⊒ν                 ONLY-c26 (GTSFImp has no ν binder)
    c26 ⊒blame                  ONLY-c26
    c26 -⊒, +⊒ (lp cast alone)  GTSFImp ⊑⟨⟩, only ？(id ★ ↦ id ★)
      DIFF: c26 allows any lp narrowing or widening alone.
    c26 ⊒-, ⊒+ (mp cast alone)  ONLY-c26
    c26 derived -⊒- (3750-3758) GTSFImp ⟨⟩⊑⟨⟩
      DIFF: c26 requires the square s ⨾ q ≈ p ⨾ t; GTSFImp requires
      only related types, and eager casts.

## The guarantee

    c26 simulation (3844-3861, 4758-5054) and Catchup (4572-4653)
    GTSFImp dgg (four parts), by a logical relation (overview §9-10)
      DIFF: c26 proves "mp steps, lp follows"; GTSFImp proves all
      four parts at the source level, through
      `elaboration-preserves-precision`.  c26 states its result for
      cast-calculus terms only.


# 5. Feasibility of porting the logical relation

## Carries over in design (re-proved for c26 terms)

* **Directions, stages, the guard `G`.**  Independent of the cast
  language.  The guard's argument must be rechecked for the mp-only
  steps of c26 (a projection, a `;` split, an unseal); not verified.
* **Worlds with a many-to-one partner map.**  Needed: in 3.1 both `α₁`
  and `α₂` have partner `β₁`.  c26's `α:=p`, `α:=A`, `α:=☆` translate
  to a paired name, an mp name with partner `(none, e)`, and an
  unpaired lp name.  Choosing partners in `Arrive` replaces `split`,
  `extend` and `permute` (inference).
* **The expression relation and `Arrive`.**  Store changes `χ` become
  c26's `—→_{α:=A}`; counted steps and the blame clauses carry over.
* **The route** fundamental lemma, then `closedℰ`, then adequacy.

## Probably not needed: replay

GTSFImp needs replay because the lp's instantiation inside a cast,
`V ⦂∀X.(X⇒X) [β₁]`, allocates (`β₂:=β₁`), and a `∀⊑∀` clause re-runs it
from a world of its choosing (overview Section 10, "An attempted
proof").  In c26 the matching run is `V β₁ ⊢→ (λy.y)⟨β₁!→β₁?⟩` (3.1),
which allocates nothing, so a re-run from any world arrives at the
program's own `W`.  A `∀` clause in a port would quantify over names
already in the world (as in New, Jamner and Ahmed) and relate `Vl α`
to `Vr β`.  Caveat, not verified: a coercion body `c[α]` that starts
with `ν̅` would make `V⟨να.c⟩ α` allocate; whether compiled casts
contain one is not checked.

## Must be reworked

* **The cast lemma.**  New case table over c26's coercions
  (`id`, `;`, `→`, `∀X`, `να`, `ν̅`, `G!`, `G?`, `α♯`, `α♭`): `ν̅` against
  `ν̅` (as `caseInstInst`), `να` against `να` (as `caseGenGen`), lp `ν̅`
  against mp `∀X`/`να` (as case 6, O1, without replay), `;` against
  anything.  The `bot` rows go away; `;` rows are new.
* **One-sided cast lemmas.**  c26's `-⊒`, `+⊒` (lp alone) and `⊒-`,
  `⊒+` (mp alone) take any narrowing or widening, where GTSFImp has
  `castLemmaL` and a `castLemmaR` for one cast only.
* **The conversion lemmas.**  c26's seals are coercions, so `RevC` and
  `conC` become the `α♯`, `α♭` rows of the cast lemma.  c26's `B[α♯]`
  also walks the whole type and leaves proxies such as `id_ℕ→α♭`, so an
  oracle-like closure is likely still needed (not verified).
* **Codes.**  The layers `lseal`, `rseal`, `rtag` describe `⟨α♯⟩` and
  `⟨α!⟩` on values in c26 too: in 3.1 the lp has `3⟨ℕ!⟩⟨β₁♯⟩⟨β₁!⟩`, the
  shape of GTSFImp's "after a right gen" entry.  Multi-layer left codes
  remain, since c26 also chains names (`β:=α`, c26 Example 19, 2254).
  The `∀★` and `∀⊑★` clauses go away.
* **The fundamental lemma.**  One compatibility lemma per c26 rule:
  new ones for `⊒⟨ν⟩`, `ν⊒ν`, `⊒ν`, `⊒—→`, `⊒blame`, the four
  one-sided cast rules, and the square side conditions.

## Must be fixed in c26 first

The pair in 3.3 is related by c26's term narrowing and violates the
guarantee, so no fundamental lemma can hold for the rules as they
stand.  Adopting c26's fix (3458-3472, `να` only from a ground type),
the counterpart of GTSFImp's `A ≢ ★` on `gen`, removes that pair.  A
logical relation does not need `V⟨s[α]⟩` to be a value (a `∀` clause
relates the instantiation as an expression, which may step or blame),
so after the fix the Catchup form of the paradox does not arise in a
port.

## c26 features with no GTSFImp counterpart

`να:=A.N` binders and name-only type application `V α`; sequencing
`c;d`; precision between a type and a name (`s;α♯`); duality of
narrowing and widening; names shared by identity across the two sides
(`α:=p`); blame labels.


# 6. What was checked

* Read: c26 lines 1-720 and 2380-5340 (syntax, coercions, typing,
  reduction, narrowing, term narrowing, the simulation lemmas, the
  gradual-guarantee sketch, Examples 8, 19, 20, 21); the overview,
  Sections 1-10; `logrel-dgg.md` Section 7 (O1, Design (W)); the
  `inst` and `gen` constructors in `Consistency.agda` (285-299).
* The c26 traces in Sections 2, 3.1 and 3.2 and the derivation in 3.3
  were done by hand from the cited rules; not machine-checked.
* The GTSFImp traces in Section 2 are the overview's, which Agda
  checks (`genExample-rules`, `instExample-rules`).  The GTSFImp side
  of O1 is from the overview (originally `TimingProbe.agda`, now
  deleted).
* Not verified: whether `split` derives the relations of 3.1; whether
  replay is unneeded for every compiled cast; whether the guard and an
  oracle carry over.
