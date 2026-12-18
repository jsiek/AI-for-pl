module proof.LR.F3Rows where

-- File Charter:
--   * `F3Rows`: the rows of the cast induction that have no Step 2
--     proof yet (notes/step2-design.md, Finding F3, open; option Q,
--     notes/step2-q-check.md).  They are premises of `castLemma`, of
--     the fundamental lemma and of the dynamic gradual guarantee, not
--     postulates.  What remains is option Q's one link row
--     `LinkRows.GenLinkVal`: a left `gen` into a target whose binder
--     is linked (`∀⊑ᴸ`), against a right value cast.

open import proof.LR.LinkRows using (GenLinkVal)

record F3Rows : Set₁ where
  field
    genLinkVal : GenLinkVal
