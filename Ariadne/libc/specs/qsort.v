(* Ariadne: qsort on an array of pointers (libc/ariadne/qsort.c, Ariadne's
   own, verified; owner's decisions 2026-11-28).  Memory safety and leak
   freedom only: the array ends up holding some rearrangement of its
   pointers, which is enough for the caller to free what they point to;
   that it is sorted is not claimed.

   What the comparator may read of an element x is its footprint E x: a
   list of cells (address, type, contents), held at the readable share
   she (for huffman: [] for NULL, [(x, node)] for a node; for a string,
   its characters).  The comparator is called with pointers to two cells
   of the array (C11 7.22.5p2), readable at shc, holding elements x and
   y, and with their footprints,
   and gives everything back unchanged; ok is what it may assume of an
   element.  (VST 2.17's funspecs cannot take an mpred as a parameter,
   hence footprints rather than an arbitrary predicate.) *)
Require Import VST.floyd.library.   (* mem_mgr, for the buffer's malloc *)
Require Import VST.msl.iter_sepcon.

Definition qsort_cell : Type := (val * {t : type & reptype t})%type.

Definition qsort_elem (she : share) (E : val -> list qsort_cell) (x : val)
  : mpred :=
  iter_sepcon (fun c : qsort_cell =>
                 data_at she (projT1 (snd c)) (projT2 (snd c)) (fst c)) (E x).

Definition qsort_cmp_spec (she : share) (E : val -> list qsort_cell)
    (ok : val -> Prop) : funspec :=
  WITH shc : share, p : val, q : val, x : val, y : val
  PRE [ tptr tvoid, tptr tvoid ]
    PROP (readable_share shc; ok x; ok y)
    PARAMS (p; q)
    SEP (data_at shc (tptr tvoid) x p; data_at shc (tptr tvoid) y q;
         qsort_elem she E x; qsort_elem she E y)
  POST [ tint ] EX r : int,
    PROP () RETURN (Vint r)
    SEP (data_at shc (tptr tvoid) x p; data_at shc (tptr tvoid) y q;
         qsort_elem she E x; qsort_elem she E y).

Definition qsort_spec :=
 DECLARE _qsort
 WITH sh : share, base : val, l : list val, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val, gv : globals
 PRE [ tptr tvoid, size_t, size_t,
       tptr (Tfunction (tptr tvoid :: tptr tvoid :: nil) tint cc_default) ]
   PROP (writable_share sh; readable_share she; Forall ok l;
         Forall is_pointer_or_null l)
   PARAMS (base; Vptrofs (Ptrofs.repr (Zlength l));
           Vptrofs (Ptrofs.repr (sizeof (tptr tvoid))); cmp)
   GLOBALS (gv)
   SEP (mem_mgr gv; func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l base;
        iter_sepcon (qsort_elem she E) l)
 POST [ tvoid ] EX l' : list val,
   PROP (Permutation l l')
   RETURN ()
   SEP (mem_mgr gv; func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l' base;
        iter_sepcon (qsort_elem she E) l).
