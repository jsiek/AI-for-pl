(* Representation predicates and funspecs for huffman_full.c *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman.
Require Import VST.msl.iter_sepcon.
Local Open Scope logic.

Definition t_node := Tstruct _huffman_node_tag noattr.
Definition t_code := Tstruct _huffman_code_tag noattr.
Definition t_cache := Tstruct _buf_cache_tag noattr.
Definition t_enc := tarray (tptr t_code) 256.
Definition t_sf := tarray (tptr t_node) 256.

(* All the global variables (string literals, stdin/stdout/stderr). *)
Definition globs (gv : globals) : mpred := globvars2pred gv (prog_vars prog).
Arguments globs : simpl never.

(* A stream: owned (FILE_handle) or one of the standard streams. *)
Definition fh (own : bool) (f : val) : mpred := if own then FILE_handle f else emp.
Definition fok (gv : globals) (own : bool) (f : val) : Prop := own = false -> std_stream gv f.

(* String literals and the stream cells, as cstrings / pointer cells. *)
Definition lit_bytes (v : globvar type) : list byte :=
  map init_data2byte (sublist 0 (Zlength (gvar_init v) - 1) (gvar_init v)).
Definition lit (gv : globals) (i : ident) (v : globvar type) : mpred :=
  cstring Ers (lit_bytes v) (gv i).
Definition FILEt := Tstruct __IO_FILE noattr.
Definition stdin_cell (gv : globals) : mpred :=
  data_at Ers (tptr FILEt) (gv ___stdin_FILE) (gv _stdin).
Definition stdout_cell (gv : globals) : mpred :=
  data_at Ers (tptr FILEt) (gv ___stdout_FILE) (gv _stdout).
Definition stderr_cell (gv : globals) : mpred :=
  data_at Ers (tptr FILEt) (gv ___stderr_FILE) (gv _stderr).

(* What the out-of-memory path of xmalloc/xrealloc reads: the message and
   the stderr cell (both read-only; given back unchanged). *)
Definition oom (gv : globals) : mpred :=
  lit gv ___stringlit_1 v___stringlit_1 * stderr_cell gv.

(* ---------- Huffman trees, with parent pointers ---------- *)

Inductive htree := HNil | HLeaf (s : Z) | HNode (l r : htree).

Fixpoint tree_rep (t : htree) (par p : val) : mpred :=
  match t with
  | HNil => !! (p = nullval) && emp
  | HLeaf s => EX c : int64,
      !! (0 <= s <= Byte.max_unsigned /\ is_pointer_or_null par) &&
      (malloc_token Ews t_node p *
       data_at Ews t_node (Vint (Int.repr 1), (Vlong c, (par, (nullval, (nullval, Vint (Int.repr s)))))) p)
  | HNode l r => EX c : int64, EX sym : val, EX pl : val, EX pr : val,
      !! (is_pointer_or_null par) &&
      malloc_token Ews t_node p *
      data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (par, (pl, (pr, sym))))) p *
      tree_rep l p pl * tree_rep r p pr
  end.

Fixpoint leaves (t : htree) : list Z :=
  match t with HNil => [] | HLeaf s => [s] | HNode l r => leaves l ++ leaves r end.

Fixpoint height (t : htree) : Z :=
  match t with HNode l r => 1 + Z.max (height l) (height r) | _ => 0 end.

(* A path from a subtree up to the root: one frame per ancestor. *)
Record frame := mkFrame {
  f_dir : bool;    (* true: the hole is the one child *)
  f_q : val;       (* the ancestor node *)
  f_qpar : val;    (* its parent *)
  f_c : int64;     (* its count *)
  f_sym : val;     (* its (unused) symbol field *)
  f_sib : htree;   (* the other child *)
  f_sibp : val }.

Definition frame_rep (f : frame) (child : val) : mpred :=
  !! (is_pointer_or_null (f_qpar f)) &&
  malloc_token Ews t_node (f_q f) *
  data_at Ews t_node (Vint (Int.repr 0), (Vlong (f_c f), (f_qpar f,
     (if f_dir f then f_sibp f else child, (if f_dir f then child else f_sibp f, f_sym f)))))
     (f_q f) *
  tree_rep (f_sib f) (f_q f) (f_sibp f).

Fixpoint seg (cs : list frame) (h : val) : mpred :=
  match cs with [] => emp | f :: cs' => frame_rep f h * seg cs' (f_q f) end.

Definition parent_of (cs : list frame) : val :=
  match cs with [] => nullval | f :: _ => f_q f end.

Fixpoint ctx_ok (cs : list frame) : Prop :=
  match cs with [] => True | f :: cs' => f_qpar f = parent_of cs' /\ ctx_ok cs' end.

Fixpoint plug (cs : list frame) (t : htree) : htree :=
  match cs with
  | [] => t
  | f :: cs' => plug cs' (if f_dir f then HNode (f_sib f) t else HNode t (f_sib f))
  end.

Fixpoint top (cs : list frame) (h : val) : val :=
  match cs with [] => h | f :: cs' => top cs' (f_q f) end.

(* ---------- codes and the encoder ---------- *)

Definition MAXBITS : Z := 256.
Definition TABLEMAX : Z := 8 + 256 * (2 + 32).

Definition numbytes (nb : Z) : Z := nb / 8 + (if Z.eq_dec (nb mod 8) 0 then 0 else 1).

Definition bits_rep (nb : Z) (bits : val) (bl : list byte) : mpred :=
  if eq_dec bits nullval then !! (nb = 0) && emp
  else malloc_token Ews (tarray tuchar (numbytes nb)) bits *
       data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte bl) bits.

Definition code_rep (q : val) : mpred :=
  EX nb : Z, EX bits : val, EX bl : list byte,
  !! (0 <= nb <= MAXBITS /\ Zlength bl = numbytes nb /\ is_pointer_or_null bits) &&
  (malloc_token Ews t_code q *
   data_at Ews t_code (Vlong (Int64.repr nb), bits) q *
   bits_rep nb bits bl).

Definition code_or_null (q : val) : mpred :=
  if eq_dec q nullval then emp else code_rep q.

Definition enc_rep (pSE : val) (codes : list val) : mpred :=
  !! (Zlength codes = 256) &&
  (malloc_token Ews t_enc pSE * data_at Ews t_enc codes pSE *
   iter_sepcon code_or_null codes).

(* ---------- the symbol-frequency array ---------- *)

Definition idx256 : list Z := map Z.of_nat (seq 0 256).

Definition leaf_or_null (i : Z) (p : val) : mpred :=
  if eq_dec p nullval then emp else tree_rep (HLeaf i) nullval p.

Fixpoint sf_from (i : Z) (l : list val) : mpred :=
  match l with [] => emp | p :: l' => leaf_or_null i p * sf_from (i + 1) l' end.

Definition sf_rep (l : list val) : mpred := sf_from 0 l.

(* ---------- the output cache ---------- *)

Definition out_rep (out : val) (ob : list byte) : mpred :=
  if eq_dec out nullval then !! (ob = []) && emp
  else malloc_token Ews (tarray tuchar (Zlength ob)) out *
       data_at Ews (tarray tuchar (Zlength ob)) (map Vubyte ob) out.

Definition cache_rep (shc : share) (pc : val) (len : Z) (sho : share) (pbo pbol : val)
    (cb ob : list byte) : mpred :=
  EX cache : val, EX out : val,
  !! (Zlength cb <= len /\ isptr cache /\ is_pointer_or_null out) &&
  (data_at shc t_cache (cache, (Vint (Int.repr len), (Vint (Int.repr (Zlength cb)), (pbo, pbol)))) pc *
   malloc_token Ews (tarray tuchar len) cache *
   data_at Ews (tarray tuchar len) (map Vubyte cb ++ Zrepeat Vundef (len - Zlength cb)) cache *
   data_at sho (tptr tuchar) out pbo *
   data_at sho tuint (Vint (Int.repr (Zlength ob))) pbol *
   out_rep out ob).

(* ---------- the comparator's footprints ---------- *)

Definition E_ok (E : val -> list qsort_cell) (x : val) : Prop :=
  (x = nullval /\ E x = []) \/
  (exists v : reptype t_node, exists c : int64,
      E x = [(x, existT (fun t => reptype t) t_node v)] /\ fst (snd v) = Vlong c).

(* ================= funspecs ================= *)

Definition xrealloc_spec :=
 DECLARE _xrealloc
 WITH p : val, n : Z, m : Z, old : list val, gv : globals
 PRE [ tptr tvoid, size_t ]
   PROP (0 < m <= Ptrofs.max_unsigned; p = nullval -> n = 0 /\ old = [])
   PARAMS (p; Vptrofs (Ptrofs.repr m)) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv;
        if eq_dec p nullval then emp
        else malloc_token Ews (tarray tuchar n) p * data_at Ews (tarray tuchar n) old p)
 POST [ tptr tvoid ] EX q : val,
   PROP () RETURN (q)
   SEP (mem_mgr gv; oom gv; malloc_token Ews (tarray tuchar m) q;
        data_at Ews (tarray tuchar m)
          (sublist 0 (Z.min n m) old ++ Zrepeat Vundef (m - Z.min n m)) q).

Definition xmalloc_spec :=
 DECLARE _xmalloc
 WITH t : type, gv : globals
 PRE [ size_t ]
   PROP (0 <= sizeof t <= Ptrofs.max_unsigned;
         complete_legal_cosu_type t = true;
         natural_aligned natural_alignment t = true)
   PARAMS (Vptrofs (Ptrofs.repr (sizeof t))) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv)
 POST [ tptr tvoid ] EX p : val,
   PROP () RETURN (p)
   SEP (mem_mgr gv; oom gv; malloc_token Ews t p; data_at_ Ews t p).

Definition put_u32_spec :=
 DECLARE _put_u32
 WITH sh : share, b : val, x : int
 PRE [ tptr tuchar, tuint ]
   PROP (writable_share sh)
   PARAMS (b; Vint x)
   SEP (data_at_ sh (tarray tuchar 4) b)
 POST [ tvoid ] EX bl : list byte,
   PROP (Zlength bl = 4) RETURN ()
   SEP (data_at sh (tarray tuchar 4) (map Vubyte bl) b).

Definition get_u32_spec :=
 DECLARE _get_u32
 WITH sh : share, b : val, bl : list byte
 PRE [ tptr tuchar ]
   PROP (readable_share sh; Zlength bl = 4)
   PARAMS (b)
   SEP (data_at sh (tarray tuchar 4) (map Vubyte bl) b)
 POST [ tuint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (data_at sh (tarray tuchar 4) (map Vubyte bl) b).

Definition numbytes_from_numbits_spec :=
 DECLARE _numbytes_from_numbits
 WITH nb : Z
 PRE [ tulong ]
   PROP (0 <= nb <= Int64.max_unsigned)
   PARAMS (Vlong (Int64.repr nb))
   SEP ()
 POST [ tulong ]
   PROP () RETURN (Vlong (Int64.repr (numbytes nb))) SEP ().

Definition get_bit_spec :=
 DECLARE _get_bit
 WITH sh : share, p : val, bl : list byte, i : Z
 PRE [ tptr tuchar, tulong ]
   PROP (readable_share sh; 0 <= i <= Int64.max_unsigned; i / 8 < Zlength bl)
   PARAMS (p; Vlong (Int64.repr i))
   SEP (data_at sh (tarray tuchar (Zlength bl)) (map Vubyte bl) p)
 POST [ tuchar ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (data_at sh (tarray tuchar (Zlength bl)) (map Vubyte bl) p).

Definition reverse_bits_spec :=
 DECLARE _reverse_bits
 WITH p : val, nb : Z, bl : list byte, gv : globals
 PRE [ tptr tuchar, tulong ]
   PROP (0 < nb <= MAXBITS; Zlength bl = numbytes nb)
   PARAMS (p; Vlong (Int64.repr nb)) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv;
        data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte bl) p)
 POST [ tvoid ] EX bl' : list byte,
   PROP (Zlength bl' = numbytes nb) RETURN ()
   SEP (mem_mgr gv; oom gv;
        data_at Ews (tarray tuchar (numbytes nb)) (map Vubyte bl') p).

Definition new_code_spec :=
 DECLARE _new_code
 WITH cs : list frame, h : val, s : Z, gv : globals
 PRE [ tptr t_node ]
   PROP (ctx_ok cs; Zlength cs <= MAXBITS)
   PARAMS (h) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; seg cs h; tree_rep (HLeaf s) (parent_of cs) h)
 POST [ tptr t_code ] EX q : val,
   PROP () RETURN (q)
   SEP (mem_mgr gv; oom gv; seg cs h; tree_rep (HLeaf s) (parent_of cs) h;
        code_rep q).

Definition new_leaf_node_spec :=
 DECLARE _new_leaf_node
 WITH s : Z, gv : globals
 PRE [ tuchar ]
   PROP (0 <= s <= Byte.max_unsigned)
   PARAMS (Vint (Int.repr s)) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv)
 POST [ tptr t_node ] EX p : val,
   PROP () RETURN (p)
   SEP (mem_mgr gv; oom gv; tree_rep (HLeaf s) nullval p).

Definition new_nonleaf_node_spec :=
 DECLARE _new_nonleaf_node
 WITH c : int64, z : val, o : val, gv : globals
 PRE [ tulong, tptr t_node, tptr t_node ]
   PROP (is_pointer_or_null z; is_pointer_or_null o)
   PARAMS (Vlong c; z; o) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv)
 POST [ tptr t_node ] EX p : val,
   PROP () RETURN (p)
   SEP (mem_mgr gv; oom gv; malloc_token Ews t_node p;
        data_at Ews t_node (Vint (Int.repr 0), (Vlong c, (nullval, (z, (o, Vundef))))) p).

Definition free_huffman_tree_spec :=
 DECLARE _free_huffman_tree
 WITH t : htree, par : val, p : val, gv : globals
 PRE [ tptr t_node ]
   PROP () PARAMS (p) GLOBALS (gv)
   SEP (mem_mgr gv; tree_rep t par p)
 POST [ tvoid ]
   PROP () RETURN () SEP (mem_mgr gv).

Definition free_code_spec :=
 DECLARE _free_code
 WITH q : val, gv : globals
 PRE [ tptr t_code ]
   PROP () PARAMS (q) GLOBALS (gv)
   SEP (mem_mgr gv; code_rep q)
 POST [ tvoid ]
   PROP () RETURN () SEP (mem_mgr gv).

Definition free_encoder_spec :=
 DECLARE _free_encoder
 WITH pSE : val, codes : list val, gv : globals
 PRE [ tptr t_enc ]
   PROP () PARAMS (pSE) GLOBALS (gv)
   SEP (mem_mgr gv; enc_rep pSE codes)
 POST [ tvoid ]
   PROP () RETURN () SEP (mem_mgr gv).

Definition init_frequencies_spec :=
 DECLARE _init_frequencies
 WITH sh : share, p : val
 PRE [ tptr (tptr t_node) ]
   PROP (writable_share sh) PARAMS (p)
   SEP (data_at_ sh t_sf p)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at sh t_sf (Zrepeat nullval 256) p).

Definition init_cache_spec :=
 DECLARE _init_cache
 WITH shc : share, pc : val, size : Z, sho : share, pbo : val, pbol : val, gv : globals
 PRE [ tptr t_cache, tuint, tptr (tptr tuchar), tptr tuint ]
   PROP (writable_share shc; writable_share sho; 0 < size <= Int.max_unsigned)
   PARAMS (pc; Vint (Int.repr size); pbo; pbol) GLOBALS (gv)
   SEP (mem_mgr gv; data_at_ shc t_cache pc;
        data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol)
 POST [ tint ] EX cache : val,
   PROP ()
   RETURN (Vint (Int.repr (if eq_dec cache nullval then 1 else 0)))
   SEP (mem_mgr gv;
        data_at shc t_cache (cache, (Vint (Int.repr size), (Vint (Int.repr 0), (pbo, pbol)))) pc;
        data_at sho (tptr tuchar) nullval pbo;
        data_at sho tuint (Vint (Int.repr 0)) pbol;
        if eq_dec cache nullval then emp
        else malloc_token Ews (tarray tuchar size) cache *
             data_at_ Ews (tarray tuchar size) cache).

Definition free_cache_spec :=
 DECLARE _free_cache
 WITH shc : share, pc : val, cache : val, len : Z,
      rest : (val * (val * val))%type, gv : globals
 PRE [ tptr t_cache ]
   PROP (writable_share shc) PARAMS (pc) GLOBALS (gv)
   SEP (mem_mgr gv;
        data_at shc t_cache (cache, (Vint (Int.repr len), rest)) pc;
        if eq_dec cache nullval then emp
        else malloc_token Ews (tarray tuchar len) cache *
             data_at_ Ews (tarray tuchar len) cache)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (mem_mgr gv; data_at shc t_cache (nullval, (Vint (Int.repr len), rest)) pc).

Definition flush_cache_spec :=
 DECLARE _flush_cache
 WITH shc : share, pc : val, len : Z, sho : share, pbo : val, pbol : val,
      cb : list byte, ob : list byte, gv : globals
 PRE [ tptr t_cache ]
   PROP (writable_share shc; writable_share sho; 0 < len <= Int.max_unsigned;
         Zlength ob + Zlength cb <= Int.max_unsigned)
   PARAMS (pc) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob)
 POST [ tint ]
   PROP () RETURN (Vint (Int.repr 0))
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol [] (ob ++ cb)).

Definition write_cache_spec :=
 DECLARE _write_cache
 WITH shc : share, pc : val, len : Z, sho : share, pbo : val, pbol : val,
      cb : list byte, ob : list byte, shw : share, tw : val, wb : list byte,
      gv : globals
 PRE [ tptr t_cache, tptr tvoid, tuint ]
   PROP (writable_share shc; writable_share sho; readable_share shw;
         0 < len <= Int.max_unsigned; 0 < Zlength wb;
         Zlength ob + Zlength cb + Zlength wb <= Int.max_unsigned)
   PARAMS (pc; tw; Vint (Int.repr (Zlength wb))) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
        data_at shw (tarray tuchar (Zlength wb)) (map Vubyte wb) tw)
 POST [ tint ] EX cb' : list byte, EX ob' : list byte,
   PROP (ob' ++ cb' = ob ++ cb ++ wb)
   RETURN (Vint (Int.repr 0))
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb' ob';
        data_at shw (tarray tuchar (Zlength wb)) (map Vubyte wb) tw).

Definition get_symbol_frequencies_spec :=
 DECLARE _get_symbol_frequencies
 WITH sh : share, p : val, own : bool, f : val, gv : globals
 PRE [ tptr (tptr t_node), FILEp ]
   PROP (writable_share sh; fok gv own f)
   PARAMS (p; f) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; data_at_ sh t_sf p; fh own f)
 POST [ tuint ] EX l : list val, EX tc : int,
   PROP (Zlength l = 256) RETURN (Vint tc)
   SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l; fh own f).

Definition get_symbol_frequencies_from_memory_spec :=
 DECLARE _get_symbol_frequencies_from_memory
 WITH sh : share, p : val, shb : share, buf : val, bl : list byte, gv : globals
 PRE [ tptr (tptr t_node), tptr tuchar, tuint ]
   PROP (writable_share sh; readable_share shb; Zlength bl <= Int.max_unsigned)
   PARAMS (p; buf; Vint (Int.repr (Zlength bl))) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; data_at_ sh t_sf p;
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf)
 POST [ tuint ] EX l : list val,
   PROP (Zlength l = 256; Forall (fun b => Znth (Byte.unsigned b) l <> nullval) bl)
   RETURN (Vint (Int.repr (Zlength bl)))
   SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l;
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf).

Definition SFComp_spec :=
 DECLARE _SFComp
 WITH she : share, E : val -> list qsort_cell, shc : share,
      p : val, q : val, x : val, y : val
 PRE [ tptr tvoid, tptr tvoid ]
   PROP (readable_share she; readable_share shc; E_ok E x; E_ok E y)
   PARAMS (p; q)
   SEP (data_at shc (tptr tvoid) x p; data_at shc (tptr tvoid) y q;
        qsort_elem she E x; qsort_elem she E y)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (data_at shc (tptr tvoid) x p; data_at shc (tptr tvoid) y q;
        qsort_elem she E x; qsort_elem she E y).

Definition build_symbol_encoder_spec :=
 DECLARE _build_symbol_encoder
 WITH cs : list frame, t : htree, h : val, pSE : val, codes : list val, gv : globals
 PRE [ tptr t_node, tptr t_enc ]
   PROP (ctx_ok cs; Zlength cs + height t <= MAXBITS; NoDup (leaves t);
         Forall (fun s => Znth s codes = nullval) (leaves t); Zlength codes = 256)
   PARAMS (h; pSE) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; seg cs h; tree_rep t (parent_of cs) h;
        data_at Ews t_enc codes pSE; iter_sepcon code_or_null codes)
 POST [ tvoid ] EX codes' : list val,
   PROP (Zlength codes' = 256;
         forall s, 0 <= s < 256 -> ~ In s (leaves t) -> Znth s codes' = Znth s codes;
         Forall (fun s => Znth s codes' <> nullval) (leaves t))
   RETURN ()
   SEP (mem_mgr gv; oom gv; seg cs h; tree_rep t (parent_of cs) h;
        data_at Ews t_enc codes' pSE; iter_sepcon code_or_null codes').

Definition calculate_huffman_codes_spec :=
 DECLARE _calculate_huffman_codes
 WITH sh : share, p : val, l : list val, gv : globals
 PRE [ tptr (tptr t_node) ]
   PROP (writable_share sh; Zlength l = 256)
   PARAMS (p) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; data_at sh t_sf l p; sf_rep l)
 POST [ tptr t_enc ] EX pSE : val, EX codes : list val, EX l' : list val, EX t : htree,
   PROP (Zlength l' = 256;
         forall s, 0 <= s < 256 -> Znth s l <> nullval -> Znth s codes <> nullval)
   RETURN (pSE)
   SEP (mem_mgr gv; oom gv; data_at sh t_sf l' p; tree_rep t nullval (Znth 0 l');
        enc_rep pSE codes).

Definition write_code_table_spec :=
 DECLARE _write_code_table
 WITH own : bool, f : val, pSE : val, codes : list val, sc : int, gv : globals
 PRE [ FILEp, tptr t_enc, tuint ]
   PROP (fok gv own f)
   PARAMS (f; pSE; Vint sc) GLOBALS (gv)
   SEP (fh own f; enc_rep pSE codes)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (fh own f; enc_rep pSE codes).

Definition write_code_table_to_memory_spec :=
 DECLARE _write_code_table_to_memory
 WITH shc : share, pc : val, len : Z, sho : share, pbo : val, pbol : val,
      cb : list byte, ob : list byte, pSE : val, codes : list val, sc : int,
      gv : globals
 PRE [ tptr t_cache, tptr t_enc, tuint ]
   PROP (writable_share shc; writable_share sho; 0 < len <= Int.max_unsigned;
         Zlength ob + Zlength cb + TABLEMAX <= Int.max_unsigned)
   PARAMS (pc; pSE; Vint sc) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
        enc_rep pSE codes)
 POST [ tint ] EX cb' : list byte, EX ob' : list byte,
   PROP (Zlength ob + Zlength cb + 8 <= Zlength ob' + Zlength cb';
         Zlength ob' + Zlength cb' <= Zlength ob + Zlength cb + TABLEMAX)
   RETURN (Vint (Int.repr 0))
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb' ob';
        enc_rep pSE codes).

Definition read_code_table_spec :=
 DECLARE _read_code_table
 WITH own : bool, f : val, shr : share, ro : val, dbo : val, gv : globals
 PRE [ FILEp, tptr (tptr t_node), tptr tuint ]
   PROP (fok gv own f; writable_share shr)
   PARAMS (f; ro; dbo) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; fh own f;
        data_at shr (tptr t_node) nullval ro; data_at shr tuint (Vint Int.zero) dbo)
 POST [ tbool ] EX b : bool, EX root : val, EX t : htree, EX dc : int,
   PROP (b = true -> root = nullval -> dc = Int.zero;
         b = false -> root = nullval /\ dc = Int.zero /\ t = HNil)
   RETURN (Val.of_bool b)
   SEP (mem_mgr gv; oom gv; fh own f;
        data_at shr (tptr t_node) root ro; data_at shr tuint (Vint dc) dbo;
        tree_rep t nullval root).

Definition memread_spec :=
 DECLARE _memread
 WITH shb : share, buf : val, bl : list byte, tl : list val, shi : share, pi : val,
      idx : Z, sho : share, bo : val, n : Z
 PRE [ tptr tuchar, tuint, tptr tuint, tptr tvoid, tuint ]
   PROP (readable_share shb; writable_share shi; writable_share sho;
         0 <= idx <= Zlength bl; Zlength bl <= Int.max_unsigned;
         0 < Zlength bl + Zlength tl; 0 < n <= Int.max_unsigned)
   PARAMS (buf; Vint (Int.repr (Zlength bl)); pi; bo; Vint (Int.repr n))
   SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        data_at shi tuint (Vint (Int.repr idx)) pi;
        data_at_ sho (tarray tuchar n) bo)
 POST [ tint ]
   PROP ()
   RETURN (Vint (Int.repr (if zle (idx + n) (Zlength bl) then 0 else 1)))
   SEP (data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        if zle (idx + n) (Zlength bl)
        then data_at shi tuint (Vint (Int.repr (idx + n))) pi *
             data_at sho (tarray tuchar n) (map Vubyte (sublist idx (idx + n) bl)) bo
        else data_at shi tuint (Vint (Int.repr idx)) pi *
             data_at_ sho (tarray tuchar n) bo).

Definition read_code_table_from_memory_spec :=
 DECLARE _read_code_table_from_memory
 WITH shb : share, buf : val, bl : list byte, tl : list val, shi : share, pi : val,
      idx : Z, shd : share, pd : val, gv : globals
 PRE [ tptr tuchar, tuint, tptr tuint, tptr tuint ]
   PROP (readable_share shb; writable_share shi; writable_share shd;
         0 <= idx <= Zlength bl; Zlength bl <= Int.max_unsigned;
         0 < Zlength bl + Zlength tl)
   PARAMS (buf; Vint (Int.repr (Zlength bl)); pi; pd) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        data_at shi tuint (Vint (Int.repr idx)) pi; data_at_ shd tuint pd)
 POST [ tptr t_node ] EX root : val, EX t : htree, EX idx' : Z, EX dv : val,
   PROP (idx <= idx' <= Zlength bl; root <> nullval -> exists d, dv = Vint d)
   RETURN (root)
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        data_at shi tuint (Vint (Int.repr idx')) pi; data_at shd tuint dv pd;
        tree_rep t nullval root).

Definition do_file_encode_spec :=
 DECLARE _do_file_encode
 WITH own_i : bool, fi : val, own_o : bool, fo : val, pSE : val,
      codes : list val, gv : globals
 PRE [ FILEp, FILEp, tptr t_enc ]
   PROP (fok gv own_i fi; fok gv own_o fo)
   PARAMS (fi; fo; pSE) GLOBALS (gv)
   SEP (fh own_i fi; fh own_o fo; enc_rep pSE codes)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (fh own_i fi; fh own_o fo; enc_rep pSE codes).

Definition do_memory_encode_spec :=
 DECLARE _do_memory_encode
 WITH shc : share, pc : val, len : Z, sho : share, pbo : val, pbol : val,
      cb : list byte, ob : list byte, shb : share, buf : val, bl : list byte,
      pSE : val, codes : list val, gv : globals
 PRE [ tptr t_cache, tptr tuchar, tuint, tptr t_enc ]
   PROP (writable_share shc; writable_share sho; readable_share shb;
         0 < len <= Int.max_unsigned;
         Zlength ob + Zlength cb + 32 * Zlength bl + 1 <= Int.max_unsigned;
         Forall (fun b => Znth (Byte.unsigned b) codes <> nullval) bl)
   PARAMS (pc; buf; Vint (Int.repr (Zlength bl)); pSE) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb ob;
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
        enc_rep pSE codes)
 POST [ tint ] EX cb' : list byte, EX ob' : list byte,
   PROP (Zlength ob + Zlength cb <= Zlength ob' + Zlength cb';
         Zlength ob' + Zlength cb' <= Zlength ob + Zlength cb + 32 * Zlength bl + 1)
   RETURN (Vint (Int.repr 0))
   SEP (mem_mgr gv; oom gv; cache_rep shc pc len sho pbo pbol cb' ob';
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
        enc_rep pSE codes).

Definition huffman_encode_file_spec :=
 DECLARE _huffman_encode_file
 WITH own_i : bool, fi : val, own_o : bool, fo : val, gv : globals
 PRE [ FILEp, FILEp ]
   PROP (fok gv own_i fi; fok gv own_o fo)
   PARAMS (fi; fo) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo).

Definition huffman_decode_file_spec :=
 DECLARE _huffman_decode_file
 WITH own_i : bool, fi : val, own_o : bool, fo : val, gv : globals
 PRE [ FILEp, FILEp ]
   PROP (fok gv own_i fi; fok gv own_o fo)
   PARAMS (fi; fo) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo).

Definition huffman_encode_memory_spec :=
 DECLARE _huffman_encode_memory
 WITH shb : share, buf : val, bl : list byte, sho : share, pbo : val, pbol : val,
      gv : globals
 PRE [ tptr tuchar, tuint, tptr (tptr tuchar), tptr tuint ]
   PROP (readable_share shb; writable_share sho;
         32 * Zlength bl + TABLEMAX + 1 <= Int.max_unsigned)
   PARAMS (buf; Vint (Int.repr (Zlength bl)); pbo; pbol) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
        data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol)
 POST [ tint ] EX r : int, EX out : val, EX ob : list byte,
   PROP (r <> Int.zero -> out = nullval; r = Int.zero -> out <> nullval;
         Zlength ob <= Int.max_unsigned)
   RETURN (Vint r)
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl)) (map Vubyte bl) buf;
        data_at sho (tptr tuchar) out pbo;
        data_at sho tuint (Vint (Int.repr (Zlength ob))) pbol;
        out_rep out ob).

(* The input buffer bl is followed by tl, cells the function does not
   use: with bl = [], the test `if (buf)` in memread needs buf to be a
   valid pointer, which a zero-length array does not give. *)
Definition huffman_decode_memory_spec :=
 DECLARE _huffman_decode_memory
 WITH shb : share, buf : val, bl : list byte, tl : list val, sho : share, pbo : val,
      pbol : val, gv : globals
 PRE [ tptr tuchar, tuint, tptr (tptr tuchar), tptr tuint ]
   PROP (readable_share shb; writable_share sho; Zlength bl <= Int.max_unsigned;
         0 < Zlength bl + Zlength tl)
   PARAMS (buf; Vint (Int.repr (Zlength bl)); pbo; pbol) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        data_at_ sho (tptr tuchar) pbo; data_at_ sho tuint pbol)
 POST [ tint ] EX ok : bool, EX out : val, EX D : Z, EX ob : list byte,
   PROP (0 <= Zlength ob <= D; D <= Int.max_unsigned)
   RETURN (Vint (if ok then Int.zero else Int.one))
   SEP (mem_mgr gv; oom gv;
        data_at shb (tarray tuchar (Zlength bl + Zlength tl)) (map Vubyte bl ++ tl) buf;
        if ok then
          data_at sho (tptr tuchar) out pbo *
          data_at sho tuint (Vint (Int.repr (Zlength ob))) pbol *
          malloc_token Ews (tarray tuchar D) out *
          data_at Ews (tarray tuchar D) (map Vubyte ob ++ Zrepeat Vundef (D - Zlength ob)) out
        else data_at_ sho (tptr tuchar) pbo * data_at_ sho tuint pbol).

Definition open_error_spec :=
 DECLARE _open_error
 WITH shw : share, sw : list byte, w : val, shf : share, sf : list byte, fl : val,
      gv : globals
 PRE [ tptr tschar, tptr tschar ]
   PROP (readable_share shw; readable_share shf)
   PARAMS (w; fl) GLOBALS (gv)
   SEP (cstring shw sw w; cstring shf sf fl;
        lit gv ___stringlit_13 v___stringlit_13; lit gv ___stringlit_14 v___stringlit_14;
        lit gv ___stringlit_15 v___stringlit_15; lit gv ___stringlit_16 v___stringlit_16;
        stderr_cell gv)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (cstring shw sw w; cstring shf sf fl;
        lit gv ___stringlit_13 v___stringlit_13; lit gv ___stringlit_14 v___stringlit_14;
        lit gv ___stringlit_15 v___stringlit_15; lit gv ___stringlit_16 v___stringlit_16;
        stderr_cell gv).

Definition option_error_spec :=
 DECLARE _option_error
 WITH shp : share, sp : list byte, pr : val, shm : share, sm : list byte, msg : val,
      opt : Z, gv : globals
 PRE [ tptr tschar, tptr tschar, tint ]
   PROP (readable_share shp; readable_share shm; Int.min_signed <= opt <= Int.max_signed)
   PARAMS (pr; msg; Vint (Int.repr opt)) GLOBALS (gv)
   SEP (cstring shp sp pr; cstring shm sm msg;
        lit gv ___stringlit_17 v___stringlit_17; lit gv ___stringlit_18 v___stringlit_18;
        lit gv ___stringlit_19 v___stringlit_19; stderr_cell gv)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (cstring shp sp pr; cstring shm sm msg;
        lit gv ___stringlit_17 v___stringlit_17; lit gv ___stringlit_18 v___stringlit_18;
        lit gv ___stringlit_19 v___stringlit_19; stderr_cell gv).

Definition usage_spec :=
 DECLARE _usage
 WITH f : val, gv : globals
 PRE [ FILEp ]
   PROP (std_stream gv f) PARAMS (f) GLOBALS (gv)
   SEP (lit gv ___stringlit_20 v___stringlit_20)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (lit gv ___stringlit_20 v___stringlit_20).

Definition memory_encode_file_spec :=
 DECLARE _memory_encode_file
 WITH own_i : bool, fi : val, own_o : bool, fo : val, gv : globals
 PRE [ FILEp, FILEp ]
   PROP (fok gv own_i fi; fok gv own_o fo)
   PARAMS (fi; fo) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo).

Definition memory_decode_file_spec :=
 DECLARE _memory_decode_file
 WITH own_i : bool, fi : val, own_o : bool, fo : val, gv : globals
 PRE [ FILEp, FILEp ]
   PROP (fok gv own_i fi; fok gv own_o fo)
   PARAMS (fi; fo) GLOBALS (gv)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; oom gv; fh own_i fi; fh own_o fo).

(* qsort's helpers (as in libc_proofs/verif_qsort.v) *)
Definition qsort_fptr_t :=
  tptr (Tfunction (tptr tvoid :: tptr tvoid :: nil) tint cc_default).

Definition qsort_insertion_spec :=
 DECLARE _qsort_insertion
 WITH sh : share, a : val, l : list val, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), size_t, qsort_fptr_t ]
   PROP (writable_share sh; Forall ok l; Forall is_pointer_or_null l;
         8 * Zlength l <= Int64.max_unsigned)
   PARAMS (a; Vlong (Int64.repr (Zlength l)); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l a;
        iter_sepcon (qsort_elem she E) l)
 POST [ tvoid ] EX l' : list val,
   PROP (Permutation l l')
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength l)) l' a;
        iter_sepcon (qsort_elem she E) l).

Definition qsort_merge_spec :=
 DECLARE _qsort_merge
 WITH sh : share, a : val, sht : share, tmp : val, al : list val,
      tl : list val, lo : Z, mid : Z, hi : Z, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), tptr (tptr tvoid), size_t, size_t, size_t,
       qsort_fptr_t ]
   PROP (writable_share sh; writable_share sht; Forall ok al;
         Forall is_pointer_or_null al;
         0 <= lo <= mid; mid <= hi <= Zlength al;
         Zlength tl = Zlength al;
         8 * Zlength al <= Int64.max_unsigned)
   PARAMS (a; tmp; Vlong (Int64.repr lo); Vlong (Int64.repr mid);
           Vlong (Int64.repr hi); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl tmp;
        iter_sepcon (qsort_elem she E) al)
 POST [ tvoid ] EX al' : list val, EX tl' : list val,
   PROP (Permutation al al'; Zlength tl' = Zlength al)
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
        iter_sepcon (qsort_elem she E) al).

Definition qsort_merge_sort_spec :=
 DECLARE _qsort_merge_sort
 WITH sh : share, a : val, sht : share, tmp : val, al : list val,
      tl : list val, she : share,
      E : val -> list qsort_cell, ok : val -> Prop, cmp : val
 PRE [ tptr (tptr tvoid), tptr (tptr tvoid), size_t, qsort_fptr_t ]
   PROP (writable_share sh; writable_share sht; Forall ok al;
         Forall is_pointer_or_null al;
         Zlength tl = Zlength al;
         8 * Zlength al <= Int64.max_unsigned)
   PARAMS (a; tmp; Vlong (Int64.repr (Zlength al)); cmp)
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl tmp;
        iter_sepcon (qsort_elem she E) al)
 POST [ tvoid ] EX al' : list val, EX tl' : list val,
   PROP (Permutation al al'; Zlength tl' = Zlength al)
   RETURN ()
   SEP (func_ptr' (qsort_cmp_spec she E ok) cmp;
        data_at sh (tarray (tptr tvoid) (Zlength al)) al' a;
        data_at sht (tarray (tptr tvoid) (Zlength al)) tl' tmp;
        iter_sepcon (qsort_elem she E) al).

Definition qsort_bytes_spec :=
 DECLARE _qsort_bytes
 WITH base : val, n : val, width : val, cmp : val
 PRE [ tptr tvoid, size_t, size_t, qsort_fptr_t ]
   PROP (False)
   PARAMS (base; n; width; cmp)
   SEP ()
 POST [ tvoid ]
   PROP () RETURN () SEP ().

Definition Gprog : funspecs :=
  ltac:(with_library prog [
    realloc_spec; fopen_spec; fclose_spec; fputs_spec; fread_spec;
    fwrite_spec; fgetc_spec; fputc_spec; fseek_spec; errno_value_spec;
    fputs_strerror_spec; assert_fail_spec; memcpy_spec; memset_spec; qsort_spec;
    huffcode_main_spec; main_spec;
    xrealloc_spec; xmalloc_spec; put_u32_spec; get_u32_spec;
    numbytes_from_numbits_spec; get_bit_spec; reverse_bits_spec; new_code_spec;
    new_leaf_node_spec; new_nonleaf_node_spec; free_huffman_tree_spec;
    free_code_spec; free_encoder_spec; init_frequencies_spec; init_cache_spec;
    free_cache_spec; flush_cache_spec; write_cache_spec;
    get_symbol_frequencies_spec; get_symbol_frequencies_from_memory_spec;
    SFComp_spec; build_symbol_encoder_spec; calculate_huffman_codes_spec;
    write_code_table_spec; write_code_table_to_memory_spec; read_code_table_spec;
    memread_spec; read_code_table_from_memory_spec; do_file_encode_spec;
    do_memory_encode_spec; huffman_encode_file_spec; huffman_decode_file_spec;
    huffman_encode_memory_spec; huffman_decode_memory_spec; open_error_spec;
    option_error_spec; usage_spec; memory_encode_file_spec;
    memory_decode_file_spec;
    qsort_insertion_spec; qsort_merge_spec; qsort_merge_sort_spec;
    qsort_bytes_spec]).
