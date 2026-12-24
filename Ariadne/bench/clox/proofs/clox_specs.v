(* Funspecs for every function of clox_full.c, and Gprog (the redesigned
   invariant, ../DESIGN_WORLD.md). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

Notation NativeFnT := (Tfunction (tint :: tptr tValue :: tptr tValue :: nil) tvoid cc_default).
Notation ParseFnT := (Tfunction (tbool :: nil) tvoid cc_default).

(* The keyword literals that identifierType compares with. *)
Definition kw_lits (gv : globals) : mpred :=
  cstring Ers (bytes_of [110;100]) (gv ___stringlit_75) *            (* nd *)
  cstring Ers (bytes_of [108;97;115;115]) (gv ___stringlit_74) *     (* lass *)
  cstring Ers (bytes_of [108;115;101]) (gv ___stringlit_73) *        (* lse *)
  cstring Ers (bytes_of [114]) (gv ___stringlit_69) *                (* r *)
  cstring Ers (bytes_of [110]) (gv ___stringlit_72) *                (* n *)
  cstring Ers (bytes_of [102]) (gv ___stringlit_71) *                (* f *)
  cstring Ers (bytes_of [105;108]) (gv ___stringlit_70) *            (* il *)
  cstring Ers (bytes_of [114;105;110;116]) (gv ___stringlit_68) *    (* rint *)
  cstring Ers (bytes_of [101;116;117;114;110]) (gv ___stringlit_67) * (* eturn *)
  cstring Ers (bytes_of [117;112;101;114]) (gv ___stringlit_66) *    (* uper *)
  cstring Ers (bytes_of [105;115]) (gv ___stringlit_65) *            (* is *)
  cstring Ers (bytes_of [117;101]) (gv ___stringlit_64) *            (* ue *)
  cstring Ers (bytes_of [97;114]) (gv ___stringlit_63) *             (* ar *)
  cstring Ers (bytes_of [104;105;108;101]) (gv ___stringlit_62).     (* hile *)

(* a value on the stack that is an object of kind k of U *)
Definition obj_val (U : universe) (k : Z) (v : reptype tValue) : Prop :=
  exists b n o, v = (vint 3, (b, (n, o))) /\ In (o, k) U.

(* frames may be read by errorTrace: none of their objects is lent *)
Definition trace_ok (js : list Z) (L : list val) : Prop := js = [] \/ L = [].

(* A Value* argument: a cell of the caller's (None), or stack slot k
   (Some k: peek, pop, frame slots, an open upvalue's location). *)
Definition val_arg (gv : globals) (stk : list (reptype tValue)) (sh : share)
    (vp : val) (v : reptype tValue) (src : option Z) : mpred :=
  match src with
  | None => data_at sh tValue v vp
  | Some k => !! (vp = stack_slot gv k /\ 0 <= k < 16384 /\ v = Znth k stk) && emp
  end.

(* ===================== memory.c ===================== *)

Definition reallocate_spec :=
 DECLARE _reallocate
 WITH told : {t : type & list (reptype t)}, p : val, n : Z, m : Z, os : Z, gv : globals
 PRE [ tptr tvoid, tulong, tulong ]
   PROP (0 <= m; 0 < sizeof (projT1 told); sizeof (projT1 told) * m <= Ptrofs.max_unsigned;
         p = nullval -> n = 0 /\ projT2 told = [])
   PARAMS (p; Vptrofs (Ptrofs.repr os); Vptrofs (Ptrofs.repr (sizeof (projT1 told) * m)))
   GLOBALS (gv)
   SEP (mem_mgr gv;
        if eq_dec p nullval then emp
        else malloc_token Ews (tarray (projT1 told) n) p *
             data_at Ews (tarray (projT1 told) n) (projT2 told) p)
 POST [ tptr tvoid ] EX q : val,
   PROP (if zeq m 0 then q = nullval else isptr q)
   RETURN (q)
   SEP (mem_mgr gv;
        if zeq m 0 then emp
        else malloc_token Ews (tarray (projT1 told) m) q *
             data_at Ews (tarray (projT1 told) m)
               (sublist 0 (Z.min n m) (projT2 told) ++
                Zrepeat (default_val (projT1 told)) (m - Z.min n m)) q).

(* fix 15: exits past MAXCAP, so the result is at most MAXCAP *)
Definition growCapacity_spec :=
 DECLARE _growCapacity
 WITH c : Z
 PRE [ tint ]
   PROP (Int.min_signed <= c <= Int.max_signed) PARAMS (vint c) SEP ()
 POST [ tint ]
   PROP (c < 8 \/ 2 * c <= MAXCAP) RETURN (vint (if c <? 8 then 8 else 2 * c))
   SEP ().

(* ===================== value.c ===================== *)

Definition setValue_spec :=
 DECLARE _setValue
 WITH dst : val, ty : Z, b : bool, f : float, o : val
 PRE [ tptr tValue, tint, tbool, tdouble, tptr tObj ]
   PROP (Int.min_signed <= ty <= Int.max_signed; is_pointer_or_null o)
   PARAMS (dst; vint ty; Val.of_bool b; Vfloat f; o)
   SEP (data_at_ Ews tValue dst)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at Ews tValue (vint ty, (Val.of_bool b, (Vfloat f, o))) dst).

(* the source may be the destination itself (al): push copies a stack
   slot onto stackTop, which an upvalue left open by a runtime error may
   point to *)
Definition copyValue_spec :=
 DECLARE _copyValue
 WITH sh : share, dst : val, src : val, v : reptype tValue, al : bool
 PRE [ tptr tValue, tptr tValue ]
   PROP (readable_share sh; value_ok v; al = true -> dst = src /\ sh = Ews)
   PARAMS (dst; src)
   SEP (if al then data_at Ews tValue v dst
        else data_at_ Ews tValue dst * data_at sh tValue v src)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (if al then data_at Ews tValue v dst
        else data_at Ews tValue v dst * data_at sh tValue v src).

Definition initValueArray_spec :=
 DECLARE _initValueArray
 WITH p : val
 PRE [ tptr tVArr ]
   PROP () PARAMS (p) SEP (data_at_ Ews tVArr p)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at Ews tVArr (varray_val [] 0 nullval) p).

Definition writeValueArray_spec :=
 DECLARE _writeValueArray
 WITH p : val, vals : list (reptype tValue), cap : Z, arr : val,
      sh : share, vp : val, v : reptype tValue, gv : globals
 PRE [ tptr tVArr, tptr tValue ]
   PROP (readable_share sh; value_ok v; cap <= MAXCAP)
   PARAMS (p; vp) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tVArr (varray_val vals cap arr) p;
        varray_heap vals cap arr; data_at sh tValue v vp)
 POST [ tvoid ] EX cap' : Z, EX arr' : val,
   PROP (cap <= cap' <= MAXCAP) RETURN ()
   SEP (mem_mgr gv; data_at Ews tVArr (varray_val (vals ++ [v]) cap' arr') p;
        varray_heap (vals ++ [v]) cap' arr'; data_at sh tValue v vp).

Definition freeValueArray_spec :=
 DECLARE _freeValueArray
 WITH p : val, vals : list (reptype tValue), cap : Z, arr : val, gv : globals
 PRE [ tptr tVArr ]
   PROP () PARAMS (p) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tVArr (varray_val vals cap arr) p;
        varray_heap vals cap arr)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (mem_mgr gv; data_at Ews tVArr (varray_val [] 0 nullval) p).

Definition printInt_spec :=
 DECLARE _printInt
 WITH gv : globals, f : val, n : Z
 PRE [ tptr (Tstruct __IO_FILE noattr), tint ]
   PROP (std_stream gv f; Int.min_signed <= n <= Int.max_signed)
   PARAMS (f; vint n) GLOBALS (gv)
   SEP ()
 POST [ tvoid ]
   PROP () RETURN () SEP ().

(* printValue: a value of U (no object lent); OP_PRINT prints pop()'s
   stack slot *)
Definition printValue_spec :=
 DECLARE _printValue
 WITH gv : globals, vp : val, sh : share, v : reptype tValue, src : option Z,
      U : universe, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ tptr tValue ]
   PROP (readable_share sh; value_in U v) PARAMS (vp) GLOBALS (gv)
   SEP (val_arg gv stk sh vp v src; vmw gv U [] js t stk)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (val_arg gv stk sh vp v src; vmw gv U [] js t stk).

Definition valuesEqual_spec :=
 DECLARE _valuesEqual
 WITH a : val, b : val, sha : share, shb : share, ta : Z, tb : Z,
      ba : bool, bb : bool, fa : float, fb : float, oa : val, ob : val,
      sho1 : share, sho2 : share, ha : reptype tObj, hb : reptype tObj
 PRE [ tptr tValue, tptr tValue ]
   PROP (readable_share sha; readable_share shb; readable_share sho1; readable_share sho2;
         0 <= ta <= 3; 0 <= tb <= 3)
   PARAMS (a; b)
   SEP (data_at sha tValue (vint ta, (Val.of_bool ba, (Vfloat fa, oa))) a;
        data_at shb tValue (vint tb, (Val.of_bool bb, (Vfloat fb, ob))) b;
        if zeq ta 3 then data_at sho1 tObj ha oa else emp;
        if zeq tb 3 then data_at sho2 tObj hb ob else emp)
 POST [ tbool ] EX r : val,
   PROP () RETURN (r)
   SEP (data_at sha tValue (vint ta, (Val.of_bool ba, (Vfloat fa, oa))) a;
        data_at shb tValue (vint tb, (Val.of_bool bb, (Vfloat fb, ob))) b;
        if zeq ta 3 then data_at sho1 tObj ha oa else emp;
        if zeq tb 3 then data_at sho2 tObj hb ob else emp).

(* ===================== chunk.c ===================== *)

Definition initChunk_spec :=
 DECLARE _initChunk
 WITH p : val
 PRE [ tptr tChunk ]
   PROP () PARAMS (p) SEP (data_at_ Ews tChunk p)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at Ews tChunk (chunk_val [] [] 0 nullval nullval [] 0 nullval) p).

Definition freeChunk_spec :=
 DECLARE _freeChunk
 WITH p : val, bs : list Z, ls : list Z, cap : Z, code : val, lines : val,
      vals : list (reptype tValue), vcap : Z, varr : val, gv : globals
 PRE [ tptr tChunk ]
   PROP () PARAMS (p) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) p;
        chunk_heap bs ls cap code lines vals vcap varr)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (mem_mgr gv; data_at Ews tChunk (chunk_val [] [] 0 nullval nullval [] 0 nullval) p).

Definition writeChunk_spec :=
 DECLARE _writeChunk
 WITH p : val, bs : list Z, ls : list Z, cap : Z, code : val, lines : val,
      vals : list (reptype tValue), vcap : Z, varr : val, b : Z, l : Z, gv : globals
 PRE [ tptr tChunk, tuchar, tint ]
   PROP (cap <= MAXCAP; 0 <= b <= Byte.max_unsigned;
         Int.min_signed <= l <= Int.max_signed)
   PARAMS (p; vint b; vint l) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) p;
        chunk_heap bs ls cap code lines vals vcap varr)
 POST [ tvoid ] EX cap' : Z, EX code' : val, EX lines' : val,
   PROP (cap <= cap' <= MAXCAP) RETURN ()
   SEP (mem_mgr gv;
        data_at Ews tChunk (chunk_val (bs ++ [b]) (ls ++ [l]) cap' code' lines' vals vcap varr) p;
        chunk_heap (bs ++ [b]) (ls ++ [l]) cap' code' lines' vals vcap varr).

(* addConstant: the chunk's constants (the compiler's current function),
   pushed on the VM stack and popped (fix 7 kept the push) *)
Definition addConstant_spec :=
 DECLARE _addConstant
 WITH gv : globals, c : val, vals : list (reptype tValue), vcap : Z, varr : val,
      sh : share, vp : val, v : reptype tValue,
      U : universe, L : list val, t : Z, stk : list (reptype tValue)
 PRE [ tptr tChunk, tptr tValue ]
   PROP (readable_share sh; value_in U v; vcap <= MAXCAP) PARAMS (c; vp) GLOBALS (gv)
   SEP (field_at Ews tChunk (DOT _constants) (varray_val vals vcap varr) c;
        varray_heap vals vcap varr; data_at sh tValue v vp; vmw gv U L [] t stk)
 POST [ tint ] EX vcap' : Z, EX varr' : val, EX stk' : list (reptype tValue),
   PROP (vcap <= vcap' <= MAXCAP) RETURN (vint (Zlength vals))
   SEP (field_at Ews tChunk (DOT _constants) (varray_val (vals ++ [v]) vcap' varr') c;
        varray_heap (vals ++ [v]) vcap' varr'; data_at sh tValue v vp; vmw gv U L [] t stk').

(* ===================== compiler.c ===================== *)

(* The compiler's functions take and return cstate (clox_preds.v).  Most
   keep the compiler chain, may add objects (copyString), may advance the
   scanner, and may emit code into the current function (its count grows):
   cpost.  They keep the current compiler's scope depth and its function's
   arity; the expression functions keep its localCount too (cpost_e)
   (owner-approved, 2026-12-18). *)
Definition cs_ext (cs cs' : list centry) : Prop :=
  match cs, cs' with
  | (c, (f, n)) :: r, (c', (f', n')) :: r' =>
      fst c' = fst c /\ f' = f /\ n <= n' /\ r' = r /\
      fst (snd c') = fst (snd c) /\ snd (snd (snd c')) = snd (snd (snd c))
  | nil, nil => True
  | _, _ => False
  end.

Definition cs_ext_e (cs cs' : list centry) : Prop :=
  match cs, cs' with
  | (c, (f, n)) :: r, (c', (f', n')) :: r' =>
      c' = c /\ f' = f /\ n <= n' /\ r' = r
  | nil, nil => True
  | _, _ => False
  end.

Definition cpost (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs : list centry) (ccs : list (val * bool)) (L : list val) (i : Z) : mpred :=
  EX U' : universe, EX cs' : list centry, EX i' : Z,
    !! (grows U U' /\ cs_ext cs cs' /\ i <= i') &&
    cstate gv U' sh s base cs' ccs L true true i'.

Definition cpost_e (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs : list centry) (ccs : list (val * bool)) (L : list val) (i : Z) : mpred :=
  EX U' : universe, EX cs' : list centry, EX i' : Z,
    !! (grows U U' /\ cs_ext_e cs cs' /\ i <= i') &&
    cstate gv U' sh s base cs' ccs L true true i'.

(* a Token* argument: &parser.previous (None), or a token of the caller's
   (a local: syntheticToken's, classDeclaration's className) *)
Definition tok_arg (gv : globals) (s : list byte) (base : val) (t : val)
    (ot : option (reptype tToken)) : mpred :=
  match ot with
  | None => !! (t = field_address tParser (DOT _previous) (gv _parser)) && emp
  | Some tv => !! (exists o, tok_src gv s base tv o) && data_at Tsh tToken tv t
  end.

(* The functions that may allocate (copyString, newFunction) are called
   with nothing lent but the compiler's functions (L = []). *)
Definition cvoid0_spec (f : ident) :=
 DECLARE f
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z
 PRE [ ] PROP (cs <> []; L = []) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost gv U sh s base cs ccs L i).

(* the functions that may run before the parser's previous token is set
   (compile's first declaration) *)
Definition cvoidpv_spec (f : ident) :=
 DECLARE f
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z
 PRE [ ] PROP (cs <> []; L = []) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L pv true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost gv U sh s base cs ccs L i).

Definition currentChunk_spec :=
 DECLARE _currentChunk
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      pv : bool, cv : bool, i : Z
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i)
 POST [ tptr tChunk ]
   PROP () RETURN (field_address tFunction (DOT _chunk) f)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L pv cv i).

(* errorAt(&parser.current, m) (which) or errorAt(&parser.previous, m):
   only the parser's two flags change *)
Definition errorAt_spec :=
 DECLARE _errorAt
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, cv : bool, i : Z,
      which : bool, m : val, ms : list byte, ps : reptype tParser
 PRE [ tptr tToken, tptr tschar ]
   PROP (is_lit gv m ms; if which then cv = true else pv = true)
   PARAMS (field_address tParser (if which then [StructField _current]
                                  else [StructField _previous]) (gv _parser); m)
   GLOBALS (gv)
   SEP (cstate_ps gv U sh s base cs ccs L pv cv i ps)
 POST [ tvoid ] EX he : val, EX pm : val, PROP () RETURN ()
   SEP (cstate_ps gv U sh s base cs ccs L pv cv i (fst ps, (fst (snd ps), (he, pm)))).

Definition error_spec :=
 DECLARE _error
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, cv : bool, i : Z,
      m : val, ms : list byte
 PRE [ tptr tschar ] PROP (is_lit gv m ms) PARAMS (m) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true cv i)
 POST [ tvoid ] PROP () RETURN () SEP (cstate gv U sh s base cs ccs L true cv i).

Definition errorAtCurrent_spec :=
 DECLARE _errorAtCurrent
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z,
      m : val, ms : list byte, ps : reptype tParser
 PRE [ tptr tschar ] PROP (is_lit gv m ms) PARAMS (m) GLOBALS (gv)
   SEP (cstate_ps gv U sh s base cs ccs L pv true i ps)
 POST [ tvoid ] EX he : val, EX pm : val, PROP () RETURN ()
   SEP (cstate_ps gv U sh s base cs ccs L pv true i (fst ps, (fst (snd ps), (he, pm)))).

(* advance: previous := current, then the next token; the scanner only
   moves forward, past the old current unless it was EOF or an error *)
Definition advance_spec :=
 DECLARE _advance
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, cv : bool, i : Z,
      ps : reptype tParser
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (cstate_ps gv U sh s base cs ccs L pv cv i ps)
 POST [ tvoid ] EX i' : Z, EX ps' : reptype tParser,
   PROP (i <= i'; fst (snd ps') = fst ps;
         cv = true -> forall k, 0 <= k < 40 -> tok_type (fst ps) = vint k ->
           k <> 38 -> k <> 39 -> i < i')
   RETURN () SEP (cstate_ps gv U sh s base cs ccs L cv true i' ps').

Definition consume_spec :=
 DECLARE _consume
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z,
      ty : Z, m : val, ms : list byte
 PRE [ tint, tptr tschar ]
   PROP (0 <= ty < 40; is_lit gv m ms) PARAMS (vint ty; m) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tvoid ] EX i' : Z,
   PROP (i <= i') RETURN () SEP (cstate gv U sh s base cs ccs L true true i').

Definition check_spec :=
 DECLARE _check
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z, ty : Z,
      ps : reptype tParser
 PRE [ tint ] PROP (0 <= ty < 40) PARAMS (vint ty) GLOBALS (gv)
   SEP (cstate_ps gv U sh s base cs ccs L pv true i ps)
 POST [ tbool ] EX r : bool,
   PROP (r = true <-> tok_type (fst ps) = vint ty) RETURN (Val.of_bool r)
   SEP (cstate_ps gv U sh s base cs ccs L pv true i ps).

(* match: a token other than an error or EOF that matches is consumed *)
Definition match_spec :=
 DECLARE _match
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z, ty : Z
 PRE [ tint ] PROP (0 <= ty < 40) PARAMS (vint ty) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L pv true i)
 POST [ tbool ] EX r : bool, EX i' : Z,
   PROP (i <= i'; r = true -> 0 <= ty < 38 -> i < i') RETURN (Val.of_bool r)
   SEP (cstate gv U sh s base cs ccs L (if r then true else pv) true i').

(* The emitters: the current function's chunk grows by what they emit. *)
Definition emitByte_spec :=
 DECLARE _emitByte
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, b : Z
 PRE [ tuchar ] PROP (0 <= b <= Byte.max_unsigned) PARAMS (vint b) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n + 1)) :: cs) ccs L true true i).

Definition emitBytes_spec :=
 DECLARE _emitBytes
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, b1 : Z, b2 : Z
 PRE [ tuchar, tuchar ]
   PROP (0 <= b1 <= Byte.max_unsigned; 0 <= b2 <= Byte.max_unsigned)
   PARAMS (vint b1; vint b2) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n + 2)) :: cs) ccs L true true i).

Definition emitLoop_spec :=
 DECLARE _emitLoop
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, a : Z
 PRE [ tint ] PROP (0 <= a <= n) PARAMS (vint a) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n + 3)) :: cs) ccs L true true i).

(* the operand's offset: the count before the two 0xff bytes *)
Definition emitJump_spec :=
 DECLARE _emitJump
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, a : Z
 PRE [ tuchar ] PROP (0 <= a <= Byte.max_unsigned) PARAMS (vint a) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tint ] PROP () RETURN (vint (n + 1))
   SEP (cstate gv U sh s base ((c, (f, n + 3)) :: cs) ccs L true true i).

Definition emitReturn_spec :=
 DECLARE _emitReturn
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] EX n' : Z, PROP (n + 2 <= n' <= n + 3) RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n')) :: cs) ccs L true true i).

Definition makeConstant_spec :=
 DECLARE _makeConstant
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, vp : val, shv : share, v : reptype tValue
 PRE [ tptr tValue ] PROP (readable_share shv; value_in U v) PARAMS (vp) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i; data_at shv tValue v vp)
 POST [ tuchar ] EX r : Z,
   PROP (0 <= r <= Byte.max_unsigned) RETURN (vint r)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i; data_at shv tValue v vp).

Definition emitConstant_spec :=
 DECLARE _emitConstant
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, vp : val, shv : share, v : reptype tValue
 PRE [ tptr tValue ] PROP (readable_share shv; value_in U v) PARAMS (vp) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i; data_at shv tValue v vp)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n + 2)) :: cs) ccs L true true i; data_at shv tValue v vp).

(* offset: what emitJump returned for this function *)
Definition patchJump_spec :=
 DECLARE _patchJump
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, a : Z
 PRE [ tint ] PROP (0 <= a; a + 2 <= n) PARAMS (vint a) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i).

(* initCompiler: a new compiler (the caller's local c) with a new function,
   lent out of the list; slot 0 reserved (localCount 1), depth 0 *)
Definition initCompiler_spec :=
 DECLARE _initCompiler
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, cv : bool, i : Z,
      c : val, ty : Z
 PRE [ tptr tCompiler, tint ]
   PROP (0 <= ty <= 3; ty <> 3 -> pv = true; L = []) PARAMS (c; vint ty) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L pv cv i; data_at_ Tsh tCompiler c)
 POST [ tvoid ] EX U' : universe, EX f : val,
   PROP (grows U U') RETURN ()
   SEP (cstate gv U' sh s base (((c, (0, (1, 0))), (f, 0)) :: cs) ccs L pv cv i).

(* endCompiler: the compiler popped; its function returned, still lent
   (fun_node), and the Compiler struct with its upvalues *)
Definition endCompiler_spec :=
 DECLARE _endCompiler
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, h : hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, h), (f, n)) :: cs) ccs L true true i)
 POST [ tptr tFunction ]
   EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
   EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z,
   EX varr : val, EX enc : val, EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z,
   EX ups : list (reptype tUpv), EX sd : Z,
   PROP (forall a, 0 <= a < uc -> upv_in (Znth a ups); In (f, 3) U)
   RETURN (f)
   SEP (cstate gv U sh s base cs ccs (f :: L) true true i;
        fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr;
        data_at Tsh tCompiler (enc, (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c).

Definition beginScope_spec :=
 DECLARE _beginScope
 WITH gv : globals, c : val, d : Z
 PRE [ ] PROP (Int.min_signed <= d < Int.max_signed) PARAMS () GLOBALS (gv)
   SEP (data_at Ews (tptr tCompiler) c (gv _current);
        field_at Ews tCompiler (DOT _scopeDepth) (vint d) c)
 POST [ tvoid ] PROP () RETURN ()
   SEP (data_at Ews (tptr tCompiler) c (gv _current);
        field_at Ews tCompiler (DOT _scopeDepth) (vint (d + 1)) c).

(* endScope closes a scope beginScope opened (depth >= 1); the locals
   popped are above slot 0 *)
Definition endScope_spec :=
 DECLARE _endScope
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z
 PRE [ ] PROP (1 <= d) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] EX lc' : Z, EX n' : Z, PROP (n <= n') RETURN ()
   SEP (cstate gv U sh s base (((c, (d - 1, (lc', a))), (f, n')) :: cs) ccs L true true i).

Definition identifierConstant_spec :=
 DECLARE _identifierConstant
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val * hinfo, f : val, n : Z, cs : list centry, ccs : list (val * bool), L : list val,
      i : Z, t : val, ot : option (reptype tToken)
 PRE [ tptr tToken ] PROP (L = []) PARAMS (t) GLOBALS (gv)
   SEP (cstate gv U sh s base ((c, (f, n)) :: cs) ccs L true true i; tok_arg gv s base t ot)
 POST [ tuchar ] EX U' : universe, EX r : Z,
   PROP (grows U U'; 0 <= r <= Byte.max_unsigned) RETURN (vint r)
   SEP (cstate gv U' sh s base ((c, (f, n)) :: cs) ccs L true true i; tok_arg gv s base t ot).

(* two tokens and the characters they cover *)
Definition identifiersEqual_spec :=
 DECLARE _identifiersEqual
 WITH sha : share, shb : share, a : val, b : val, ta : val, tb : val,
      sa : val, sb : val, lna : val, lnb : val, ba : list byte, bb : list byte,
      sca : share, scb : share
 PRE [ tptr tToken, tptr tToken ]
   PROP (readable_share sha; readable_share shb; readable_share sca; readable_share scb;
         Zlength ba <= Int.max_signed; Zlength bb <= Int.max_signed)
   PARAMS (a; b)
   SEP (data_at sha tToken (ta, (sa, (vint (Zlength ba), lna))) a;
        data_at shb tToken (tb, (sb, (vint (Zlength bb), lnb))) b;
        data_at sca (tarray tschar (Zlength ba)) (map Vbyte ba) sa;
        data_at scb (tarray tschar (Zlength bb)) (map Vbyte bb) sb)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (if list_eq_dec Byte.eq_dec ba bb then true else false))
   SEP (data_at sha tToken (ta, (sa, (vint (Zlength ba), lna))) a;
        data_at shb tToken (tb, (sb, (vint (Zlength bb), lnb))) b;
        data_at sca (tarray tschar (Zlength ba)) (map Vbyte ba) sa;
        data_at scb (tarray tschar (Zlength bb)) (map Vbyte bb) sb).

(* resolveLocal(compiler, name): compiler is one of the chain *)
Definition resolveLocal_spec :=
 DECLARE _resolveLocal
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z,
      c : val, t : val, ot : option (reptype tToken)
 PRE [ tptr tCompiler, tptr tToken ] PROP (In c (cptrs cs)) PARAMS (c; t) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i; tok_arg gv s base t ot)
 POST [ tint ] EX r : Z,
   PROP (-1 <= r < 256) RETURN (vint r)
   SEP (cstate gv U sh s base cs ccs L true true i; tok_arg gv s base t ot).

Definition addUpvalue_spec :=
 DECLARE _addUpvalue
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z,
      c : val, ix : Z, isl : bool
 PRE [ tptr tCompiler, tuchar, tbool ]
   PROP (In c (cptrs cs); 0 <= ix <= Byte.max_unsigned)
   PARAMS (c; vint ix; Val.of_bool isl) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tint ] EX r : Z,
   PROP (0 <= r < 256) RETURN (vint r) SEP (cstate gv U sh s base cs ccs L true true i).

Definition resolveUpvalue_spec :=
 DECLARE _resolveUpvalue
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z,
      c : val, t : val, ot : option (reptype tToken)
 PRE [ tptr tCompiler, tptr tToken ] PROP (In c (cptrs cs)) PARAMS (c; t) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i; tok_arg gv s base t ot)
 POST [ tint ] EX r : Z,
   PROP (-1 <= r < 256) RETURN (vint r)
   SEP (cstate gv U sh s base cs ccs L true true i; tok_arg gv s base t ot).

(* addLocal: a new local (or, at 256, an error); slot 0 stays *)
Definition addLocal_spec :=
 DECLARE _addLocal
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z, t : val, ot : option (reptype tToken)
 PRE [ tptr tToken ] PROP () PARAMS (t) GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i;
        tok_arg gv s base t ot)
 POST [ tvoid ] EX lc' : Z, PROP (lc <= lc'; 2 <= lc') RETURN ()
   SEP (cstate gv U sh s base (((c, (d, (lc', a))), (f, n)) :: cs) ccs L true true i;
        tok_arg gv s base t ot).

(* declareVariable: in a scope (d > 0) a local is added above slot 0 *)
Definition declareVariable_spec :=
 DECLARE _declareVariable
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] EX lc' : Z, PROP (0 < d -> 2 <= lc') RETURN ()
   SEP (cstate gv U sh s base (((c, (d, (lc', a))), (f, n)) :: cs) ccs L true true i).

(* markInitialized writes locals[localCount - 1], a local above slot 0 *)
Definition markInitialized_spec :=
 DECLARE _markInitialized
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z
 PRE [ ] PROP (0 < d -> 2 <= lc) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i).

Definition parseVariable_spec :=
 DECLARE _parseVariable
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z, m : val, ms : list byte
 PRE [ tptr tschar ] PROP (L = []; is_lit gv m ms) PARAMS (m) GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tuchar ] EX r : Z, EX U' : universe, EX lc' : Z, EX i' : Z,
   PROP (0 <= r <= Byte.max_unsigned; grows U U'; i <= i'; 0 < d -> 2 <= lc')
   RETURN (vint r)
   SEP (cstate gv U' sh s base (((c, (d, (lc', a))), (f, n)) :: cs) ccs L true true i').

Definition defineVariable_spec :=
 DECLARE _defineVariable
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z, g : Z
 PRE [ tuchar ] PROP (0 <= g <= Byte.max_unsigned; 0 < d -> 2 <= lc) PARAMS (vint g) GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cpost_e gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L i).

Definition argumentList_spec :=
 DECLARE _argumentList
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z
 PRE [ ] PROP (cs <> []; L = []) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tuchar ] EX r : Z,
   PROP (0 <= r <= Byte.max_unsigned) RETURN (vint r) SEP (cpost_e gv U sh s base cs ccs L i).

(* The parse functions: the type ParseFn, called through rules[]. *)
Definition parsefn_spec (fn : ident) :=
 DECLARE fn
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z, ca : bool
 PRE [ tbool ] PROP (cs <> []; L = []) PARAMS (Val.of_bool ca) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost_e gv U sh s base cs ccs L i).

Definition and__spec := parsefn_spec _and_.
Definition binary_spec := parsefn_spec _binary.
Definition call__spec := parsefn_spec _call_.
Definition dot_spec := parsefn_spec _dot.
Definition literal_spec := parsefn_spec _literal.
Definition grouping_spec := parsefn_spec _grouping.
Definition number_spec := parsefn_spec _number.
Definition or__spec := parsefn_spec _or_.
Definition variable_spec := parsefn_spec _variable.
Definition super__spec := parsefn_spec _super_.
Definition this__spec := parsefn_spec _this_.
Definition unary_spec := parsefn_spec _unary.

(* string: previous is a string token of the source, its quotes included *)
Definition string_spec :=
 DECLARE _string
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z, ca : bool,
      ps : reptype tParser
 PRE [ tbool ]
   PROP (cs <> []; L = [];
         exists off l ln, fst (snd ps) = (vint 20, (offset_val off base, (vint l, ln))) /\
                          2 <= l /\ 0 <= off /\ off + l <= Zlength s)
   PARAMS (Val.of_bool ca) GLOBALS (gv)
   SEP (cstate_ps gv U sh s base cs ccs L true true i ps)
 POST [ tvoid ] PROP () RETURN () SEP (cpost_e gv U sh s base cs ccs L i).

Definition namedVariable_spec :=
 DECLARE _namedVariable
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z,
      t : val, ot : option (reptype tToken), ca : bool
 PRE [ tptr tToken, tbool ] PROP (cs <> []; L = []) PARAMS (t; Val.of_bool ca) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i; tok_arg gv s base t ot)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cpost_e gv U sh s base cs ccs L i; tok_arg gv s base t ot).

(* syntheticToken(t, "this") or (t, "super"): a token of the literal *)
Definition syntheticToken_spec :=
 DECLARE _syntheticToken
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, cv : bool, i : Z,
      t : val, text : val, bs : list byte
 PRE [ tptr tToken, tptr tschar ]
   PROP ((text = gv ___stringlit_12 /\ bs = bytes_of [116;104;105;115]) \/
         (text = gv ___stringlit_25 /\ bs = bytes_of [115;117;112;101;114]))
   PARAMS (t; text) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true cv i; data_at_ Tsh tToken t)
 POST [ tvoid ] EX ln : val,
   PROP (tc_val tint ln) RETURN ()
   SEP (cstate gv U sh s base cs ccs L true cv i;
        data_at Tsh tToken (vint 19, (text, (vint (Zlength bs), ln))) t).

Definition parsePrecedence_spec :=
 DECLARE _parsePrecedence
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z, pr : Z
 PRE [ tint ] PROP (cs <> []; L = []; 1 <= pr <= 10) PARAMS (vint pr) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L pv true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost_e gv U sh s base cs ccs L i).

Definition getRule_spec :=
 DECLARE _getRule
 WITH gv : globals, ty : Z, sh : share, rs : list (reptype tRule)
 PRE [ tint ] PROP (0 <= ty < 40) PARAMS (vint ty) GLOBALS (gv)
   SEP (data_at sh (tarray tRule 40) rs (gv _rules))
 POST [ tptr tRule ] PROP ()
   RETURN (field_address (tarray tRule 40) (SUB ty) (gv _rules))
   SEP (data_at sh (tarray tRule 40) rs (gv _rules)).

Definition expression_spec :=
 DECLARE _expression
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, pv : bool, i : Z
 PRE [ ] PROP (cs <> []; L = []) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L pv true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost_e gv U sh s base cs ccs L i).

Definition block_spec := cvoid0_spec _block.

Definition function_spec :=
 DECLARE _function
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      cs : list centry, ccs : list (val * bool), L : list val, i : Z, ty : Z
 PRE [ tint ] PROP (cs <> []; L = []; 0 <= ty <= 2) PARAMS (vint ty) GLOBALS (gv)
   SEP (cstate gv U sh s base cs ccs L true true i)
 POST [ tvoid ] PROP () RETURN () SEP (cpost_e gv U sh s base cs ccs L i).

(* forStatement: called after `for` was consumed, so its scope fits *)
Definition forStatement_spec :=
 DECLARE _forStatement
 WITH gv : globals, U : universe, sh : share, s : list byte, base : val,
      c : val, d : Z, lc : Z, a : Z, f : val, n : Z, cs : list centry, ccs : list (val * bool),
      L : list val, i : Z
 PRE [ ] PROP (L = []; d <= i) PARAMS () GLOBALS (gv)
   SEP (cstate gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L true true i)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cpost gv U sh s base (((c, (d, (lc, a))), (f, n)) :: cs) ccs L i).

Definition method_spec := cvoid0_spec _method.
Definition classDeclaration_spec := cvoid0_spec _classDeclaration.
Definition funDeclaration_spec := cvoid0_spec _funDeclaration.
Definition varDeclaration_spec := cvoid0_spec _varDeclaration.
Definition expressionStatement_spec := cvoidpv_spec _expressionStatement.
Definition ifStatement_spec := cvoid0_spec _ifStatement.
Definition printStatement_spec := cvoid0_spec _printStatement.
Definition returnStatement_spec := cvoid0_spec _returnStatement.
Definition whileStatement_spec := cvoid0_spec _whileStatement.
Definition synchronize_spec := cvoid0_spec _synchronize.
Definition declaration_spec := cvoidpv_spec _declaration.
Definition statement_spec := cvoidpv_spec _statement.

(* compile: the source s, at most Int.max_signed - 1 bytes (fix 15's
   readFile; fgets in repl); the result NULL or a function of U' *)
Definition compile_spec :=
 DECLARE _compile
 WITH gv : globals, U : universe, sh : share, s : list byte, n : Z, src : val
 PRE [ tptr tschar ]
   PROP (readable_share sh; Zlength s < Int.max_signed) PARAMS (src) GLOBALS (gv)
   SEP (world gv U; cstringn sh s n src)
 POST [ tptr tFunction ] EX U' : universe, EX r : val,
   PROP (grows U U'; null_or U' 3 r) RETURN (r)
   SEP (world gv U'; cstringn sh s n src).

(* ===================== object.c ===================== *)

(* the fields of a freshly allocated object of type k, uninitialised *)
Definition obj_fields_ (k : Z) (p : val) : mpred :=
  match k with
  | 0 => field_at_ Ews tBound (DOT _receiver) p * field_at_ Ews tBound (DOT _method) p
  | 1 => field_at_ Ews tClass (DOT _name) p * field_at_ Ews tClass (DOT _methods) p
  | 2 => field_at_ Ews tClosure (DOT _function) p * field_at_ Ews tClosure (DOT _upvalueCount) p *
         field_at_ Ews tClosure (DOT _upvalues) p * spacer Ews 36 40 p
  | 3 => field_at_ Ews tFunction (DOT _arity) p * field_at_ Ews tFunction (DOT _upvalueCount) p *
         field_at_ Ews tFunction (DOT _name) p * field_at_ Ews tFunction (DOT _chunk) p
  | 4 => field_at_ Ews tInstance (DOT _klass) p * field_at_ Ews tInstance (DOT _fields) p
  | 5 => field_at_ Ews tNative (DOT _function) p
  | 6 => field_at_ Ews tString (DOT _length) p * field_at_ Ews tString (DOT _chars) p *
         field_at_ Ews tString (DOT _hash) p * spacer Ews 20 24 p * spacer Ews 36 40 p
  | _ => field_at_ Ews tUpvalue (DOT _location) p * field_at_ Ews tUpvalue (DOT _closed) p *
         field_at_ Ews tUpvalue (DOT _next) p
  end.

Definition allocateObject_spec :=
 DECLARE _allocateObject
 WITH gv : globals, k : Z, ob : val
 PRE [ tulong, tint ]
   PROP (0 <= k <= 7; is_pointer_or_null ob)
   PARAMS (Vlong (Int64.repr (sizeof (obj_type k))); vint k) GLOBALS (gv)
   SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm))
 POST [ tptr tObj ] EX r : val,
   PROP (isptr r) RETURN (r)
   SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) r (gv _vm);
        malloc_token Ews (tarray (obj_type k) 1) r; data_at Ews tObj (vint k, ob) r;
        obj_fields_ k r).

(* new*: a new object q of kind k at the head of the list, its facts from
   the arguments *)
Definition new_post (gv : globals) (q : val) (k : Z) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  !! (isptr q /\ ~ In q (map fst U)) && vmw gv ((q, k) :: U) L js t stk.

(* Ariadne (objects group): a new object's address must be shown distinct
   from every object of U, so from the lent ones (L), which the callee does
   not hold.  newFunction, newClosure and copyString (allocateString) borrow
   the headers hs of the lent objects (the caller's: a lent function's
   fun_node has it) and give them back; the other constructors are only
   called with nothing lent (L = []). *)
Definition lent_hdrs (hs : list (val * reptype tObj)) : mpred :=
  fold_right sepcon emp (map (fun e => data_at Ews tObj (snd e) (fst e)) hs).

Definition newFunction_spec :=
 DECLARE _newFunction
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      hs : list (val * reptype tObj)
 PRE [ ] PROP (incl L (map fst hs))
   PARAMS () GLOBALS (gv) SEP (vmw gv U L js t stk; lent_hdrs hs)
 POST [ tptr tFunction ] EX q : val,
   PROP (isptr q; ~ In q (map fst U)) RETURN (q)
   SEP (vmw gv ((q, 3) :: U) (q :: L) js t stk;
        fun_node gv ((q, 3) :: U) q 0 0 nullval [] [] 0 nullval nullval [] 0 nullval;
        lent_hdrs hs).

Definition newNative_spec :=
 DECLARE _newNative
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ tptr NativeFnT ] PROP (L = []) PARAMS (gv _clockNative) GLOBALS (gv) SEP (vmw gv U L js t stk)
 POST [ tptr tNative ] EX q : val,
   PROP () RETURN (q) SEP (new_post gv q 5 U L js t stk).

Definition newClass_spec :=
 DECLARE _newClass
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      n : val
 PRE [ tptr tString ] PROP (In (n, 6) U; L = []) PARAMS (n) GLOBALS (gv) SEP (vmw gv U L js t stk)
 POST [ tptr tClass ] EX q : val,
   PROP () RETURN (q) SEP (new_post gv q 1 U L js t stk).

Definition newInstance_spec :=
 DECLARE _newInstance
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      kl : val
 PRE [ tptr tClass ] PROP (In (kl, 1) U; L = []) PARAMS (kl) GLOBALS (gv) SEP (vmw gv U L js t stk)
 POST [ tptr tInstance ] EX q : val,
   PROP () RETURN (q) SEP (new_post gv q 4 U L js t stk).

(* vm_state with its open upvalues os given *)
Definition vm_state_os (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) (os : list (val * Z)) : mpred :=
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val,
    !! (Zlength frs = 64 /\ Zlength js <= 64 /\
        (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
        (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
        Forall (fun j => 0 <= j <= t) js /\
        Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
        In (ini, 6) U /\ U_ok U /\ lent_ok U L /\
        Forall (fun q => ~ In q (map fst os)) L) &&
    data_at Ews tVM (frs, (vint (Zlength js), (stk, (stack_slot gv t, (gl, (st, (ini,
      (head_ptr os, head_ptr U)))))))) (gv _vm) *
    table_at U gl * table_at U st *
    open_chain gv U os (head_ptr os) *
    objlist_l gv U (L ++ map fst os) U.

Lemma vm_state_os_eq : forall gv U L js t stk,
  vm_state gv U L js t stk = EX os : list (val * Z), vm_state_os gv U L js t stk os.
Proof.
  intros. unfold vm_state, vm_state_os. apply pred_ext.
  - Intros frs gl st ini os. Exists os frs gl st ini. entailer!.
  - Intros os frs gl st ini. Exists frs gl st ini os. entailer!.
Qed.

(* an open upvalue for stack slot k, lent out of the list with its fields
   stated and the open upvalues os kept, for captureUpvalue to link into
   the open chain (owner-approved, 2026-12-18) *)
Definition newUpvalue_spec :=
 DECLARE _newUpvalue
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      k : Z, os : list (val * Z), hs : list (val * reptype tObj)
 PRE [ tptr tValue ] PROP (0 <= k < 16384; incl L (map fst hs)) PARAMS (stack_slot gv k) GLOBALS (gv)
   SEP (vm_state_os gv U L js t stk os; lits gv; stdio gv; mem_mgr gv; lent_hdrs hs)
 POST [ tptr tUpvalue ] EX q : val, EX c : reptype tValue,
   PROP (isptr q; ~ In q (map fst U); value_in ((q, 7) :: U) c) RETURN (q)
   SEP (vm_state_os gv ((q, 7) :: U) (q :: L) js t stk os; lits gv; stdio gv; mem_mgr gv; lent_hdrs hs;
        malloc_token Ews (tarray tUpvalue 1) q; data_at Ews tObj (vint 7, head_ptr U) q;
        field_at Ews tUpvalue (DOT _location) (stack_slot gv k) q;
        field_at Ews tUpvalue (DOT _closed) c q;
        field_at Ews tUpvalue (DOT _next) nullval q).

Definition newBoundMethod_spec :=
 DECLARE _newBoundMethod
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      r : val, sh : share, v : reptype tValue, src : option Z, m : val
 PRE [ tptr tValue, tptr tClosure ]
   PROP (readable_share sh; value_in U v; In (m, 2) U; L = []) PARAMS (r; m) GLOBALS (gv)
   SEP (vmw gv U L js t stk; val_arg gv stk sh r v src)
 POST [ tptr tBound ] EX q : val,
   PROP () RETURN (q) SEP (new_post gv q 0 U L js t stk; val_arg gv stk sh r v src).

(* newClosure reads the function's upvalueCount: the caller lends f *)
Definition newClosure_spec :=
 DECLARE _newClosure
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      f : val, sh : share, n : Z, hs : list (val * reptype tObj)
 PRE [ tptr tFunction ]
   PROP (readable_share sh; In (f, 3) U; 0 <= n <= 256; incl L (map fst hs))
   PARAMS (f) GLOBALS (gv)
   SEP (vmw gv U L js t stk; field_at sh tFunction (DOT _upvalueCount) (vint n) f;
        lent_hdrs hs)
 POST [ tptr tClosure ] EX q : val,
   PROP () RETURN (q)
   SEP (new_post gv q 2 U L js t stk; field_at sh tFunction (DOT _upvalueCount) (vint n) f;
        lent_hdrs hs).

(* the VM, or (ni = true) the VM while initVM sets vm.initString up *)
Definition vmw_ni (ni : bool) (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  if ni then vmw0 gv U L js t stk else vmw gv U L js t stk.

Lemma vmw_ni_false : forall gv U L js t stk, vmw gv U L js t stk |-- vmw_ni false gv U L js t stk.
Proof. intros. apply derives_refl. Qed.
Lemma vmw_ni_false' : forall gv U L js t stk, vmw_ni false gv U L js t stk |-- vmw gv U L js t stk.
Proof. intros. apply derives_refl. Qed.
Lemma vmw_ni_true : forall gv U L js t stk, vmw0 gv U L js t stk |-- vmw_ni true gv U L js t stk.
Proof. intros. apply derives_refl. Qed.
Lemma vmw_ni_true' : forall gv U L js t stk, vmw_ni true gv U L js t stk |-- vmw0 gv U L js t stk.
Proof. intros. apply derives_refl. Qed.

(* around a call with ni = false: the caller's vmw to vmw_ni false, and back *)
Ltac ni_pre := match goal with |- context [vmw ?g ?U ?L ?js ?t ?s] =>
  sep_apply (vmw_ni_false g U L js t s) end.
Ltac ni_post := match goal with |- context [vmw_ni false ?g ?U ?L ?js ?t ?s] =>
  sep_apply (vmw_ni_false' g U L js t s) end.

(* allocateString owns chars; it pushes the string while interning it
   (ni = true: inside initVM, where no push may overflow) *)
Definition allocateString_spec :=
 DECLARE _allocateString
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      c : val, bs : list byte, h : int, hs : list (val * reptype tObj), ni : bool
 PRE [ tptr tschar, tint, tuint ]
   PROP (~ In Byte.zero bs; Zlength bs < Int.max_signed; trace_ok js L; incl L (map fst hs);
         ni = true -> t < 16384)
   PARAMS (c; vint (Zlength bs); Vint h) GLOBALS (gv)
   SEP (vmw_ni ni gv U L js t stk; malloc_token Ews (tarray tschar (Zlength bs + 1)) c;
        data_at Ews (tarray tschar (Zlength bs + 1)) (map Vbyte (bs ++ [Byte.zero])) c;
        lent_hdrs hs)
 POST [ tptr tString ] EX q : val, EX stk' : list (reptype tValue),
   PROP (isptr q; ~ In q (map fst U)) RETURN (q)
   SEP (vmw_ni ni gv ((q, 6) :: U) L js t stk'; lent_hdrs hs).

Definition hashString_spec :=
 DECLARE _hashString
 WITH sh : share, key : val, bs : list byte, len : Z
 PRE [ tptr tschar, tint ]
   PROP (readable_share sh; 0 <= len <= Zlength bs; Zlength bs <= Int.max_signed)
   PARAMS (key; vint len)
   SEP (data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) key)
 POST [ tuint ] EX h : int,
   PROP () RETURN (Vint h)
   SEP (data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) key).

Definition takeString_spec :=
 DECLARE _takeString
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      c : val, bs : list byte
 PRE [ tptr tschar, tint ]
   PROP (~ In Byte.zero bs; Zlength bs < Int.max_signed; trace_ok js L; L = [])
   PARAMS (c; vint (Zlength bs)) GLOBALS (gv)
   SEP (vmw gv U L js t stk; malloc_token Ews (tarray tschar (Zlength bs + 1)) c;
        data_at Ews (tarray tschar (Zlength bs + 1)) (map Vbyte (bs ++ [Byte.zero])) c)
 POST [ tptr tString ] EX U' : universe, EX q : val, EX stk' : list (reptype tValue),
   PROP (grows U U'; In (q, 6) U') RETURN (q) SEP (vmw gv U' L js t stk').

(* copyString(chars, length): chars a literal of the program (lit: "init",
   "clock", "this", "super") or the caller's (the source); initVM calls it
   before vm.initString is set (ni = true), where no push may overflow *)
Definition copyString_spec :=
 DECLARE _copyString
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      c : val, shc : share, bs : list byte, lit : bool, hs : list (val * reptype tObj),
      ni : bool
 PRE [ tptr tschar, tint ]
   PROP (readable_share shc; ~ In Byte.zero bs; Zlength bs < Int.max_signed; trace_ok js L;
         lit = true -> is_lit gv c bs; incl L (map fst hs); ni = true -> t < 16384)
   PARAMS (c; vint (Zlength bs)) GLOBALS (gv)
   SEP (vmw_ni ni gv U L js t stk;
        if lit then emp else data_at shc (tarray tschar (Zlength bs)) (map Vbyte bs) c;
        lent_hdrs hs)
 POST [ tptr tString ] EX U' : universe, EX q : val, EX stk' : list (reptype tValue),
   PROP (grows U U'; In (q, 6) U') RETURN (q)
   SEP (vmw_ni ni gv U' L js t stk';
        if lit then emp else data_at shc (tarray tschar (Zlength bs)) (map Vbyte bs) c;
        lent_hdrs hs).

Definition printFunction_spec :=
 DECLARE _printFunction
 WITH gv : globals, f : val, shf : share, nm : val, shn : share,
      ho : reptype tObj, ln : val, cs : val, hs : val, s : list byte
 PRE [ tptr tFunction ]
   PROP (readable_share shf; readable_share shn) PARAMS (f) GLOBALS (gv)
   SEP (field_at shf tFunction (DOT _name) nm f;
        if eq_dec nm nullval then emp
        else data_at shn tString (ho, (ln, (cs, hs))) nm * cstring shn s cs;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        cstring Ers (bytes_of [60;115;99;114;105;112;116;62]) (gv ___stringlit_56);
        cstring Ers (bytes_of [60;102;110;32]) (gv ___stringlit_57);
        cstring Ers (bytes_of [62]) (gv ___stringlit_58))
 POST [ tvoid ] PROP () RETURN ()
   SEP (field_at shf tFunction (DOT _name) nm f;
        if eq_dec nm nullval then emp
        else data_at shn tString (ho, (ln, (cs, hs))) nm * cstring shn s cs;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        cstring Ers (bytes_of [60;115;99;114;105;112;116;62]) (gv ___stringlit_56);
        cstring Ers (bytes_of [60;102;110;32]) (gv ___stringlit_57);
        cstring Ers (bytes_of [62]) (gv ___stringlit_58)).

(* printObject: an object value of U, nothing lent *)
Definition printObject_spec :=
 DECLARE _printObject
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue),
      vp : val, sh : share, v : reptype tValue, src : option Z, k : Z
 PRE [ tptr tValue ] PROP (readable_share sh; obj_val U k v) PARAMS (vp) GLOBALS (gv)
   SEP (vmw gv U [] js t stk; val_arg gv stk sh vp v src)
 POST [ tvoid ] PROP () RETURN ()
   SEP (vmw gv U [] js t stk; val_arg gv stk sh vp v src).

Definition freeObject_spec :=
 DECLARE _freeObject
 WITH gv : globals, U : universe, o : val, k : Z, nx : val
 PRE [ tptr tObj ]
   PROP (0 <= k <= 7) PARAMS (o) GLOBALS (gv)
   SEP (mem_mgr gv; malloc_token Ews (tarray (obj_type k) 1) o;
        data_at Ews tObj (vint k, nx) o; obj_body gv U k o)
 POST [ tvoid ] PROP () RETURN () SEP (mem_mgr gv).

(* Ariadne (objects group): U_ok U, as freeObject needs each kind in 0..7
   (a node of kind 8 fits objlist_l, but the switch would not free it) *)
Definition freeObjects_spec :=
 DECLARE _freeObjects
 WITH gv : globals, U : universe
 PRE [ ] PROP (U_ok U) PARAMS () GLOBALS (gv)
   SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm);
        objlist_l gv U [] U)
 POST [ tvoid ] PROP () RETURN ()
   SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) (head_ptr U) (gv _vm)).

(* ===================== scanner.c ===================== *)

Definition copyToken_spec :=
 DECLARE _copyToken
 WITH sh : share, dst : val, src : val, t : reptype tToken
 PRE [ tptr tToken, tptr tToken ]
   PROP (readable_share sh;
         match t with (ty, (st, (len, ln))) =>
           tc_val tint ty /\ tc_val (tptr tschar) st /\ tc_val tint len /\ tc_val tint ln end)
   PARAMS (dst; src)
   SEP (data_at_ Ews tToken dst; data_at sh tToken t src)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at Ews tToken t dst; data_at sh tToken t src).

Definition initScanner_spec :=
 DECLARE _initScanner
 WITH gv : globals, src : val
 PRE [ tptr tschar ]
   PROP (isptr src) PARAMS (src) GLOBALS (gv)
   SEP (data_at_ Ews tScanner (gv _scanner))
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (scanner_at gv src 0 0 1).

Definition digitb (c : byte) : bool :=
  (48 <=? Byte.signed c) && (Byte.signed c <=? 57).
Definition alphab (c : byte) : bool :=
  ((97 <=? Byte.signed c) && (Byte.signed c <=? 122)) ||
  ((65 <=? Byte.signed c) && (Byte.signed c <=? 90)) ||
  (Byte.signed c =? 95).

Definition isAlpha_spec :=
 DECLARE _isAlpha
 WITH c : byte
 PRE [ tschar ] PROP () PARAMS (Vbyte c) SEP ()
 POST [ tbool ] PROP () RETURN (Val.of_bool (alphab c)) SEP ().

Definition isDigit_spec :=
 DECLARE _isDigit
 WITH c : byte
 PRE [ tschar ] PROP () PARAMS (Vbyte c) SEP ()
 POST [ tbool ] PROP () RETURN (Val.of_bool (digitb c)) SEP ().

Definition isAtEnd_spec :=
 DECLARE _isAtEnd
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; scanner_ok s i j line) PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (Z.eqb j (Zlength s)))
   SEP (scanner_at gv base i j line; cstring sh s base).

Definition scanAdvance_spec :=
 DECLARE _scanAdvance
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; 0 <= i <= j; j < Zlength s; Zlength s < Int.max_signed)
   PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tschar ]
   PROP () RETURN (Vbyte (Znth j s))
   SEP (scanner_at gv base i (j + 1) line; cstring sh s base).

Definition scanPeek_spec :=
 DECLARE _scanPeek
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; scanner_ok s i j line) PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tschar ]
   PROP () RETURN (Vbyte (char_at s j))
   SEP (scanner_at gv base i j line; cstring sh s base).

Definition peekNext_spec :=
 DECLARE _peekNext
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; scanner_ok s i j line) PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tschar ]
   PROP () RETURN (Vbyte (if Z.eqb j (Zlength s) then Byte.zero else char_at s (j + 1)))
   SEP (scanner_at gv base i j line; cstring sh s base).

Definition scanMatch_spec :=
 DECLARE _scanMatch
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z, c : byte
 PRE [ tschar ]
   PROP (readable_share sh; scanner_ok s i j line) PARAMS (Vbyte c) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tbool ] EX b : bool,
   PROP (b = true -> j < Zlength s)
   RETURN (Val.of_bool b)
   SEP (scanner_at gv base i (if b then j + 1 else j) line; cstring sh s base).

Definition makeToken_spec :=
 DECLARE _makeToken
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z,
      t : val, ty : Z
 PRE [ tptr tToken, tint ]
   PROP (readable_share sh; scanner_ok s i j line; Int.min_signed <= ty <= Int.max_signed)
   PARAMS (t; vint ty) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base; data_at_ Ews tToken t)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (scanner_at gv base i j line; cstring sh s base;
        data_at Ews tToken (vint ty, (offset_val i base, (vint (j - i), vint line))) t).

Definition errorToken_spec :=
 DECLARE _errorToken
 WITH gv : globals, base : val, i : Z, j : Z, line : Z,
      t : val, shm : share, m : list byte, mp : val
 PRE [ tptr tToken, tptr tschar ]
   PROP (readable_share shm; Zlength m <= Int.max_signed)
   PARAMS (t; mp) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring shm m mp; data_at_ Ews tToken t)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (scanner_at gv base i j line; cstring shm m mp;
        data_at Ews tToken (vint 38, (mp, (vint (Zlength m), vint line))) t).

Definition skipWhitespace_spec :=
 DECLARE _skipWhitespace
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; scanner_ok s i j line) PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base)
 POST [ tvoid ] EX j' : Z, EX line' : Z,
   PROP (scanner_ok s i j' line'; j <= j') RETURN ()
   SEP (scanner_at gv base i j' line'; cstring sh s base).

Definition checkKeyword_spec :=
 DECLARE _checkKeyword
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z,
      st : Z, len : Z, shk : share, kw : list byte, rp : val, ty : Z
 PRE [ tint, tint, tptr tschar, tint ]
   PROP (readable_share sh; readable_share shk; scanner_ok s i j line;
         0 <= st <= 8; Zlength kw = len; 0 <= len <= 8; Int.min_signed <= ty <= Int.max_signed)
   PARAMS (vint st; vint len; rp; vint ty) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base; cstring shk kw rp)
 POST [ tint ] EX r : Z,
   PROP (r = ty \/ r = 19) RETURN (vint r)
   SEP (scanner_at gv base i j line; cstring sh s base; cstring shk kw rp).

Definition identifierType_spec :=
 DECLARE _identifierType
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z
 PRE [ ]
   PROP (readable_share sh; scanner_ok s i j line; i < j) PARAMS () GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv)
 POST [ tint ] EX r : Z,
   PROP (r = 19 \/ 22 <= r <= 37) RETURN (vint r)
   SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv).

(* identifier, scanNumber, scanString: the lexeme from start i (its first
   character consumed); the token as tok_at says *)
Definition scantok_spec (f : ident) :=
 DECLARE f
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z,
      t : val, sh76 : share, m76 : list byte, sh77 : share, m77 : list byte
 PRE [ tptr tToken ]
   PROP (readable_share sh; scanner_ok s i j line; i < j;
         readable_share sh76; Zlength m76 <= Int.max_signed;
         readable_share sh77; Zlength m77 <= Int.max_signed)
   PARAMS (t) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at_ Ews tToken t)
 POST [ tvoid ] EX j' : Z, EX line' : Z, EX tv : reptype tToken,
   PROP (scanner_ok s i j' line'; j <= j';
         m76 = bytes_of [85;110;116;101;114;109;105;110;97;116;101;100;32;
                         115;116;114;105;110;103;46] ->
         m77 = bytes_of [85;110;101;120;112;101;99;116;101;100;32;
                         99;104;97;114;97;99;116;101;114;46] ->
         tok_at gv base i j' tv)
   RETURN ()
   SEP (scanner_at gv base i j' line'; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at Ews tToken tv t).

Definition identifier_spec := scantok_spec _identifier.
Definition scanNumber_spec := scantok_spec _scanNumber.
Definition scanString_spec := scantok_spec _scanString.

(* scanToken: the next token, from the new start i' >= j *)
Definition scanToken_spec :=
 DECLARE _scanToken
 WITH gv : globals, sh : share, s : list byte, base : val, i : Z, j : Z, line : Z,
      t : val, sh76 : share, m76 : list byte, sh77 : share, m77 : list byte
 PRE [ tptr tToken ]
   PROP (readable_share sh; scanner_ok s i j line;
         readable_share sh76; Zlength m76 <= Int.max_signed;
         readable_share sh77; Zlength m77 <= Int.max_signed)
   PARAMS (t) GLOBALS (gv)
   SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at_ Ews tToken t)
 POST [ tvoid ] EX i' : Z, EX j' : Z, EX line' : Z, EX tv : reptype tToken,
   PROP (scanner_ok s i' j' line'; j <= i';
         m76 = bytes_of [85;110;116;101;114;109;105;110;97;116;101;100;32;
                         115;116;114;105;110;103;46] ->
         m77 = bytes_of [85;110;101;120;112;101;99;116;101;100;32;
                         99;104;97;114;97;99;116;101;114;46] ->
         tok_at gv base i' j' tv)
   RETURN ()
   SEP (scanner_at gv base i' j' line'; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at Ews tToken tv t).

(* ===================== table.c ===================== *)

(* the table functions read keys (strings, never lent) from the list *)
Definition initTable_spec :=
 DECLARE _initTable
 WITH p : val
 PRE [ tptr tTable ] PROP () PARAMS (p) SEP (data_at_ Ews tTable p)
 POST [ tvoid ] PROP () RETURN () SEP (data_at Ews tTable (table_val 0 0 nullval) p).

Definition freeTable_spec :=
 DECLARE _freeTable
 WITH p : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val, gv : globals
 PRE [ tptr tTable ] PROP () PARAMS (p) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt cap e) p; table_heap cap es e)
 POST [ tvoid ] PROP () RETURN ()
   SEP (mem_mgr gv; data_at Ews tTable (table_val 0 0 nullval) p).

Definition findEntry_spec :=
 DECLARE _findEntry
 WITH sh : share, e : val, cap : Z, es : list (reptype tEntry), key : val,
      gv : globals, U : universe, L : list val
 PRE [ tptr tEntry, tint, tptr tString ]
   PROP (readable_share sh; 0 < cap <= Int.max_signed; Zlength es = cap;
         Forall (entry_in U) es; In (key, 6) U; lent_ok U L; U_ok U)
   PARAMS (e; vint cap; key)
   SEP (data_at sh (tarray tEntry cap) es e; objlist_l gv U L U)
 POST [ tptr tEntry ] EX i : Z,
   PROP (0 <= i < cap; fst (Znth i es) = nullval \/ fst (Znth i es) = key)
   RETURN (field_address (tarray tEntry cap) (SUB i) e)
   SEP (data_at sh (tarray tEntry cap) es e; objlist_l gv U L U).

Definition tableGet_spec :=
 DECLARE _tableGet
 WITH sht : share, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, gv : globals, U : universe, L : list val, vp : val
 PRE [ tptr tTable, tptr tString, tptr tValue ]
   PROP (readable_share sht; table_in U cnt cap es; In (key, 6) U; lent_ok U L; U_ok U)
   PARAMS (t; key; vp)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist_l gv U L U; data_at_ Ews tValue vp)
 POST [ tbool ] EX b : bool, EX v : reptype tValue,
   PROP (b = true -> value_in U v; b = true -> In (key, v) es) RETURN (Val.of_bool b)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist_l gv U L U; if b then data_at Ews tValue v vp else data_at_ Ews tValue vp).

Definition tableDelete_spec :=
 DECLARE _tableDelete
 WITH t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, gv : globals, U : universe, L : list val
 PRE [ tptr tTable, tptr tString ]
   PROP (table_in U cnt cap es; In (key, 6) U; lent_ok U L; U_ok U)
   PARAMS (t; key)
   SEP (data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e; objlist_l gv U L U)
 POST [ tbool ] EX b : bool, EX es' : list (reptype tEntry),
   PROP (table_in U cnt cap es') RETURN (Val.of_bool b)
   SEP (data_at Ews tTable (table_val cnt cap e) t; table_heap cap es' e; objlist_l gv U L U).

Definition adjustCapacity_spec :=
 DECLARE _adjustCapacity
 WITH gv : globals, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      U : universe, L : list val, c : Z
 PRE [ tptr tTable, tint ]
   PROP (0 < c <= MAXCAP; cap < c; table_in U cnt cap es; lent_ok U L; U_ok U)
   PARAMS (t; vint c) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist_l gv U L U)
 POST [ tvoid ] EX cnt' : Z, EX es' : list (reptype tEntry), EX e' : val,
   PROP (cnt' <= cap; table_in U cnt' c es';
         forall x, In x es' -> fst x <> nullval -> In x es) RETURN ()
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt' c e') t; table_heap c es' e';
        objlist_l gv U L U).

Definition tableSet_spec :=
 DECLARE _tableSet
 WITH gv : globals, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, U : universe, L : list val, shv : share, vp : val, v : reptype tValue
 PRE [ tptr tTable, tptr tString, tptr tValue ]
   PROP (readable_share shv; value_in U v; table_in U cnt cap es; In (key, 6) U;
         lent_ok U L; U_ok U)
   PARAMS (t; key; vp) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist_l gv U L U; data_at shv tValue v vp)
 POST [ tbool ] EX b : bool, EX cnt' : Z, EX cap' : Z, EX es' : list (reptype tEntry), EX e' : val,
   PROP (cap <= cap'; table_in U cnt' cap' es';
         forall x, In x es' -> fst x <> nullval -> In x es \/ x = (key, v))
   RETURN (Val.of_bool b)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt' cap' e') t; table_heap cap' es' e';
        objlist_l gv U L U; data_at shv tValue v vp).

(* from and to: two distinct tables (OP_INHERIT: two classes) *)
Definition tableAddAll_spec :=
 DECLARE _tableAddAll
 WITH gv : globals, a : val, cnta : Z, capa : Z, esa : list (reptype tEntry), ea : val,
      b : val, cntb : Z, capb : Z, esb : list (reptype tEntry), eb : val,
      U : universe, L : list val
 PRE [ tptr tTable, tptr tTable ]
   PROP (table_in U cnta capa esa; table_in U cntb capb esb; lent_ok U L; U_ok U)
   PARAMS (a; b) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnta capa ea) a; table_heap capa esa ea;
        data_at Ews tTable (table_val cntb capb eb) b; table_heap capb esb eb;
        objlist_l gv U L U)
 POST [ tvoid ] EX cnt' : Z, EX cap' : Z, EX es' : list (reptype tEntry), EX e' : val,
   PROP (table_in U cnt' cap' es';
         forall x, In x es' -> fst x <> nullval -> In x esb \/ In x esa) RETURN ()
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnta capa ea) a; table_heap capa esa ea;
        data_at Ews tTable (table_val cnt' cap' e') b; table_heap cap' es' e';
        objlist_l gv U L U).

(* looks up an interned string with the given bytes and hash *)
Definition tableFindString_spec :=
 DECLARE _tableFindString
 WITH gv : globals, t : val, sht : share, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      U : universe, L : list val, c : val, shc : share, b : list byte, h : int
 PRE [ tptr tTable, tptr tschar, tint, tuint ]
   PROP (readable_share sht; readable_share shc; Zlength b <= Int.max_signed;
         table_in U cnt cap es; lent_ok U L; U_ok U)
   PARAMS (t; c; vint (Zlength b); Vint h) GLOBALS (gv)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e; objlist_l gv U L U;
        data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)
 POST [ tptr tString ] EX r : val,
   PROP (null_or U 6 r)
   RETURN (r)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e; objlist_l gv U L U;
        data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c).

(* ===================== vm.c ===================== *)

Definition clockNative_spec :=
 DECLARE _clockNative
 WITH n : val, args : val, res : val
 PRE [ tint, tptr tValue, tptr tValue ]
   PROP (tc_val tint n) PARAMS (n; args; res) SEP (data_at_ Ews tValue res)
 POST [ tvoid ] EX f : float,
   PROP () RETURN ()
   SEP (data_at Ews tValue (vint 2, (Vint Int.zero, (Vfloat f, nullval))) res).

Definition resetStack_spec :=
 DECLARE _resetStack
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (field_at_ Ews tVM (DOT _stackTop) (gv _vm);
        field_at_ Ews tVM (DOT _frameCount) (gv _vm);
        field_at_ Ews tVM (DOT _openUpvalues) (gv _vm))
 POST [ tvoid ] PROP () RETURN ()
   SEP (field_at Ews tVM (DOT _stackTop) (field_address tVM (DOT _stack) (gv _vm)) (gv _vm);
        field_at Ews tVM (DOT _frameCount) (vint 0) (gv _vm);
        field_at Ews tVM (DOT _openUpvalues) nullval (gv _vm)).

(* errorTrace: the stack trace, then resetStack (no frame, the open
   upvalues dropped) *)
Definition errorTrace_spec :=
 DECLARE _errorTrace
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ ] PROP (trace_ok js L) PARAMS () GLOBALS (gv) SEP (vmw gv U L js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U L [] 0 stk).

(* the message a literal *)
Definition runtimeError_spec :=
 DECLARE _runtimeError
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      m : val, ms : list byte
 PRE [ tptr tschar ] PROP (is_lit gv m ms; trace_ok js L) PARAMS (m) GLOBALS (gv)
   SEP (vmw gv U L js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U L [] 0 stk).

Definition nameError_spec :=
 DECLARE _nameError
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      m : val, ms : list byte, n : val
 PRE [ tptr tschar, tptr tString ]
   PROP (is_lit gv m ms; trace_ok js L; In (n, 6) U) PARAMS (m; n) GLOBALS (gv)
   SEP (vmw gv U L js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U L [] 0 stk).

Definition arityError_spec :=
 DECLARE _arityError
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      a : Z, n : Z
 PRE [ tint, tint ]
   PROP (Int.min_signed <= a <= Int.max_signed; Int.min_signed <= n <= Int.max_signed;
         trace_ok js L)
   PARAMS (vint a; vint n) GLOBALS (gv)
   SEP (vmw gv U L js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U L [] 0 stk).

(* defineNative("clock", clockNative), from initVM *)
Definition defineNative_spec :=
 DECLARE _defineNative
 WITH gv : globals, U : universe, t : Z, stk : list (reptype tValue)
 PRE [ tptr tschar, tptr NativeFnT ] PROP (t = 0)
   PARAMS (gv ___stringlit_88; gv _clockNative) GLOBALS (gv)
   SEP (vmw gv U [] [] t stk)
 POST [ tvoid ] EX U' : universe, EX stk' : list (reptype tValue),
   PROP (grows U U') RETURN () SEP (vmw gv U' [] [] t stk').

(* initVM: vm as the program starts (zero: every stack slot a Value) *)
Definition initVM_spec :=
 DECLARE _initVM
 WITH gv : globals, v : reptype tVM
 PRE [ ]
   PROP (Zlength (fst (snd (snd v))) = 16384; Forall (value_in []) (fst (snd (snd v))))
   PARAMS () GLOBALS (gv)
   SEP (data_at Ews tVM v (gv _vm); lits gv; stdio gv; mem_mgr gv)
 POST [ tvoid ] EX U : universe, EX stk : list (reptype tValue),
   PROP () RETURN () SEP (vmw gv U [] [] 0 stk).

Definition freeVM_spec :=
 DECLARE _freeVM
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (vmw gv U [] js t stk)
 POST [ tvoid ] EX v : reptype tVM, PROP () RETURN ()
   SEP (data_at Ews tVM v (gv _vm); lits gv; stdio gv; mem_mgr gv).

(* push's source (owner-approved, 2026-12-11): stack slot k (Some k), or
   a cell that R, which the caller keeps, holds with value v (None): a
   cell of the caller's own, or one inside an object the caller has lent
   out of the list (OP_CONSTANT: a constant of the frame's function;
   OP_GET_UPVALUE: a closed upvalue's closed field). *)
Definition push_src (gv : globals) (stk : list (reptype tValue)) (sh : share)
    (vp : val) (v : reptype tValue) (src : option Z) (R : mpred) : Prop :=
  match src with
  | None => R |-- data_at sh tValue v vp * (data_at sh tValue v vp -* R)
  | Some k => vp = stack_slot gv k /\ 0 <= k < 16384 /\ v = Znth k stk
  end.

(* on overflow, push reports the error: the VM with R holds the VM with
   the objects L0 lent, for the trace *)
Definition push_frame (gv : globals) (U : universe) (L L0 : list val) (js : list Z) (t : Z)
    (stk : list (reptype tValue)) (R : mpred) : Prop :=
  vmw gv U L js t stk * R |-- vmw gv U L0 js t stk * TT.

Lemma push_src_cell : forall gv stk sh vp v,
  push_src gv stk sh vp v None (data_at sh tValue v vp).
Proof.
  intros. unfold push_src. rewrite <- (sepcon_emp (data_at sh tValue v vp)) at 1.
  apply sepcon_derives; [apply derives_refl|].
  rewrite <- wand_sepcon_adjoint. rewrite emp_sepcon. apply derives_refl.
Qed.

Lemma push_src_slot : forall gv stk sh k R, 0 <= k < 16384 ->
  push_src gv stk sh (stack_slot gv k) (Znth k stk) (Some k) R.
Proof. intros. unfold push_src. auto. Qed.

Lemma push_frame_same : forall gv U L js t stk R, push_frame gv U L L js t stk R.
Proof. intros. unfold push_frame. apply sepcon_derives; [apply derives_refl | apply TT_right]. Qed.

(* the side conditions of a push of a caller's own cell, nothing lent away *)
Ltac push_side := repeat match goal with |- _ /\ _ => split end;
  try apply push_src_cell; try apply push_frame_same;
  try (left; reflexivity); try (right; reflexivity); try assumption;
  try (let Hni := fresh in intro Hni; discriminate Hni).

(* what the caller lends push (a WITH cannot hold an mpred): an object
   it has lent out of the list (lq = Some (q, k)), else its own cell
   (src = None) or nothing (a stack slot) *)
Definition push_res (gv : globals) (U : universe) (sh : share) (vp : val) (v : reptype tValue)
    (src : option Z) (lq : option (val * Z)) : mpred :=
  match lq with
  | Some (q, k) => (data_at sh tValue v vp * (data_at sh tValue v vp -* node gv U q k (next_of q U)))%logic
  | None => match src with None => data_at sh tValue v vp | Some _ => emp end
  end.

(* what push gives back (no wand, for leak freedom): the lent object's
   node itself, else as push_res *)
Definition push_post (gv : globals) (U : universe) (sh : share) (vp : val) (v : reptype tValue)
    (src : option Z) (lq : option (val * Z)) : mpred :=
  match lq with
  | Some (q, k) => node gv U q k (next_of q U)
  | None => match src with None => data_at sh tValue v vp | Some _ => emp end
  end.

Lemma push_res_post : forall gv U sh vp v src lq,
  push_res gv U sh vp v src lq |-- push_post gv U sh vp v src lq.
Proof.
  intros. unfold push_res, push_post. destruct lq as [[q k]|].
  - apply modus_ponens_wand.
  - apply derives_refl.
Qed.

Lemma push_res_cell : forall gv U sh vp v,
  data_at sh tValue v vp |-- push_res gv U sh vp v None None.
Proof. intros. apply derives_refl. Qed.

Lemma push_res_cell' : forall gv U sh vp v,
  push_post gv U sh vp v None None |-- data_at sh tValue v vp.
Proof. intros. apply derives_refl. Qed.

(* push: stack overflow is a runtime error and exit(70); ni = true: the
   VM inside initVM (vm.initString maybe NULL), where push cannot overflow *)
Definition push_spec :=
 DECLARE _push
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      vp : val, sh : share, v : reptype tValue, src : option Z, lq : option (val * Z),
      L0 : list val, ni : bool
 PRE [ tptr tValue ]
   PROP (readable_share sh; value_in U v; trace_ok js L0;
         push_src gv stk sh vp v src (push_res gv U sh vp v src lq);
         push_frame gv U L L0 js t stk (push_res gv U sh vp v src lq);
         ni = true -> t < 16384)
   PARAMS (vp) GLOBALS (gv)
   SEP (vmw_ni ni gv U L js t stk; push_res gv U sh vp v src lq)
 POST [ tvoid ] PROP (t < 16384) RETURN ()
   SEP (vmw_ni ni gv U L js (t + 1) (upd_Znth t stk v); push_post gv U sh vp v src lq).

Definition pop_spec :=
 DECLARE _pop
 WITH gv : globals, st : val
 PRE [ ] PROP (isptr st) PARAMS () GLOBALS (gv)
   SEP (field_at Ews tVM (DOT _stackTop) st (gv _vm))
 POST [ tptr tValue ] PROP ()
   RETURN (offset_val (- sizeof tValue) st)
   SEP (field_at Ews tVM (DOT _stackTop) (offset_val (- sizeof tValue) st) (gv _vm)).

Definition peek_spec :=
 DECLARE _peek
 WITH gv : globals, d : Z, st : val
 PRE [ tint ] PROP (isptr st; 0 <= d <= Int.max_signed - 1) PARAMS (vint d) GLOBALS (gv)
   SEP (field_at Ews tVM (DOT _stackTop) st (gv _vm))
 POST [ tptr tValue ] PROP ()
   RETURN (offset_val (- (1 + d) * sizeof tValue) st)
   SEP (field_at Ews tVM (DOT _stackTop) st (gv _vm)).

(* call(closure, argCount): checks the arity and the frame count (an error
   resets the stack); the new frame's slots are the callee and arguments,
   at or above every frame's *)
Definition call_spec :=
 DECLARE _call
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue),
      cl : val, a : Z
 PRE [ tptr tClosure, tint ]
   PROP (In (cl, 2) U; 0 <= a <= 255; 0 <= t - a - 1; Forall (fun j => j <= t - a - 1) js)
   PARAMS (cl; vint a) GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tbool ] EX b : bool,
   PROP () RETURN (Val.of_bool b)
   SEP (if b then vmw gv U [] (js ++ [t - a - 1]) t stk else vmw gv U [] [] 0 stk).

(* the result b of a call instruction from frames js: frames pushed on js
   (b = true; a native call pushes none), or the stack reset (b = false:
   no frame left, owner-approved, 2026-12-11) *)
Definition call_post (gv : globals) (U : universe) (js : list Z) (b : bool) : mpred :=
  EX U' : universe, EX js' : list Z, EX t' : Z, EX stk' : list (reptype tValue),
    !! (grows U U' /\ (if b then exists l, js' = js ++ l else js' = [])) &&
    vmw gv U' [] js' t' stk'.

(* the callee: a pointer to a value equal to stack[t - a - 1], the slot
   itself (peek(argCount)) or a copy (invoke's field value),
   owner-approved, 2026-12-11 *)
Definition callValue_spec :=
 DECLARE _callValue
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue), a : Z,
      cp : val, sh : share, src : option Z
 PRE [ tptr tValue, tint ]
   PROP (0 <= a <= 255; 0 <= t - a - 1; Forall (fun j => j <= t - a - 1) js;
         readable_share sh)
   PARAMS (cp; vint a) GLOBALS (gv)
   SEP (vmw gv U [] js t stk; val_arg gv stk sh cp (Znth (t - a - 1) stk) src)
 POST [ tbool ] EX b : bool, PROP () RETURN (Val.of_bool b)
   SEP (call_post gv U js b; val_arg gv stk sh cp (Znth (t - a - 1) stk) src).

Definition invokeFromClass_spec :=
 DECLARE _invokeFromClass
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue),
      k : val, nm : val, a : Z
 PRE [ tptr tClass, tptr tString, tint ]
   PROP (In (k, 1) U; In (nm, 6) U; 0 <= a <= 255; 0 <= t - a - 1;
         Forall (fun j => j <= t - a - 1) js)
   PARAMS (k; nm; vint a) GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tbool ] EX b : bool, PROP () RETURN (Val.of_bool b) SEP (call_post gv U js b).

Definition invoke_spec :=
 DECLARE _invoke
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue),
      nm : val, a : Z
 PRE [ tptr tString, tint ]
   PROP (In (nm, 6) U; 0 <= a <= 255; 0 <= t - a - 1; Forall (fun j => j <= t - a - 1) js)
   PARAMS (nm; vint a) GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tbool ] EX b : bool, PROP () RETURN (Val.of_bool b) SEP (call_post gv U js b).

(* bindMethod: replaces the receiver (the top of the stack) by a bound
   method, or reports the name *)
Definition bindMethod_spec :=
 DECLARE _bindMethod
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue),
      k : val, nm : val
 PRE [ tptr tClass, tptr tString ]
   PROP (In (k, 1) U; In (nm, 6) U; 1 <= t; Forall (fun j => j <= t - 1) js)
   PARAMS (k; nm) GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tbool ] EX b : bool, EX U' : universe, EX stk' : list (reptype tValue),
   PROP (grows U U') RETURN (Val.of_bool b)
   SEP (if b then vmw gv U' [] js t stk' else vmw gv U' [] [] 0 stk').

(* captureUpvalue(&stack[k]): the open upvalue of that slot *)
Definition captureUpvalue_spec :=
 DECLARE _captureUpvalue
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue), k : Z,
      L : list val, hs : list (val * reptype tObj)
 PRE [ tptr tValue ] PROP (0 <= k < 16384; incl L (map fst hs)) PARAMS (stack_slot gv k) GLOBALS (gv)
   SEP (vmw gv U L js t stk; lent_hdrs hs)
 POST [ tptr tUpvalue ] EX U' : universe, EX r : val,
   PROP (grows U U'; In (r, 7) U') RETURN (r) SEP (vmw gv U' L js t stk; lent_hdrs hs).

(* closeUpvalues(&stack[k]): closes the open upvalues at or above slot k *)
Definition closeUpvalues_spec :=
 DECLARE _closeUpvalues
 WITH gv : globals, U : universe, L : list val, js : list Z, t : Z, stk : list (reptype tValue),
      k : Z
 PRE [ tptr tValue ] PROP (0 <= k <= 16384) PARAMS (stack_slot gv k) GLOBALS (gv)
   SEP (vmw gv U L js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U L js t stk).

(* defineMethod(name): the closure on top, the class below it *)
Definition defineMethod_spec :=
 DECLARE _defineMethod
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue), nm : val
 PRE [ tptr tString ]
   PROP (In (nm, 6) U; 2 <= t; Forall (fun j => j <= t - 1) js;
         obj_val U 2 (Znth (t - 1) stk); obj_val U 1 (Znth (t - 2) stk))
   PARAMS (nm) GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tvoid ] PROP () RETURN () SEP (vmw gv U [] js (t - 1) stk).

Definition isFalsey_spec :=
 DECLARE _isFalsey
 WITH sh : share, vp : val, v : reptype tValue
 PRE [ tptr tValue ]
   PROP (readable_share sh; value_ok v) PARAMS (vp) SEP (data_at sh tValue v vp)
 POST [ tbool ] EX b : bool,
   PROP () RETURN (Val.of_bool b) SEP (data_at sh tValue v vp).

(* concatenate: the two strings on top replaced by their concatenation, or
   "String too long." (fix 15) *)
Definition concatenate_spec :=
 DECLARE _concatenate
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ ]
   PROP (2 <= t; Forall (fun j => j <= t - 2) js;
         obj_val U 6 (Znth (t - 1) stk); obj_val U 6 (Znth (t - 2) stk))
   PARAMS () GLOBALS (gv)
   SEP (vmw gv U [] js t stk)
 POST [ tbool ] EX b : bool, EX U' : universe, EX stk' : list (reptype tValue),
   PROP (grows U U') RETURN (Val.of_bool b)
   SEP (if b then vmw gv U' [] js (t - 1) stk' else vmw gv U' [] [] 0 stk').

(* ---- the operand readers (fix 3; fix 14: ip an index) ---- *)

Definition code_cells (bs : list Z) (cap : Z) : list val :=
  map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs).

(* the code array (none if cap = 0) *)
Definition code_at (sh : share) (cap : Z) (bs : list Z) (code : val) : mpred :=
  if zeq cap 0 then emp else data_at sh (tarray tuchar cap) (code_cells bs cap) code.

(* the frame's closure, its function's chunk count and code *)
Definition frame_code (f cl fn : val) (pos : Z) (bs : list Z) (cap : Z) (code : val)
    (sh : share) : mpred :=
  field_at Ews tFrame (DOT _closure) cl f *
  field_at Ews tFrame (DOT _ip) (vint pos) f *
  field_at Ews tClosure (DOT _function) fn cl *
  field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn *
  field_at Ews tFunction (DOT _chunk DOT _code) code fn *
  code_at sh cap bs code.

Definition code_ok (pos : Z) (bs : list Z) (cap : Z) : Prop :=
  0 <= pos <= Int.max_signed /\ Zlength bs <= cap <= Int.max_signed /\
  Forall (fun x => 0 <= x <= Byte.max_unsigned) bs.

Definition readByte_spec :=
 DECLARE _readByte
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share
 PRE [ tptr tFrame, tptr tuchar ]
   PROP (readable_share sh; writable_share shb; code_ok pos bs cap)
   PARAMS (f; b)
   SEP (frame_code f cl fn pos bs cap code sh; data_at_ shb tuchar b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (pos <? Zlength bs))
   SEP (frame_code f cl fn (if pos <? Zlength bs then pos + 1 else pos) bs cap code sh;
        if pos <? Zlength bs then data_at shb tuchar (vint (Znth pos bs)) b
        else data_at_ shb tuchar b).

Definition readShort_spec :=
 DECLARE _readShort
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share
 PRE [ tptr tFrame, tptr tushort ]
   PROP (readable_share sh; writable_share shb; code_ok pos bs cap)
   PARAMS (f; b)
   SEP (frame_code f cl fn pos bs cap code sh; data_at_ shb tushort b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (pos + 1 <? Zlength bs))
   SEP (frame_code f cl fn (if pos <? Zlength bs then (if pos + 1 <? Zlength bs then pos + 2
                                                       else pos + 1) else pos) bs cap code sh;
        if pos + 1 <? Zlength bs
        then data_at shb tushort
               (Vint (Int.zero_ext 16 (Int.or (Int.shl (Int.repr (Znth pos bs)) (Int.repr 8))
                                              (Int.repr (Znth (pos + 1) bs))))) b
        else data_at_ shb tushort b).

Definition readConstant_spec :=
 DECLARE _readConstant
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share, nv : Z, varr : val
 PRE [ tptr tFrame, tptr (tptr tValue) ]
   PROP (readable_share sh; writable_share shb; code_ok pos bs cap;
         0 <= nv <= Int.max_signed; 0 < nv -> isptr varr)
   PARAMS (f; b)
   SEP (frame_code f cl fn pos bs cap code sh;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at_ shb (tptr tValue) b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (andb (pos <? Zlength bs) (Znth pos bs <? nv)))
   SEP (frame_code f cl fn (if pos <? Zlength bs then pos + 1 else pos) bs cap code sh;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        if andb (pos <? Zlength bs) (Znth pos bs <? nv)
        then data_at shb (tptr tValue) (offset_val (sizeof tValue * Znth pos bs) varr) b
        else data_at_ shb (tptr tValue) b).

(* readString: the constant selected by the byte at ip, and (if it is an
   object) that object's header. *)
Definition readString_spec :=
 DECLARE _readString
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share, nv : Z, varr : val,
      shv : share, sho : share, t : Z, bv : val, fv : val, ov : val, k : Z, nx : val
 PRE [ tptr tFrame, tptr (tptr tString) ]
   PROP (readable_share sh; writable_share shb; code_ok pos bs cap;
         0 <= nv <= Int.max_signed; 0 < nv -> isptr varr;
         readable_share shv; readable_share sho; 0 <= t <= 3; is_pointer_or_null ov;
         Int.min_signed <= k <= Int.max_signed)
   PARAMS (f; b)
   SEP (frame_code f cl fn pos bs cap code sh;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        if andb (pos <? Zlength bs) (Znth pos bs <? nv)
        then (data_at shv tValue (vint t, (bv, (fv, ov)))
                (offset_val (sizeof tValue * Znth pos bs) varr) *
              (if zeq t 3 then data_at sho tObj (vint k, nx) ov else emp))%logic
        else emp;
        data_at_ shb (tptr tString) b)
 POST [ tbool ]
   PROP ()
   RETURN (Val.of_bool (andb (andb (pos <? Zlength bs) (Znth pos bs <? nv))
                             (andb (zeq t 3) (zeq k 6))))
   SEP (frame_code f cl fn (if pos <? Zlength bs then pos + 1 else pos) bs cap code sh;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        if andb (pos <? Zlength bs) (Znth pos bs <? nv)
        then (data_at shv tValue (vint t, (bv, (fv, ov)))
                (offset_val (sizeof tValue * Znth pos bs) varr) *
              (if zeq t 3 then data_at sho tObj (vint k, nx) ov else emp))%logic
        else emp;
        if andb (andb (pos <? Zlength bs) (Znth pos bs <? nv)) (andb (zeq t 3) (zeq k 6))
        then data_at shb (tptr tString) ov b
        else data_at_ shb (tptr tString) b).

(* readUpvalue: the closure's upvalue array, and the object list (objects
   LL lent) and open upvalues os, which hold each non-null upvalue of the
   array (its test against NULL needs a valid pointer; owner-approved,
   2026-12-11). *)
Definition readUpvalue_spec :=
 DECLARE _readUpvalue
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share, n : Z, ups : val, us : list val,
      gv : globals, U : universe, LL : list val, os : list (val * Z), p : val
 PRE [ tptr tFrame, tptr (tptr tUpvalue) ]
   PROP (readable_share sh; writable_share shb; code_ok pos bs cap;
         0 <= n <= Int.max_signed; Zlength us = n; Forall is_pointer_or_null us;
         isptr cl; is_pointer_or_null ups;
         forall i, 0 <= i < n -> Znth i us <> nullval ->
           objlist_l gv U LL U * open_chain gv U os p |-- valid_pointer (Znth i us))
   PARAMS (f; b)
   SEP (frame_code f cl fn pos bs cap code sh;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at sh (tarray (tptr tUpvalue) n) us ups;
        data_at_ shb (tptr tUpvalue) b; objlist_l gv U LL U; open_chain gv U os p)
 POST [ tbool ]
   PROP ()
   RETURN (Val.of_bool (andb (andb (pos <? Zlength bs) (Znth pos bs <? n))
             (if Val.eq (Znth (Znth pos bs) us) nullval then false else true)))
   SEP (frame_code f cl fn (if pos <? Zlength bs then pos + 1 else pos) bs cap code sh;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at sh (tarray (tptr tUpvalue) n) us ups;
        if andb (andb (pos <? Zlength bs) (Znth pos bs <? n))
             (if Val.eq (Znth (Znth pos bs) us) nullval then false else true)
        then data_at shb (tptr tUpvalue) (Znth (Znth pos bs) us) b
        else data_at_ shb (tptr tUpvalue) b; objlist_l gv U LL U; open_chain gv U os p).

Definition jump_spec :=
 DECLARE _jump
 WITH f : val, cl : val, fn : val, code : val, pos : Z, len : Z, off : Z, fw : bool
 PRE [ tptr tFrame, tushort, tbool ]
   PROP (0 <= pos <= Int.max_signed; 0 <= len <= Int.max_signed; 0 <= off <= 65535)
   PARAMS (f; vint off; Val.of_bool fw)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (vint pos) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn)
 POST [ tbool ]
   PROP ()
   RETURN (Val.of_bool (if fw then off <=? len - pos else off <=? pos))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (vint (if fw then (if off <=? len - pos then pos + off else pos)
                 else (if off <=? pos then pos - off else pos))) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn).

(* run: from at least one frame to none (returned, or a runtime error) *)
Definition run_spec :=
 DECLARE _run
 WITH gv : globals, U : universe, js : list Z, t : Z, stk : list (reptype tValue)
 PRE [ ] PROP (js <> []) PARAMS () GLOBALS (gv) SEP (vmw gv U [] js t stk)
 POST [ tint ] EX r : Z, EX U' : universe, EX t' : Z, EX stk' : list (reptype tValue),
   PROP (grows U U') RETURN (vint r) SEP (vmw gv U' [] [] t' stk').

Definition interpret_spec :=
 DECLARE _interpret
 WITH gv : globals, U : universe, sh : share, s : list byte, n : Z, src : val
 PRE [ tptr tschar ]
   PROP (readable_share sh; Zlength s < Int.max_signed) PARAMS (src) GLOBALS (gv)
   SEP (world gv U; cstringn sh s n src)
 POST [ tint ] EX r : Z,
   PROP () RETURN (vint r) SEP (world_post gv U; cstringn sh s n src).

(* the value's tag, and when it is an object the object's header *)
Definition isObjType_spec :=
 DECLARE _isObjType
 WITH sh : share, sho : share, vp : val, t : Z, b : val, f : val, o : val,
      k : Z, nx : val, ty : Z
 PRE [ tptr tValue, tint ]
   PROP (readable_share sh; readable_share sho; 0 <= t <= 3;
         Int.min_signed <= k <= Int.max_signed;
         Int.min_signed <= ty <= Int.max_signed)
   PARAMS (vp; vint ty)
   SEP (data_at sh tValue (vint t, (b, (f, o))) vp;
        if zeq t 3 then data_at sho tObj (vint k, nx) o else emp)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (zeq t 3 && zeq k ty))
   SEP (data_at sh tValue (vint t, (b, (f, o))) vp;
        if zeq t 3 then data_at sho tObj (vint k, nx) o else emp).

(* ===================== main.c ===================== *)

Definition repl_spec :=
 DECLARE _repl
 WITH gv : globals, U : universe
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv U)
 POST [ tvoid ] PROP () RETURN () SEP (world_post gv U).

(* fileError(message, path): exit(74) *)
Definition fileError_spec :=
 DECLARE _fileError
 WITH gv : globals, U : universe, m : val, ms : list byte, p : val, sh : share, s : list byte
 PRE [ tptr tschar, tptr tschar ]
   PROP (is_lit gv m ms; readable_share sh) PARAMS (m; p) GLOBALS (gv)
   SEP (world gv U; cstring sh s p)
 POST [ tvoid ] PROP (False) RETURN () SEP ().

(* readFile: a buffer of cap bytes (fix 15: at most MAXCAP) holding the
   file's contents and a terminator *)
Definition readFile_spec :=
 DECLARE _readFile
 WITH gv : globals, U : universe, p : val, sh : share, s : list byte
 PRE [ tptr tschar ] PROP (readable_share sh) PARAMS (p) GLOBALS (gv)
   SEP (world gv U; cstring sh s p)
 POST [ tptr tschar ] EX r : val, EX bs : list byte, EX cap : Z,
   PROP (Zlength bs < cap <= MAXCAP) RETURN (r)
   SEP (world gv U; cstring sh s p;
        malloc_token Ews (tarray tschar cap) r; cstringn Ews bs cap r).

Definition runFile_spec :=
 DECLARE _runFile
 WITH gv : globals, U : universe, p : val, sh : share, s : list byte
 PRE [ tptr tschar ] PROP (readable_share sh) PARAMS (p) GLOBALS (gv)
   SEP (world gv U; cstring sh s p)
 POST [ tvoid ] PROP () RETURN () SEP (world_post gv U; cstring sh s p).

(* ===================== Gprog ===================== *)

Definition Gprog : funspecs := ltac:(with_library prog [
  realloc_spec; fopen_spec; fclose_spec; fputs_spec; fread_spec;
  fwrite_spec; fgets_spec; strtod_spec; fmt_number_spec; clock_seconds_spec;
  memcpy_spec; memcmp_spec; strlen_spec; clox_main_spec; main_spec;
  isObjType_spec; initChunk_spec; freeChunk_spec; writeChunk_spec; addConstant_spec;
  currentChunk_spec; errorAt_spec; error_spec; errorAtCurrent_spec; advance_spec;
  consume_spec; check_spec; match_spec; emitByte_spec; emitBytes_spec; emitLoop_spec;
  emitJump_spec; emitReturn_spec; makeConstant_spec; emitConstant_spec; patchJump_spec;
  initCompiler_spec; endCompiler_spec; beginScope_spec; endScope_spec;
  identifierConstant_spec; identifiersEqual_spec; resolveLocal_spec; addUpvalue_spec;
  resolveUpvalue_spec; addLocal_spec; declareVariable_spec; parseVariable_spec;
  markInitialized_spec; defineVariable_spec; argumentList_spec; and__spec; binary_spec;
  call__spec; dot_spec; literal_spec; grouping_spec; number_spec; or__spec; string_spec;
  namedVariable_spec; variable_spec; syntheticToken_spec; super__spec; this__spec;
  unary_spec; parsePrecedence_spec; getRule_spec; expression_spec; block_spec;
  function_spec; method_spec; classDeclaration_spec; funDeclaration_spec;
  varDeclaration_spec; expressionStatement_spec; forStatement_spec; ifStatement_spec;
  printStatement_spec; returnStatement_spec; whileStatement_spec; synchronize_spec;
  declaration_spec; statement_spec; compile_spec; reallocate_spec; growCapacity_spec; freeObject_spec;
  freeObjects_spec; allocateObject_spec; newBoundMethod_spec; newClass_spec;
  newClosure_spec; newFunction_spec; newInstance_spec; newNative_spec;
  allocateString_spec; hashString_spec; takeString_spec; copyString_spec;
  newUpvalue_spec; printFunction_spec; printObject_spec; copyToken_spec;
  initScanner_spec; isAlpha_spec; isDigit_spec; isAtEnd_spec; scanAdvance_spec;
  scanPeek_spec; peekNext_spec; scanMatch_spec; makeToken_spec; errorToken_spec;
  skipWhitespace_spec; checkKeyword_spec; identifierType_spec; identifier_spec;
  scanNumber_spec; scanString_spec; scanToken_spec; initTable_spec; freeTable_spec;
  findEntry_spec; tableGet_spec; adjustCapacity_spec; tableSet_spec; tableDelete_spec;
  tableAddAll_spec; tableFindString_spec; setValue_spec; copyValue_spec;
  initValueArray_spec; writeValueArray_spec; freeValueArray_spec; printInt_spec;
  printValue_spec; valuesEqual_spec; clockNative_spec; resetStack_spec;
  errorTrace_spec; runtimeError_spec; nameError_spec; arityError_spec;
  defineNative_spec; initVM_spec; freeVM_spec; push_spec; pop_spec; peek_spec;
  call_spec; callValue_spec; invokeFromClass_spec; invoke_spec; bindMethod_spec;
  captureUpvalue_spec; closeUpvalues_spec; defineMethod_spec; isFalsey_spec;
  concatenate_spec; readByte_spec; readShort_spec; readConstant_spec;
  readString_spec; readUpvalue_spec; jump_spec; run_spec; interpret_spec;
  repl_spec; fileError_spec; readFile_spec; runFile_spec
]).
