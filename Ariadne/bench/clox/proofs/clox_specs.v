(* Funspecs for every function of clox_full.c, and Gprog. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds.
Local Open Scope logic.

Notation NativeFnT := (Tfunction (tint :: tptr tValue :: tptr tValue :: nil) tvoid cc_default).
Notation ParseFnT := (Tfunction (tbool :: nil) tvoid cc_default).

(* The keyword literals that identifierType compares with. *)
Definition bytes_of (l : list Z) : list byte := map Byte.repr l.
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

Definition copyValue_spec :=
 DECLARE _copyValue
 WITH sh : share, dst : val, src : val, v : reptype tValue
 PRE [ tptr tValue, tptr tValue ]
   PROP (readable_share sh; value_ok v)
   PARAMS (dst; src)
   SEP (data_at_ Ews tValue dst; data_at sh tValue v src)
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at Ews tValue v dst; data_at sh tValue v src).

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
   PROP (readable_share sh; value_ok v; Zlength vals < 268435456)
   PARAMS (p; vp) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tVArr (varray_val vals cap arr) p;
        varray_heap vals cap arr; data_at sh tValue v vp)
 POST [ tvoid ] EX cap' : Z, EX arr' : val,
   PROP () RETURN ()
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

Definition printValue_spec :=
 DECLARE _printValue
 WITH gv : globals, vp : val, sh : share, t : Z, b : bool, f : float, o : val
 PRE [ tptr tValue ]
   PROP (readable_share sh; 0 <= t <= 3) PARAMS (vp) GLOBALS (gv)
   SEP (data_at sh tValue (vint t, (Val.of_bool b, (Vfloat f, o))) vp; world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        cstring Ers (bytes_of [110;105;108]) (gv ___stringlit_78);
        cstring Ers (bytes_of [102;97;108;115;101]) (gv ___stringlit_79);
        cstring Ers (bytes_of [116;114;117;101]) (gv ___stringlit_80))
 POST [ tvoid ]
   PROP () RETURN ()
   SEP (data_at sh tValue (vint t, (Val.of_bool b, (Vfloat f, o))) vp; world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        cstring Ers (bytes_of [110;105;108]) (gv ___stringlit_78);
        cstring Ers (bytes_of [102;97;108;115;101]) (gv ___stringlit_79);
        cstring Ers (bytes_of [116;114;117;101]) (gv ___stringlit_80)).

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
   PROP (Zlength bs < 268435456; 0 <= b <= Byte.max_unsigned;
         Int.min_signed <= l <= Int.max_signed)
   PARAMS (p; vint b; vint l) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tChunk (chunk_val bs ls cap code lines vals vcap varr) p;
        chunk_heap bs ls cap code lines vals vcap varr)
 POST [ tvoid ] EX cap' : Z, EX code' : val, EX lines' : val,
   PROP () RETURN ()
   SEP (mem_mgr gv;
        data_at Ews tChunk (chunk_val (bs ++ [b]) (ls ++ [l]) cap' code' lines' vals vcap varr) p;
        chunk_heap (bs ++ [b]) (ls ++ [l]) cap' code' lines' vals vcap varr).

Definition addConstant_spec :=
 DECLARE _addConstant
 WITH gv : globals, c : val, vp : val
 PRE [ tptr tChunk, tptr tValue ]
   PROP () PARAMS (c; vp) GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val,
   PROP () RETURN (r) SEP (world gv).

(* ===================== compiler.c (whole-state specs) ===================== *)

Definition currentChunk_spec :=
 DECLARE _currentChunk
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tptr tChunk ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition errorAt_spec :=
 DECLARE _errorAt
 WITH gv : globals, t : val, m : val
 PRE [ tptr tToken, tptr tschar ]
   PROP () PARAMS (t; m) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition error_spec :=
 DECLARE _error
 WITH gv : globals, m : val
 PRE [ tptr tschar ] PROP () PARAMS (m) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition errorAtCurrent_spec :=
 DECLARE _errorAtCurrent
 WITH gv : globals, m : val
 PRE [ tptr tschar ] PROP () PARAMS (m) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition void0_spec (f : ident) :=
 DECLARE f
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition advance_spec := void0_spec _advance.

Definition consume_spec :=
 DECLARE _consume
 WITH gv : globals, ty : val, m : val
 PRE [ tint, tptr tschar ] PROP () PARAMS (ty; m) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition check_spec :=
 DECLARE _check
 WITH gv : globals, ty : val
 PRE [ tint ] PROP () PARAMS (ty) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition match_spec :=
 DECLARE _match
 WITH gv : globals, ty : val
 PRE [ tint ] PROP () PARAMS (ty) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition emitByte_spec :=
 DECLARE _emitByte
 WITH gv : globals, b : val
 PRE [ tuchar ] PROP () PARAMS (b) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition emitBytes_spec :=
 DECLARE _emitBytes
 WITH gv : globals, b1 : val, b2 : val
 PRE [ tuchar, tuchar ] PROP () PARAMS (b1; b2) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition emitLoop_spec :=
 DECLARE _emitLoop
 WITH gv : globals, a : val
 PRE [ tint ] PROP () PARAMS (a) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition emitJump_spec :=
 DECLARE _emitJump
 WITH gv : globals, a : val
 PRE [ tuchar ] PROP () PARAMS (a) GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition emitReturn_spec := void0_spec _emitReturn.

Definition makeConstant_spec :=
 DECLARE _makeConstant
 WITH gv : globals, vp : val
 PRE [ tptr tValue ] PROP () PARAMS (vp) GLOBALS (gv) SEP (world gv)
 POST [ tuchar ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition emitConstant_spec :=
 DECLARE _emitConstant
 WITH gv : globals, vp : val
 PRE [ tptr tValue ] PROP () PARAMS (vp) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition patchJump_spec :=
 DECLARE _patchJump
 WITH gv : globals, a : val
 PRE [ tint ] PROP () PARAMS (a) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition initCompiler_spec :=
 DECLARE _initCompiler
 WITH gv : globals, c : val, ty : val
 PRE [ tptr tCompiler, tint ] PROP () PARAMS (c; ty) GLOBALS (gv)
   SEP (world gv; data_at_ Ews tCompiler c)
 POST [ tvoid ] PROP () RETURN () SEP (world gv; data_at_ Ews tCompiler c).

Definition endCompiler_spec :=
 DECLARE _endCompiler
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tptr tFunction ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition beginScope_spec :=
 DECLARE _beginScope
 WITH gv : globals, c : val, d : Z
 PRE [ ] PROP (Int.min_signed <= d < Int.max_signed) PARAMS () GLOBALS (gv)
   SEP (data_at Ews (tptr tCompiler) c (gv _current);
        field_at Ews tCompiler (DOT _scopeDepth) (vint d) c)
 POST [ tvoid ] PROP () RETURN ()
   SEP (data_at Ews (tptr tCompiler) c (gv _current);
        field_at Ews tCompiler (DOT _scopeDepth) (vint (d + 1)) c).
Definition endScope_spec := void0_spec _endScope.

Definition identifierConstant_spec :=
 DECLARE _identifierConstant
 WITH gv : globals, t : val
 PRE [ tptr tToken ] PROP () PARAMS (t) GLOBALS (gv) SEP (world gv)
 POST [ tuchar ] EX r : val, PROP () RETURN (r) SEP (world gv).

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

Definition resolveLocal_spec :=
 DECLARE _resolveLocal
 WITH gv : globals, c : val, t : val
 PRE [ tptr tCompiler, tptr tToken ] PROP () PARAMS (c; t) GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition addUpvalue_spec :=
 DECLARE _addUpvalue
 WITH gv : globals, c : val, i : val, l : val
 PRE [ tptr tCompiler, tuchar, tbool ] PROP () PARAMS (c; i; l) GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition resolveUpvalue_spec :=
 DECLARE _resolveUpvalue
 WITH gv : globals, c : val, t : val
 PRE [ tptr tCompiler, tptr tToken ] PROP () PARAMS (c; t) GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition addLocal_spec :=
 DECLARE _addLocal
 WITH gv : globals, t : val
 PRE [ tptr tToken ] PROP () PARAMS (t) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition declareVariable_spec := void0_spec _declareVariable.

Definition parseVariable_spec :=
 DECLARE _parseVariable
 WITH gv : globals, m : val
 PRE [ tptr tschar ] PROP () PARAMS (m) GLOBALS (gv) SEP (world gv)
 POST [ tuchar ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition markInitialized_spec := void0_spec _markInitialized.

Definition defineVariable_spec :=
 DECLARE _defineVariable
 WITH gv : globals, g : val
 PRE [ tuchar ] PROP () PARAMS (g) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition argumentList_spec :=
 DECLARE _argumentList
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tuchar ] EX r : val, PROP () RETURN (r) SEP (world gv).

(* The parse functions: the type ParseFn. *)
Definition parsefn_spec (f : ident) :=
 DECLARE f
 WITH gv : globals, ca : val
 PRE [ tbool ] PROP () PARAMS (ca) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition and__spec := parsefn_spec _and_.
Definition binary_spec := parsefn_spec _binary.
Definition call__spec := parsefn_spec _call_.
Definition dot_spec := parsefn_spec _dot.
Definition literal_spec := parsefn_spec _literal.
Definition grouping_spec := parsefn_spec _grouping.
Definition number_spec := parsefn_spec _number.
Definition or__spec := parsefn_spec _or_.
Definition string_spec := parsefn_spec _string.
Definition variable_spec := parsefn_spec _variable.
Definition super__spec := parsefn_spec _super_.
Definition this__spec := parsefn_spec _this_.
Definition unary_spec := parsefn_spec _unary.

Definition namedVariable_spec :=
 DECLARE _namedVariable
 WITH gv : globals, t : val, ca : val
 PRE [ tptr tToken, tbool ] PROP () PARAMS (t; ca) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition syntheticToken_spec :=
 DECLARE _syntheticToken
 WITH gv : globals, t : val, s : val, sh : share, bs : list byte
 PRE [ tptr tToken, tptr tschar ]
   PROP (readable_share sh; Zlength bs <= Int.max_signed) PARAMS (t; s) GLOBALS (gv)
   SEP (world gv; data_at_ Ews tToken t; cstring sh bs s)
 POST [ tvoid ] PROP () RETURN ()
   SEP (world gv; data_at_ Ews tToken t; cstring sh bs s).

Definition parsePrecedence_spec :=
 DECLARE _parsePrecedence
 WITH gv : globals, pr : val
 PRE [ tint ] PROP () PARAMS (pr) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition getRule_spec :=
 DECLARE _getRule
 WITH gv : globals, ty : Z, sh : share, rs : list (reptype tRule)
 PRE [ tint ] PROP (0 <= ty < 40) PARAMS (vint ty) GLOBALS (gv)
   SEP (data_at sh (tarray tRule 40) rs (gv _rules))
 POST [ tptr tRule ] PROP ()
   RETURN (field_address (tarray tRule 40) (SUB ty) (gv _rules))
   SEP (data_at sh (tarray tRule 40) rs (gv _rules)).

Definition expression_spec := void0_spec _expression.
Definition block_spec := void0_spec _block.

Definition function_spec :=
 DECLARE _function
 WITH gv : globals, ty : val
 PRE [ tint ] PROP () PARAMS (ty) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition method_spec := void0_spec _method.
Definition classDeclaration_spec := void0_spec _classDeclaration.
Definition funDeclaration_spec := void0_spec _funDeclaration.
Definition varDeclaration_spec := void0_spec _varDeclaration.
Definition expressionStatement_spec := void0_spec _expressionStatement.
Definition forStatement_spec := void0_spec _forStatement.
Definition ifStatement_spec := void0_spec _ifStatement.
Definition printStatement_spec := void0_spec _printStatement.
Definition returnStatement_spec := void0_spec _returnStatement.
Definition whileStatement_spec := void0_spec _whileStatement.
Definition synchronize_spec := void0_spec _synchronize.
Definition declaration_spec := void0_spec _declaration.
Definition statement_spec := void0_spec _statement.

Definition compile_spec :=
 DECLARE _compile
 WITH gv : globals, sh : share, s : list byte, n : Z, src : val
 PRE [ tptr tschar ] PROP (readable_share sh) PARAMS (src) GLOBALS (gv)
   SEP (world gv; cstringn sh s n src)
 POST [ tptr tFunction ] EX r : val, PROP () RETURN (r) SEP (world gv; cstringn sh s n src).

(* ===================== object.c ===================== *)

Definition freeObject_spec :=
 DECLARE _freeObject
 WITH gv : globals, o : val, k : Z, nx : val
 PRE [ tptr tObj ]
   PROP (0 <= k <= 7) PARAMS (o) GLOBALS (gv)
   SEP (mem_mgr gv; malloc_token Ews (tarray (obj_type k) 1) o;
        data_at Ews tObj (vint k, nx) o; obj_body k o)
 POST [ tvoid ] PROP () RETURN () SEP (mem_mgr gv).

Definition freeObjects_spec :=
 DECLARE _freeObjects
 WITH gv : globals, ob : val, objs : list (val * Z)
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm); objlist objs ob)
 POST [ tvoid ] PROP () RETURN () SEP (mem_mgr gv; field_at Ews tVM (DOT _objects) ob (gv _vm)).

Definition allocateString_spec :=
 DECLARE _allocateString
 WITH gv : globals, c : val, l : val, h : val
 PRE [ tptr tschar, tint, tuint ] PROP () PARAMS (c; l; h) GLOBALS (gv) SEP (world gv)
 POST [ tptr tString ] EX q : val, PROP () RETURN (q) SEP (world gv).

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
 WITH gv : globals, c : val, l : val
 PRE [ tptr tschar, tint ] PROP () PARAMS (c; l) GLOBALS (gv) SEP (world gv)
 POST [ tptr tString ] EX q : val, PROP () RETURN (q) SEP (world gv).

Definition copyString_spec :=
 DECLARE _copyString
 WITH gv : globals, c : val, l : val
 PRE [ tptr tschar, tint ] PROP () PARAMS (c; l) GLOBALS (gv) SEP (world gv)
 POST [ tptr tString ] EX q : val, PROP (is_pointer_or_null q) RETURN (q) SEP (world gv).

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

Definition printObject_spec :=
 DECLARE _printObject
 WITH gv : globals, vp : val
 PRE [ tptr tValue ] PROP () PARAMS (vp) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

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
   PROP (0 <= r <= 39) RETURN (vint r)
   SEP (scanner_at gv base i j line; cstring sh s base; kw_lits gv).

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
   PROP (scanner_ok s i j' line'; j <= j') RETURN ()
   SEP (scanner_at gv base i j' line'; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at Ews tToken tv t).

Definition identifier_spec := scantok_spec _identifier.
Definition scanNumber_spec := scantok_spec _scanNumber.
Definition scanString_spec := scantok_spec _scanString.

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
   PROP (scanner_ok s i' j' line'; j <= j') RETURN ()
   SEP (scanner_at gv base i' j' line'; cstring sh s base; kw_lits gv;
        cstring sh76 m76 (gv ___stringlit_76); cstring sh77 m77 (gv ___stringlit_77);
        data_at Ews tToken tv t).

(* ===================== table.c ===================== *)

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

Definition tableAddAll_spec :=
 DECLARE _tableAddAll
 WITH gv : globals, a : val, b : val
 PRE [ tptr tTable, tptr tTable ] PROP () PARAMS (a; b) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).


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
Definition errorTrace_spec := void0_spec _errorTrace.

Definition runtimeError_spec :=
 DECLARE _runtimeError
 WITH gv : globals, m : val, sh : share, s : list byte
 PRE [ tptr tschar ] PROP (readable_share sh) PARAMS (m) GLOBALS (gv)
   SEP (cstring sh s m;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        world gv)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstring sh s m;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        world gv).

Definition nameError_spec :=
 DECLARE _nameError
 WITH gv : globals, m : val, n : val, sh : share, s : list byte,
      shn : share, c : val, sn : list byte
 PRE [ tptr tschar, tptr tString ]
   PROP (readable_share sh; readable_share shn) PARAMS (m; n) GLOBALS (gv)
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        cstring sh s m; field_at shn tString (DOT _chars) c n; cstring shn sn c;
        cstring Ers (bytes_of [39;46]) (gv ___stringlit_84))
 POST [ tvoid ] PROP () RETURN ()
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        cstring sh s m; field_at shn tString (DOT _chars) c n; cstring shn sn c;
        cstring Ers (bytes_of [39;46]) (gv ___stringlit_84)).

Definition arityError_spec :=
 DECLARE _arityError
 WITH gv : globals, a : Z, n : Z
 PRE [ tint, tint ]
   PROP (Int.min_signed <= a <= Int.max_signed; Int.min_signed <= n <= Int.max_signed)
   PARAMS (vint a; vint n) GLOBALS (gv)
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        cstring Ers (bytes_of [69;120;112;101;99;116;101;100;32]) (gv ___stringlit_85);
        cstring Ers (bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32])
          (gv ___stringlit_86);
        cstring Ers (bytes_of [46]) (gv ___stringlit_87))
 POST [ tvoid ] PROP () RETURN ()
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        cstring Ers (bytes_of [69;120;112;101;99;116;101;100;32]) (gv ___stringlit_85);
        cstring Ers (bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32])
          (gv ___stringlit_86);
        cstring Ers (bytes_of [46]) (gv ___stringlit_87)).

Definition defineNative_spec :=
 DECLARE _defineNative
 WITH gv : globals, n : val, f : val
 PRE [ tptr tschar, tptr NativeFnT ] PROP () PARAMS (n; f) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition initVM_spec :=
 DECLARE _initVM
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (data_at_ Ews tVM (gv _vm); world_novm gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).
Definition freeVM_spec :=
 DECLARE _freeVM
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (mem_mgr gv; vm_rep gv)
 POST [ tvoid ] PROP () RETURN ()
   SEP (mem_mgr gv; EX v : reptype tVM, data_at Ews tVM v (gv _vm)).

Definition push_spec :=
 DECLARE _push
 WITH gv : globals, vp : val
 PRE [ tptr tValue ] PROP () PARAMS (vp) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition pop_spec :=
 DECLARE _pop
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tptr tValue ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition peek_spec :=
 DECLARE _peek
 WITH gv : globals, d : Z, st : val
 PRE [ tint ] PROP (isptr st; 0 <= d <= Int.max_signed - 1) PARAMS (vint d) GLOBALS (gv)
   SEP (field_at Ews tVM (DOT _stackTop) st (gv _vm))
 POST [ tptr tValue ] PROP ()
   RETURN (offset_val (- (1 + d) * sizeof tValue) st)
   SEP (field_at Ews tVM (DOT _stackTop) st (gv _vm)).

(* call: assumes the caller has checked argCount = arity and frameCount < 64,
   so neither error branch is taken. *)
Definition call_spec :=
 DECLARE _call
 WITH gv : globals, cl : val, fn : val, ar : Z, code : val,
      frs : list (reptype tFrame), fc : Z, st : val
 PRE [ tptr tClosure, tint ]
   PROP (0 <= fc < 64; Zlength frs = 64; 0 <= ar <= 255; isptr st; is_pointer_or_null code)
   PARAMS (cl; vint ar) GLOBALS (gv)
   SEP (field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _arity) (vint ar) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        field_at Ews tVM (DOT _frames) frs (gv _vm);
        field_at Ews tVM (DOT _frameCount) (vint fc) (gv _vm);
        field_at Ews tVM (DOT _stackTop) st (gv _vm))
 POST [ tbool ]
   PROP () RETURN (Vint Int.one)
   SEP (field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _arity) (vint ar) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        field_at Ews tVM (DOT _frames)
          (upd_Znth fc frs (cl, (code, offset_val (- (sizeof tValue * (ar + 1))) st))) (gv _vm);
        field_at Ews tVM (DOT _frameCount) (vint (fc + 1)) (gv _vm);
        field_at Ews tVM (DOT _stackTop) st (gv _vm)).

Definition callValue_spec :=
 DECLARE _callValue
 WITH gv : globals, c : val, n : val
 PRE [ tptr tValue, tint ] PROP () PARAMS (c; n) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition invokeFromClass_spec :=
 DECLARE _invokeFromClass
 WITH gv : globals, k : val, nm : val, n : val
 PRE [ tptr tClass, tptr tString, tint ] PROP () PARAMS (k; nm; n) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition invoke_spec :=
 DECLARE _invoke
 WITH gv : globals, nm : val, n : val
 PRE [ tptr tString, tint ] PROP () PARAMS (nm; n) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition bindMethod_spec :=
 DECLARE _bindMethod
 WITH gv : globals, k : val, nm : val
 PRE [ tptr tClass, tptr tString ] PROP () PARAMS (k; nm) GLOBALS (gv) SEP (world gv)
 POST [ tbool ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition captureUpvalue_spec :=
 DECLARE _captureUpvalue
 WITH gv : globals, l : val
 PRE [ tptr tValue ] PROP () PARAMS (l) GLOBALS (gv) SEP (world gv)
 POST [ tptr tUpvalue ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition closeUpvalues_spec :=
 DECLARE _closeUpvalues
 WITH gv : globals, l : val
 PRE [ tptr tValue ] PROP () PARAMS (l) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition defineMethod_spec :=
 DECLARE _defineMethod
 WITH gv : globals, nm : val
 PRE [ tptr tString ] PROP () PARAMS (nm) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

Definition isFalsey_spec :=
 DECLARE _isFalsey
 WITH sh : share, vp : val, v : reptype tValue
 PRE [ tptr tValue ]
   PROP (readable_share sh; value_ok v) PARAMS (vp) SEP (data_at sh tValue v vp)
 POST [ tbool ] EX b : bool,
   PROP () RETURN (Val.of_bool b) SEP (data_at sh tValue v vp).

Definition concatenate_spec := void0_spec _concatenate.

(* the frame's ip points into its function's code (cap > 0) *)
Definition code_cells (bs : list Z) (cap : Z) : list val :=
  map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs).

Definition readByte_spec :=
 DECLARE _readByte
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share
 PRE [ tptr tFrame, tptr tuchar ]
   PROP (readable_share sh; writable_share shb; isptr code; 0 <= pos <= Zlength bs;
         Zlength bs <= cap <= Int.max_signed;
         Forall (fun x => 0 <= x <= Byte.max_unsigned) bs)
   PARAMS (f; b)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        data_at_ shb tuchar b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (pos <? Zlength bs))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        if pos <? Zlength bs then data_at shb tuchar (vint (Znth pos bs)) b
        else data_at_ shb tuchar b).

Definition readShort_spec :=
 DECLARE _readShort
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share
 PRE [ tptr tFrame, tptr tushort ]
   PROP (readable_share sh; writable_share shb; isptr code; 0 <= pos <= Zlength bs;
         Zlength bs <= cap <= Int.max_signed;
         Forall (fun x => 0 <= x <= Byte.max_unsigned) bs)
   PARAMS (f; b)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        data_at_ shb tushort b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (pos + 1 <? Zlength bs))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val (Z.min (pos + 2) (Zlength bs)) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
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
   PROP (readable_share sh; writable_share shb; isptr code; 0 <= pos <= Zlength bs;
         Zlength bs <= cap <= Int.max_signed;
         Forall (fun x => 0 <= x <= Byte.max_unsigned) bs;
         0 <= nv <= Int.max_signed; 0 < nv -> isptr varr)
   PARAMS (f; b)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _count) (vint nv) fn;
        field_at Ews tFunction (DOT _chunk DOT _constants DOT _values) varr fn;
        data_at_ shb (tptr tValue) b)
 POST [ tbool ]
   PROP () RETURN (Val.of_bool (andb (pos <? Zlength bs) (Znth pos bs <? nv)))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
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
   PROP (readable_share sh; writable_share shb; isptr code; 0 <= pos <= Zlength bs;
         Zlength bs <= cap <= Int.max_signed;
         Forall (fun x => 0 <= x <= Byte.max_unsigned) bs;
         0 <= nv <= Int.max_signed; 0 < nv -> isptr varr;
         readable_share shv; readable_share sho; 0 <= t <= 3; is_pointer_or_null ov;
         Int.min_signed <= k <= Int.max_signed)
   PARAMS (f; b)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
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
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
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

(* readUpvalue: the closure's upvalue array, and the header of the upvalue
   selected by the byte at ip (if any and non-null). *)
Definition readUpvalue_spec :=
 DECLARE _readUpvalue
 WITH f : val, b : val, cl : val, fn : val, code : val, pos : Z, cap : Z,
      bs : list Z, sh : share, shb : share, n : Z, ups : val, us : list val,
      shu : share, sho : share, hv : reptype tObj
 PRE [ tptr tFrame, tptr (tptr tUpvalue) ]
   PROP (readable_share sh; writable_share shb; isptr code; 0 <= pos <= Zlength bs;
         Zlength bs <= cap <= Int.max_signed;
         Forall (fun x => 0 <= x <= Byte.max_unsigned) bs;
         0 <= n <= Int.max_signed; Zlength us = n; Forall is_pointer_or_null us;
         readable_share shu; readable_share sho; isptr cl; is_pointer_or_null ups)
   PARAMS (f; b)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
        if andb (pos <? Zlength bs) (Znth pos bs <? n)
        then (if Val.eq (Znth (Znth pos bs) us) nullval then emp
              else data_at sho tObj hv (Znth (Znth pos bs) us))
        else emp;
        data_at_ shb (tptr tUpvalue) b)
 POST [ tbool ]
   PROP ()
   RETURN (Val.of_bool (andb (andb (pos <? Zlength bs) (Znth pos bs <? n))
             (if Val.eq (Znth (Znth pos bs) us) nullval then false else true)))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if pos <? Zlength bs then pos + 1 else pos) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint (Zlength bs)) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn;
        data_at sh (tarray tuchar cap) (code_cells bs cap) code;
        field_at Ews tClosure (DOT _upvalueCount) (vint n) cl;
        field_at Ews tClosure (DOT _upvalues) ups cl;
        if zeq n 0 then emp else data_at shu (tarray (tptr tUpvalue) n) us ups;
        if andb (pos <? Zlength bs) (Znth pos bs <? n)
        then (if Val.eq (Znth (Znth pos bs) us) nullval then emp
              else data_at sho tObj hv (Znth (Znth pos bs) us))
        else emp;
        if andb (andb (pos <? Zlength bs) (Znth pos bs <? n))
             (if Val.eq (Znth (Znth pos bs) us) nullval then false else true)
        then data_at shb (tptr tUpvalue) (Znth (Znth pos bs) us) b
        else data_at_ shb (tptr tUpvalue) b).

Definition jump_spec :=
 DECLARE _jump
 WITH f : val, cl : val, fn : val, code : val, pos : Z, len : Z, off : Z, fw : bool
 PRE [ tptr tFrame, tushort, tbool ]
   PROP (isptr code; 0 <= pos <= len; len <= Int.max_signed; 0 <= off <= 65535)
   PARAMS (f; vint off; Val.of_bool fw)
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip) (offset_val pos code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn)
 POST [ tbool ]
   PROP ()
   RETURN (Val.of_bool (if fw then off <=? len - pos else off <=? pos))
   SEP (field_at Ews tFrame (DOT _closure) cl f;
        field_at Ews tFrame (DOT _ip)
          (offset_val (if fw then (if off <=? len - pos then pos + off else pos)
                       else (if off <=? pos then pos - off else pos)) code) f;
        field_at Ews tClosure (DOT _function) fn cl;
        field_at Ews tFunction (DOT _chunk DOT _count) (vint len) fn;
        field_at Ews tFunction (DOT _chunk DOT _code) code fn).

Definition run_spec :=
 DECLARE _run
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (world gv)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition interpret_spec :=
 DECLARE _interpret
 WITH gv : globals, sh : share, s : list byte, n : Z, src : val
 PRE [ tptr tschar ] PROP (readable_share sh) PARAMS (src) GLOBALS (gv)
   SEP (world gv; cstringn sh s n src)
 POST [ tint ] EX r : val, PROP () RETURN (r) SEP (world gv; cstringn sh s n src).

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
 WITH gv : globals
 PRE [ ] PROP () PARAMS () GLOBALS (gv)
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdin_FILE) (gv _stdin);
        cstring Ers (bytes_of [62;32]) (gv ___stringlit_101);
        cstring Ers (bytes_of [10]) (gv ___stringlit_7))
 POST [ tvoid ] PROP () RETURN ()
   SEP (world gv;
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdout_FILE) (gv _stdout);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stdin_FILE) (gv _stdin);
        cstring Ers (bytes_of [62;32]) (gv ___stringlit_101);
        cstring Ers (bytes_of [10]) (gv ___stringlit_7)).

Definition fileError_spec :=
 DECLARE _fileError
 WITH gv : globals, m : val, p : val, sh1 : share, s1 : list byte,
      sh2 : share, s2 : list byte
 PRE [ tptr tschar, tptr tschar ]
   PROP (readable_share sh1; readable_share sh2) PARAMS (m; p) GLOBALS (gv)
   SEP (cstring sh1 s1 m; cstring sh2 s2 p;
        cstring Ers (bytes_of [34;46;10]) (gv ___stringlit_102);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        world gv)
 POST [ tvoid ] PROP () RETURN ()
   SEP (cstring sh1 s1 m; cstring sh2 s2 p;
        cstring Ers (bytes_of [34;46;10]) (gv ___stringlit_102);
        data_at Ers (tptr (Tstruct __IO_FILE noattr)) (gv ___stderr_FILE) (gv _stderr);
        world gv).

Definition readFile_spec :=
 DECLARE _readFile
 WITH gv : globals, p : val
 PRE [ tptr tschar ] PROP () PARAMS (p) GLOBALS (gv) SEP (world gv)
 POST [ tptr tschar ] EX r : val, PROP () RETURN (r) SEP (world gv).

Definition runFile_spec :=
 DECLARE _runFile
 WITH gv : globals, p : val
 PRE [ tptr tschar ] PROP () PARAMS (p) GLOBALS (gv) SEP (world gv)
 POST [ tvoid ] PROP () RETURN () SEP (world gv).

(* ===================== Gprog ===================== *)


(* a table key is NULL or a string of the object list *)
Definition key_ok (objs : list (val * Z)) (en : reptype tEntry) : Prop :=
  fst en = nullval \/ In (fst en, 6) objs.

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

(* ===================== memory.c / object.c ===================== *)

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

Definition new_pre (gv : globals) (ob : val) (objs : list (val * Z)) : mpred :=
  mem_mgr gv * field_at Ews tVM (DOT _objects) ob (gv _vm) * objlist objs ob.
Definition new_post (gv : globals) (q : val) (k : Z) (objs : list (val * Z)) : mpred :=
  mem_mgr gv * field_at Ews tVM (DOT _objects) q (gv _vm) * objlist ((q, k) :: objs) q.

Definition newFunction_spec :=
 DECLARE _newFunction
 WITH gv : globals, ob : val, objs : list (val * Z)
 PRE [ ] PROP () PARAMS () GLOBALS (gv) SEP (new_pre gv ob objs)
 POST [ tptr tFunction ] EX q : val, PROP (isptr q) RETURN (q) SEP (new_post gv q 3 objs).

Definition newNative_spec :=
 DECLARE _newNative
 WITH gv : globals, ob : val, objs : list (val * Z), f : val
 PRE [ tptr NativeFnT ] PROP () PARAMS (f) GLOBALS (gv) SEP (new_pre gv ob objs)
 POST [ tptr tNative ] EX q : val, PROP (isptr q) RETURN (q) SEP (new_post gv q 5 objs).

Definition newClass_spec :=
 DECLARE _newClass
 WITH gv : globals, ob : val, objs : list (val * Z), n : val
 PRE [ tptr tString ] PROP () PARAMS (n) GLOBALS (gv) SEP (new_pre gv ob objs)
 POST [ tptr tClass ] EX q : val, PROP (isptr q) RETURN (q) SEP (new_post gv q 1 objs).

Definition newInstance_spec :=
 DECLARE _newInstance
 WITH gv : globals, ob : val, objs : list (val * Z), kl : val
 PRE [ tptr tClass ] PROP () PARAMS (kl) GLOBALS (gv) SEP (new_pre gv ob objs)
 POST [ tptr tInstance ] EX q : val, PROP (isptr q) RETURN (q) SEP (new_post gv q 4 objs).

Definition newUpvalue_spec :=
 DECLARE _newUpvalue
 WITH gv : globals, ob : val, objs : list (val * Z), s : val
 PRE [ tptr tValue ] PROP () PARAMS (s) GLOBALS (gv) SEP (new_pre gv ob objs)
 POST [ tptr tUpvalue ] EX q : val, PROP (isptr q) RETURN (q) SEP (new_post gv q 7 objs).

Definition newBoundMethod_spec :=
 DECLARE _newBoundMethod
 WITH gv : globals, ob : val, objs : list (val * Z), r : val, m : val,
      sh : share, v : reptype tValue
 PRE [ tptr tValue, tptr tClosure ]
   PROP (readable_share sh; value_ok v) PARAMS (r; m) GLOBALS (gv)
   SEP (new_pre gv ob objs; data_at sh tValue v r)
 POST [ tptr tBound ] EX q : val, PROP (isptr q) RETURN (q)
   SEP (new_post gv q 0 objs; data_at sh tValue v r).

Definition newClosure_spec :=
 DECLARE _newClosure
 WITH gv : globals, ob : val, objs : list (val * Z), f : val, sh : share, n : Z
 PRE [ tptr tFunction ]
   PROP (readable_share sh; 0 <= n <= 256) PARAMS (f) GLOBALS (gv)
   SEP (new_pre gv ob objs; field_at sh tFunction (DOT _upvalueCount) (vint n) f)
 POST [ tptr tClosure ] EX q : val, PROP (isptr q) RETURN (q)
   SEP (new_post gv q 2 objs; field_at sh tFunction (DOT _upvalueCount) (vint n) f).

(* ===================== table.c ===================== *)

Definition findEntry_spec :=
 DECLARE _findEntry
 WITH sh : share, e : val, cap : Z, es : list (reptype tEntry), key : val,
      objs : list (val * Z), ob : val
 PRE [ tptr tEntry, tint, tptr tString ]
   PROP (readable_share sh; 0 < cap <= Int.max_signed; Zlength es = cap;
         Forall entry_ok es; Forall (key_ok objs) es; In (key, 6) objs)
   PARAMS (e; vint cap; key)
   SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob)
 POST [ tptr tEntry ] EX i : Z,
   PROP (0 <= i < cap; fst (Znth i es) = nullval \/ fst (Znth i es) = key)
   RETURN (field_address (tarray tEntry cap) (SUB i) e)
   SEP (data_at sh (tarray tEntry cap) es e; objlist objs ob).

Definition tableGet_spec :=
 DECLARE _tableGet
 WITH sht : share, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, objs : list (val * Z), ob : val, vp : val
 PRE [ tptr tTable, tptr tString, tptr tValue ]
   PROP (readable_share sht; 0 <= cnt <= Int.max_signed; cap = 0 -> cnt = 0;
         Forall (key_ok objs) es; In (key, 6) objs)
   PARAMS (t; key; vp)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist objs ob; data_at_ Ews tValue vp)
 POST [ tbool ] EX b : bool, EX v : reptype tValue,
   PROP (b = true -> value_ok v) RETURN (Val.of_bool b)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist objs ob; if b then data_at Ews tValue v vp else data_at_ Ews tValue vp).

Definition tableDelete_spec :=
 DECLARE _tableDelete
 WITH t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, objs : list (val * Z), ob : val
 PRE [ tptr tTable, tptr tString ]
   PROP (0 <= cnt <= Int.max_signed; cap = 0 -> cnt = 0;
         Forall (key_ok objs) es; In (key, 6) objs)
   PARAMS (t; key)
   SEP (data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e; objlist objs ob)
 POST [ tbool ] EX b : bool, EX es' : list (reptype tEntry),
   PROP (Forall (key_ok objs) es') RETURN (Val.of_bool b)
   SEP (data_at Ews tTable (table_val cnt cap e) t; table_heap cap es' e; objlist objs ob).

Definition adjustCapacity_spec :=
 DECLARE _adjustCapacity
 WITH gv : globals, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      objs : list (val * Z), ob : val, c : Z
 PRE [ tptr tTable, tint ]
   PROP (0 < c <= 16777216; 0 <= cnt <= Int.max_signed; Forall (key_ok objs) es)
   PARAMS (t; vint c) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist objs ob)
 POST [ tvoid ] EX cnt' : Z, EX es' : list (reptype tEntry), EX e' : val,
   PROP (0 <= cnt' <= cap; Forall (key_ok objs) es') RETURN ()
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt' c e') t; table_heap c es' e';
        objlist objs ob).

Definition tableSet_spec :=
 DECLARE _tableSet
 WITH gv : globals, t : val, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      key : val, objs : list (val * Z), ob : val, shv : share, vp : val, v : reptype tValue
 PRE [ tptr tTable, tptr tString, tptr tValue ]
   PROP (readable_share shv; value_ok v; 0 <= cnt < 16777216; cap <= 8388608;
         cap = 0 -> cnt = 0; Forall (key_ok objs) es; In (key, 6) objs)
   PARAMS (t; key; vp) GLOBALS (gv)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt cap e) t; table_heap cap es e;
        objlist objs ob; data_at shv tValue v vp)
 POST [ tbool ] EX b : bool, EX cnt' : Z, EX cap' : Z, EX es' : list (reptype tEntry), EX e' : val,
   PROP (0 <= cnt' <= Z.max (cnt + 1) (cap + 1); 0 < cap' <= Z.max 8 (2 * cap);
         Forall (key_ok objs) es')
   RETURN (Val.of_bool b)
   SEP (mem_mgr gv; data_at Ews tTable (table_val cnt' cap' e') t; table_heap cap' es' e';
        objlist objs ob; data_at shv tValue v vp).

(* looks up an interned string with the given bytes and hash; the table's keys are strings
   of the object list *)
Definition tableFindString_spec :=
 DECLARE _tableFindString
 WITH gv : globals, t : val, sht : share, cnt : Z, cap : Z, es : list (reptype tEntry), e : val,
      objs : list (val * Z), ob : val, c : val, shc : share, b : list byte, h : int
 PRE [ tptr tTable, tptr tschar, tint, tuint ]
   PROP (readable_share sht; readable_share shc; Zlength b <= Int.max_signed;
         cap = 0 -> cnt = 0; Forall (key_ok objs) es)
   PARAMS (t; c; vint (Zlength b); Vint h) GLOBALS (gv)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e; objlist objs ob;
        data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c)
 POST [ tptr tString ] EX r : val,
   PROP (r = nullval \/ In (r, 6) objs)
   RETURN (r)
   SEP (data_at sht tTable (table_val cnt cap e) t; table_heap cap es e; objlist objs ob;
        data_at shc (tarray tschar (Zlength b)) (map Vbyte b) c).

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
  declaration_spec; statement_spec; compile_spec; reallocate_spec; freeObject_spec;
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
