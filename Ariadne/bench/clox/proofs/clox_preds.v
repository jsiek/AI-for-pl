(* Representation predicates for clox's data structures (the redesigned
   invariant, ../DESIGN_WORLD.md).

   Every object of vm.objects is in the universe U, a list of
   (pointer, kind) pairs in list order (new objects at the head).  An
   object's fields say which objects of U its pointers refer to; U only
   grows (nothing is freed before freeVM), so these facts stay true.
   An object may be lent out of the list (objlist_l): its node is then
   owned elsewhere (the compiler's functions, the open upvalues, an object
   run is working on). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox.

Local Open Scope logic.

Notation vint z := (Vint (Int.repr z)).

Notation tValue := (Tstruct __661 noattr).
Notation tVArr := (Tstruct __663 noattr).
Notation tChunk := (Tstruct __734 noattr).
Notation tEntry := (Tstruct __747 noattr).
Notation tTable := (Tstruct __749 noattr).
Notation tObj := (Tstruct _Obj noattr).
Notation tFunction := (Tstruct __784 noattr).
Notation tNative := (Tstruct __790 noattr).
Notation tString := (Tstruct _ObjString noattr).
Notation tUpvalue := (Tstruct _ObjUpvalue noattr).
Notation tClosure := (Tstruct __794 noattr).
Notation tClass := (Tstruct __796 noattr).
Notation tInstance := (Tstruct __798 noattr).
Notation tBound := (Tstruct __800 noattr).
Notation tFrame := (Tstruct __837 noattr).
Notation tVM := (Tstruct __839 noattr).
Notation tToken := (Tstruct __917 noattr).
Notation tParser := (Tstruct __926 noattr).
Notation tRule := (Tstruct __943 noattr).
Notation tLocal := (Tstruct __945 noattr).
Notation tUpv := (Tstruct __947 noattr).
Notation tCompiler := (Tstruct _Compiler noattr).
Notation tClassCompiler := (Tstruct _ClassCompiler noattr).
Notation tScanner := (Tstruct __1331 noattr).
Notation FILEp := (tptr (Tstruct __IO_FILE noattr)).

Definition bytes_of (l : list Z) : list byte := map Byte.repr l.

(* Fix 15: growCapacity never returns more than this; readFile reads at
   most this many bytes. *)
Definition MAXCAP : Z := 1073741824.

(* ---------- Values ---------- *)

Definition value_ok (v : reptype tValue) : Prop :=
  match v with (t, (b, (n, o))) =>
    tc_val tint t /\ tc_val tbool b /\ tc_val tdouble n /\ tc_val (tptr tObj) o
  end.

(* ---------- Value arrays ---------- *)

Definition varray_val (vals : list (reptype tValue)) (cap : Z) (arr : val)
  : reptype tVArr := (vint cap, (vint (Zlength vals), arr)).

Definition varray_heap (vals : list (reptype tValue)) (cap : Z) (arr : val) : mpred :=
  !! (Zlength vals <= cap <= Int.max_signed /\ Forall value_ok vals) &&
  (if zeq cap 0 then !! (arr = nullval) && emp
   else (malloc_token Ews (tarray tValue cap) arr *
        data_at Ews (tarray tValue cap)
          (vals ++ Zrepeat (default_val tValue) (cap - Zlength vals)) arr)%logic).

(* ---------- Chunks ---------- *)

Definition chunk_val (bs ls : list Z) (cap : Z) (code lines : val)
   (vals : list (reptype tValue)) (vcap : Z) (varr : val) : reptype tChunk :=
  (vint (Zlength bs), (vint cap, (code, (lines, varray_val vals vcap varr)))).

Definition chunk_heap (bs ls : list Z) (cap : Z) (code lines : val)
   (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  !! (Zlength ls = Zlength bs /\ Zlength bs <= cap <= Int.max_signed /\
      Forall (fun b => 0 <= b <= Byte.max_unsigned) bs /\
      Forall (fun l => Int.min_signed <= l <= Int.max_signed) ls) &&
  (if zeq cap 0 then !! (code = nullval /\ lines = nullval) && emp
   else (malloc_token Ews (tarray tuchar cap) code *
        data_at Ews (tarray tuchar cap)
          (map (fun b => Vint (Int.repr b)) bs ++ Zrepeat Vundef (cap - Zlength bs)) code *
        malloc_token Ews (tarray tint cap) lines *
        data_at Ews (tarray tint cap)
          (map (fun b => Vint (Int.repr b)) ls ++ Zrepeat Vundef (cap - Zlength ls)) lines)%logic) *
  varray_heap vals vcap varr.

(* ---------- Tables ---------- *)

Definition entry_ok (e : reptype tEntry) : Prop :=
  match e with (k, v) => tc_val (tptr tString) k /\ value_ok v end.

Definition table_heap (cap : Z) (es : list (reptype tEntry)) (e : val) : mpred :=
  !! (0 <= cap <= Int.max_signed /\ Zlength es = cap /\ Forall entry_ok es) &&
  (if zeq cap 0 then !! (e = nullval) && emp
   else (malloc_token Ews (tarray tEntry cap) e * data_at Ews (tarray tEntry cap) es e)%logic).

Definition table_val (cnt cap : Z) (e : val) : reptype tTable := (vint cnt, (vint cap, e)).

Definition obj_type (k : Z) : type :=
  match k with
  | 0 => tBound | 1 => tClass | 2 => tClosure | 3 => tFunction
  | 4 => tInstance | 5 => tNative | 6 => tString | _ => tUpvalue
  end.

(* ---------- The universe ---------- *)

Definition universe := list (val * Z).

Definition head_ptr (l : list (val * Z)) : val :=
  match l with nil => nullval | (q, _) :: _ => q end.

(* the pointer after q in the list (the `next` of q's header) *)
Fixpoint next_of (q : val) (U : universe) : val :=
  match U with
  | nil => nullval
  | (q', _) :: U' => if Val.eq q q' then head_ptr U' else next_of q U'
  end.

Definition U_ok (U : universe) : Prop :=
  NoDup (map fst U) /\ Forall (fun e => isptr (fst e) /\ 0 <= snd e <= 7) U.

(* U' is U with new objects in front *)
Definition grows (U U' : universe) : Prop := exists l, U' = l ++ U.

Definition null_or (U : universe) (k : Z) (p : val) : Prop := p = nullval \/ In (p, k) U.

(* a Value whose object, if it is one, is an object of U *)
Definition value_in (U : universe) (v : reptype tValue) : Prop :=
  match v with (t, (b, (n, o))) =>
    (exists z, t = vint z /\ 0 <= z <= 3) /\ tc_val tbool b /\ tc_val tdouble n /\
    is_pointer_or_null o /\ (t = vint 3 -> exists k, In (o, k) U)
  end.

Definition entry_in (U : universe) (e : reptype tEntry) : Prop :=
  null_or U 6 (fst e) /\ value_in U (snd e).

(* a table's count, capacity and entries *)
Definition table_in (U : universe) (cnt cap : Z) (es : list (reptype tEntry)) : Prop :=
  0 <= cnt <= cap /\ cap <= MAXCAP /\ Forall (entry_in U) es.

(* a Table struct value and the entry array it owns *)
Definition table_at (U : universe) (tv : reptype tTable) : mpred :=
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (tv = table_val cnt cap e /\ table_in U cnt cap es) && table_heap cap es e.

(* an entry of a class's method table: if it has a key, its value is a
   closure of U (owner-approved, 2026-12-11) *)
Definition meth_ok (U : universe) (e : reptype tEntry) : Prop :=
  fst e <> nullval -> exists b n o, snd e = (vint 3, (b, (n, o))) /\ In (o, 2) U.

(* a class's method table: a table whose entries are methods *)
Definition meth_at (U : universe) (tv : reptype tTable) : mpred :=
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (tv = table_val cnt cap e /\ table_in U cnt cap es /\ Forall (meth_ok U) es) &&
    table_heap cap es e.

(* a slot of vm.stack: &vm.stack[j] *)
Definition stack_slot (gv : globals) (j : Z) : val :=
  offset_val (sizeof tValue * j) (field_address tVM (DOT _stack) (gv _vm)).

(* ---------- Objects ---------- *)

(* A function's fields (ObjFunction minus its header), with the facts the
   VM and the compiler need. *)
Definition fun_body (U : universe) (p : val) (ar uc : Z) (nm : val)
    (bs ls : list Z) (cap : Z) (code lines : val)
    (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  !! (0 <= ar <= Int.max_signed /\ 0 <= uc <= 256 /\ null_or U 6 nm /\
      Forall (value_in U) vals /\ cap <= MAXCAP /\ vcap <= MAXCAP) &&
  field_at Ews tFunction (DOT _arity) (vint ar) p *
  field_at Ews tFunction (DOT _upvalueCount) (vint uc) p *
  field_at Ews tFunction (DOT _name) nm p *
  field_at Ews tFunction (DOT _chunk) (chunk_val bs ls cap code lines vals vcap varr) p *
  chunk_heap bs ls cap code lines vals vcap varr.

(* The fields of an object other than its header, what it owns, and which
   objects of U its pointers refer to. *)
Definition obj_body (gv : globals) (U : universe) (k : Z) (p : val) : mpred :=
  match k with
  | 0 => EX r : reptype tValue, EX m : val,
           !! (value_in U r /\ In (m, 2) U) &&
           field_at Ews tBound (DOT _receiver) r p * field_at Ews tBound (DOT _method) m p
  | 1 => EX n : val, EX tv : reptype tTable,
           !! In (n, 6) U &&
           field_at Ews tClass (DOT _name) n p *
           field_at Ews tClass (DOT _methods) tv p * meth_at U tv
  | 2 => EX f : val, EX n : Z, EX ups : val, EX us : list val,
           !! (In (f, 3) U /\ 0 <= n <= 256 /\ Zlength us = n /\ Forall (null_or U 7) us) &&
           field_at Ews tClosure (DOT _function) f p *
           field_at Ews tClosure (DOT _upvalueCount) (vint n) p *
           field_at Ews tClosure (DOT _upvalues) ups p * spacer Ews 36 40 p *
           (if zeq n 0 then !! (ups = nullval) && emp
            else (malloc_token Ews (tarray (tptr tUpvalue) n) ups *
                 data_at Ews (tarray (tptr tUpvalue) n) us ups)%logic)
  | 3 => EX ar : Z, EX uc : Z, EX nm : val,
         EX bs : list Z, EX ls : list Z, EX cap : Z, EX code : val, EX lines : val,
         EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
           fun_body U p ar uc nm bs ls cap code lines vals vcap varr
  | 4 => EX kl : val, EX tv : reptype tTable,
           !! In (kl, 1) U &&
           field_at Ews tInstance (DOT _klass) kl p *
           field_at Ews tInstance (DOT _fields) tv p * table_at U tv
  | 5 => field_at Ews tNative (DOT _function) (gv _clockNative) p
  | 6 => EX s : list byte, EX cp : val, EX h : int,
           !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
           field_at Ews tString (DOT _length) (vint (Zlength s)) p *
           field_at Ews tString (DOT _chars) cp p *
           field_at Ews tString (DOT _hash) (Vint h) p *
           spacer Ews 20 24 p * spacer Ews 36 40 p *
           malloc_token Ews (tarray tschar (Zlength s + 1)) cp *
           data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp
  | _ => (* an upvalue not on the open list: closed (location is its own
            `closed`), or left open by a runtime error (a stack slot) *)
         EX loc : val, EX c : reptype tValue, EX nx : val,
           !! (value_in U c /\ is_pointer_or_null nx /\
               (loc = field_address tUpvalue (DOT _closed) p \/
                exists i, 0 <= i < 16384 /\ loc = stack_slot gv i)) &&
           field_at Ews tUpvalue (DOT _location) loc p *
           field_at Ews tUpvalue (DOT _closed) c p *
           field_at Ews tUpvalue (DOT _next) nx p
  end.

(* one object: its allocation, header and body *)
Definition node (gv : globals) (U : universe) (q : val) (k : Z) (nx : val) : mpred :=
  malloc_token Ews (tarray (obj_type k) 1) q * data_at Ews tObj (vint k, nx) q *
  obj_body gv U k q.

(* The list l (a suffix of U), with the objects whose pointers are in L
   lent out.  vm.objects = head_ptr U. *)
Fixpoint objlist_l (gv : globals) (U : universe) (L : list val) (l : list (val * Z)) : mpred :=
  match l with
  | nil => emp
  | (q, k) :: l' =>
      (if in_dec Val.eq q L then emp else node gv U q k (head_ptr l')) *
      objlist_l gv U L l'
  end.

(* A function lent out of the list, its fields explicit (the compiler's). *)
Definition fun_node (gv : globals) (U : universe) (f : val) (ar uc : Z) (nm : val)
    (bs ls : list Z) (cap : Z) (code lines : val)
    (vals : list (reptype tValue)) (vcap : Z) (varr : val) : mpred :=
  malloc_token Ews (tarray tFunction 1) f * data_at Ews tObj (vint 3, next_of f U) f *
  fun_body U f ar uc nm bs ls cap code lines vals vcap varr.

(* The open upvalues, vm.openUpvalues first: (upvalue, stack index),
   the indices decreasing; each lent out of the list. *)
Fixpoint open_chain (gv : globals) (U : universe) (os : list (val * Z)) (p : val) : mpred :=
  match os with
  | nil => !! (p = nullval) && emp
  | (u, i) :: os' =>
      EX c : reptype tValue,
      !! (p = u /\ In (u, 7) U /\ value_in U c /\ 0 <= i < 16384 /\
          Forall (fun e => snd e < i) os') &&
      malloc_token Ews (tarray tUpvalue 1) u * data_at Ews tObj (vint 7, next_of u U) u *
      field_at Ews tUpvalue (DOT _location) (stack_slot gv i) u *
      field_at Ews tUpvalue (DOT _closed) c u *
      field_at Ews tUpvalue (DOT _next) (head_ptr os') u *
      open_chain gv U os' (head_ptr os')
  end.

(* ---------- The VM ---------- *)

(* a call frame: a closure of U, ip an index (fix 14), slots = &stack[j] *)
Definition frame_in (gv : globals) (U : universe) (fr : reptype tFrame) (j : Z) : Prop :=
  match fr with (cl, (ip, sl)) =>
    In (cl, 2) U /\ (exists k, ip = vint k /\ 0 <= k <= Int.max_signed) /\
    sl = stack_slot gv j
  end.

(* The lent objects: objects of U, none a string (strings are never lent,
   so every string can be read from the list). *)
Definition lent_ok (U : universe) (L : list val) : Prop :=
  NoDup L /\ Forall (fun q => exists k, k <> 6 /\ In (q, k) U) L.

(* vm with one frame per element of js (frame a's slots = &stack[js[a]],
   the js nondecreasing), stackTop = &stack[t], the stack's 16384 values
   stk; the objects in L lent out; vm.initString a string of U
   (owner-approved, 2026-12-12). *)
Definition vm_state (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val, EX os : list (val * Z),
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

(* the VM while initVM sets vm.initString up: initString NULL allowed *)
Definition vm_state0 (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  EX frs : list (reptype tFrame), EX gl : reptype tTable, EX st : reptype tTable,
  EX ini : val, EX os : list (val * Z),
    !! (Zlength frs = 64 /\ Zlength js <= 64 /\
        (forall a, 0 <= a < Zlength js -> frame_in gv U (Znth a frs) (Znth a js)) /\
        (forall a b, 0 <= a <= b /\ b < Zlength js -> Znth a js <= Znth b js) /\
        Forall (fun j => 0 <= j <= t) js /\
        Zlength stk = 16384 /\ Forall (value_in U) stk /\ 0 <= t <= 16384 /\
        null_or U 6 ini /\ U_ok U /\ lent_ok U L /\
        Forall (fun q => ~ In q (map fst os)) L) &&
    data_at Ews tVM (frs, (vint (Zlength js), (stk, (stack_slot gv t, (gl, (st, (ini,
      (head_ptr os, head_ptr U)))))))) (gv _vm) *
    table_at U gl * table_at U st *
    open_chain gv U os (head_ptr os) *
    objlist_l gv U (L ++ map fst os) U.

(* ---------- Constant data ---------- *)

(* The parse rules, as rules[] is initialised (never written). *)
Definition rules_init (gv : globals) : reptype (tarray tRule 40) :=
  [(gv _grouping, (gv _call_, vint 9));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (gv _dot, vint 9));
   (gv _unary, (gv _binary, vint 6));
   (nullval, (gv _binary, vint 6));
   (nullval, (nullval, vint 0));
   (nullval, (gv _binary, vint 7));
   (nullval, (gv _binary, vint 7));
   (gv _unary, (nullval, vint 0));
   (nullval, (gv _binary, vint 4));
   (nullval, (nullval, vint 0));
   (nullval, (gv _binary, vint 4));
   (nullval, (gv _binary, vint 5));
   (nullval, (gv _binary, vint 5));
   (nullval, (gv _binary, vint 5));
   (nullval, (gv _binary, vint 5));
   (gv _variable, (nullval, vint 0));
   (gv _string, (nullval, vint 0));
   (gv _number, (nullval, vint 0));
   (nullval, (gv _and_, vint 3));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (gv _literal, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (gv _literal, (nullval, vint 0));
   (nullval, (gv _or_, vint 2));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (gv _super_, (nullval, vint 0));
   (gv _this_, (nullval, vint 0));
   (gv _literal, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0));
   (nullval, (nullval, vint 0))].

Definition lit_table : list (ident * list byte) :=
  [(___stringlit_1, bytes_of [91;108;105;110;101;32]);
   (___stringlit_2, bytes_of [93;32;69;114;114;111;114]);
   (___stringlit_3, bytes_of [32;97;116;32;39]);
   (___stringlit_4, bytes_of [39]);
   (___stringlit_5, bytes_of [32;97;116;32;101;110;100]);
   (___stringlit_6, bytes_of [58;32]);
   (___stringlit_7, bytes_of [10]);
   (___stringlit_8, bytes_of [76;111;111;112;32;98;111;100;121;32;116;111;111;32;108;97;114;103;101;46]);
   (___stringlit_9, bytes_of [84;111;111;32;109;97;110;121;32;99;111;110;115;116;97;110;116;115;32;105;110;32;111;110;101;32;99;104;117;110;107;46]);
   (___stringlit_10, bytes_of [84;111;111;32;109;117;99;104;32;99;111;100;101;32;116;111;32;106;117;109;112;32;111;118;101;114;46]);
   (___stringlit_11, bytes_of []);
   (___stringlit_12, bytes_of [116;104;105;115]);
   (___stringlit_13, bytes_of [67;97;110;39;116;32;114;101;97;100;32;108;111;99;97;108;32;118;97;114;105;97;98;108;101;32;105;110;32;105;116;115;32;111;119;110;32;105;110;105;116;105;97;108;105;122;101;114;46]);
   (___stringlit_14, bytes_of [84;111;111;32;109;97;110;121;32;99;108;111;115;117;114;101;32;118;97;114;105;97;98;108;101;115;32;105;110;32;102;117;110;99;116;105;111;110;46]);
   (___stringlit_15, bytes_of [84;111;111;32;109;97;110;121;32;108;111;99;97;108;32;118;97;114;105;97;98;108;101;115;32;105;110;32;102;117;110;99;116;105;111;110;46]);
   (___stringlit_16, bytes_of [65;108;114;101;97;100;121;32;97;32;118;97;114;105;97;98;108;101;32;119;105;116;104;32;116;104;105;115;32;110;97;109;101;32;105;110;32;116;104;105;115;32;115;99;111;112;101;46]);
   (___stringlit_17, bytes_of [67;97;110;39;116;32;104;97;118;101;32;109;111;114;101;32;116;104;97;110;32;50;53;53;32;97;114;103;117;109;101;110;116;115;46]);
   (___stringlit_18, bytes_of [69;120;112;101;99;116;32;39;41;39;32;97;102;116;101;114;32;97;114;103;117;109;101;110;116;115;46]);
   (___stringlit_19, bytes_of [69;120;112;101;99;116;32;112;114;111;112;101;114;116;121;32;110;97;109;101;32;97;102;116;101;114;32;39;46;39;46]);
   (___stringlit_20, bytes_of [69;120;112;101;99;116;32;39;41;39;32;97;102;116;101;114;32;101;120;112;114;101;115;115;105;111;110;46]);
   (___stringlit_21, bytes_of [67;97;110;39;116;32;117;115;101;32;39;115;117;112;101;114;39;32;105;110;32;97;32;99;108;97;115;115;32;119;105;116;104;32;110;111;32;115;117;112;101;114;99;108;97;115;115;46]);
   (___stringlit_22, bytes_of [67;97;110;39;116;32;117;115;101;32;39;115;117;112;101;114;39;32;111;117;116;115;105;100;101;32;111;102;32;97;32;99;108;97;115;115;46]);
   (___stringlit_23, bytes_of [69;120;112;101;99;116;32;39;46;39;32;97;102;116;101;114;32;39;115;117;112;101;114;39;46]);
   (___stringlit_24, bytes_of [69;120;112;101;99;116;32;115;117;112;101;114;99;108;97;115;115;32;109;101;116;104;111;100;32;110;97;109;101;46]);
   (___stringlit_25, bytes_of [115;117;112;101;114]);
   (___stringlit_26, bytes_of [67;97;110;39;116;32;117;115;101;32;39;116;104;105;115;39;32;111;117;116;115;105;100;101;32;111;102;32;97;32;99;108;97;115;115;46]);
   (___stringlit_27, bytes_of [69;120;112;101;99;116;32;101;120;112;114;101;115;115;105;111;110;46]);
   (___stringlit_28, bytes_of [73;110;118;97;108;105;100;32;97;115;115;105;103;110;109;101;110;116;32;116;97;114;103;101;116;46]);
   (___stringlit_29, bytes_of [69;120;112;101;99;116;32;39;125;39;32;97;102;116;101;114;32;98;108;111;99;107;46]);
   (___stringlit_30, bytes_of [69;120;112;101;99;116;32;39;40;39;32;97;102;116;101;114;32;102;117;110;99;116;105;111;110;32;110;97;109;101;46]);
   (___stringlit_31, bytes_of [67;97;110;39;116;32;104;97;118;101;32;109;111;114;101;32;116;104;97;110;32;50;53;53;32;112;97;114;97;109;101;116;101;114;115;46]);
   (___stringlit_32, bytes_of [69;120;112;101;99;116;32;112;97;114;97;109;101;116;101;114;32;110;97;109;101;46]);
   (___stringlit_33, bytes_of [69;120;112;101;99;116;32;39;41;39;32;97;102;116;101;114;32;112;97;114;97;109;101;116;101;114;115;46]);
   (___stringlit_34, bytes_of [69;120;112;101;99;116;32;39;123;39;32;98;101;102;111;114;101;32;102;117;110;99;116;105;111;110;32;98;111;100;121;46]);
   (___stringlit_35, bytes_of [69;120;112;101;99;116;32;109;101;116;104;111;100;32;110;97;109;101;46]);
   (___stringlit_36, bytes_of [105;110;105;116]);
   (___stringlit_37, bytes_of [69;120;112;101;99;116;32;99;108;97;115;115;32;110;97;109;101;46]);
   (___stringlit_38, bytes_of [69;120;112;101;99;116;32;115;117;112;101;114;99;108;97;115;115;32;110;97;109;101;46]);
   (___stringlit_39, bytes_of [65;32;99;108;97;115;115;32;99;97;110;39;116;32;105;110;104;101;114;105;116;32;102;114;111;109;32;105;116;115;101;108;102;46]);
   (___stringlit_40, bytes_of [69;120;112;101;99;116;32;39;123;39;32;98;101;102;111;114;101;32;99;108;97;115;115;32;98;111;100;121;46]);
   (___stringlit_41, bytes_of [69;120;112;101;99;116;32;39;125;39;32;97;102;116;101;114;32;99;108;97;115;115;32;98;111;100;121;46]);
   (___stringlit_42, bytes_of [69;120;112;101;99;116;32;102;117;110;99;116;105;111;110;32;110;97;109;101;46]);
   (___stringlit_43, bytes_of [69;120;112;101;99;116;32;118;97;114;105;97;98;108;101;32;110;97;109;101;46]);
   (___stringlit_44, bytes_of [69;120;112;101;99;116;32;39;59;39;32;97;102;116;101;114;32;118;97;114;105;97;98;108;101;32;100;101;99;108;97;114;97;116;105;111;110;46]);
   (___stringlit_45, bytes_of [69;120;112;101;99;116;32;39;59;39;32;97;102;116;101;114;32;101;120;112;114;101;115;115;105;111;110;46]);
   (___stringlit_46, bytes_of [69;120;112;101;99;116;32;39;40;39;32;97;102;116;101;114;32;39;102;111;114;39;46]);
   (___stringlit_47, bytes_of [69;120;112;101;99;116;32;39;59;39;32;97;102;116;101;114;32;108;111;111;112;32;99;111;110;100;105;116;105;111;110;46]);
   (___stringlit_48, bytes_of [69;120;112;101;99;116;32;39;41;39;32;97;102;116;101;114;32;102;111;114;32;99;108;97;117;115;101;115;46]);
   (___stringlit_49, bytes_of [69;120;112;101;99;116;32;39;40;39;32;97;102;116;101;114;32;39;105;102;39;46]);
   (___stringlit_50, bytes_of [69;120;112;101;99;116;32;39;41;39;32;97;102;116;101;114;32;99;111;110;100;105;116;105;111;110;46]);
   (___stringlit_51, bytes_of [69;120;112;101;99;116;32;39;59;39;32;97;102;116;101;114;32;118;97;108;117;101;46]);
   (___stringlit_52, bytes_of [67;97;110;39;116;32;114;101;116;117;114;110;32;102;114;111;109;32;116;111;112;45;108;101;118;101;108;32;99;111;100;101;46]);
   (___stringlit_53, bytes_of [67;97;110;39;116;32;114;101;116;117;114;110;32;97;32;118;97;108;117;101;32;102;114;111;109;32;97;110;32;105;110;105;116;105;97;108;105;122;101;114;46]);
   (___stringlit_54, bytes_of [69;120;112;101;99;116;32;39;59;39;32;97;102;116;101;114;32;114;101;116;117;114;110;32;118;97;108;117;101;46]);
   (___stringlit_55, bytes_of [69;120;112;101;99;116;32;39;40;39;32;97;102;116;101;114;32;39;119;104;105;108;101;39;46]);
   (___stringlit_56, bytes_of [60;115;99;114;105;112;116;62]);
   (___stringlit_57, bytes_of [60;102;110;32]);
   (___stringlit_58, bytes_of [62]);
   (___stringlit_59, bytes_of [117;112;118;97;108;117;101]);
   (___stringlit_60, bytes_of [60;110;97;116;105;118;101;32;102;110;62]);
   (___stringlit_61, bytes_of [32;105;110;115;116;97;110;99;101]);
   (___stringlit_62, bytes_of [104;105;108;101]);
   (___stringlit_63, bytes_of [97;114]);
   (___stringlit_64, bytes_of [117;101]);
   (___stringlit_65, bytes_of [105;115]);
   (___stringlit_66, bytes_of [117;112;101;114]);
   (___stringlit_67, bytes_of [101;116;117;114;110]);
   (___stringlit_68, bytes_of [114;105;110;116]);
   (___stringlit_69, bytes_of [114]);
   (___stringlit_70, bytes_of [105;108]);
   (___stringlit_71, bytes_of [102]);
   (___stringlit_72, bytes_of [110]);
   (___stringlit_73, bytes_of [108;115;101]);
   (___stringlit_74, bytes_of [108;97;115;115]);
   (___stringlit_75, bytes_of [110;100]);
   (___stringlit_76, bytes_of [85;110;116;101;114;109;105;110;97;116;101;100;32;115;116;114;105;110;103;46]);
   (___stringlit_77, bytes_of [85;110;101;120;112;101;99;116;101;100;32;99;104;97;114;97;99;116;101;114;46]);
   (___stringlit_78, bytes_of [110;105;108]);
   (___stringlit_79, bytes_of [102;97;108;115;101]);
   (___stringlit_80, bytes_of [116;114;117;101]);
   (___stringlit_81, bytes_of [93;32;105;110;32]);
   (___stringlit_82, bytes_of [40;41;10]);
   (___stringlit_83, bytes_of [115;99;114;105;112;116;10]);
   (___stringlit_84, bytes_of [39;46]);
   (___stringlit_85, bytes_of [69;120;112;101;99;116;101;100;32]);
   (___stringlit_86, bytes_of [32;97;114;103;117;109;101;110;116;115;32;98;117;116;32;103;111;116;32]);
   (___stringlit_87, bytes_of [46]);
   (___stringlit_88, bytes_of [99;108;111;99;107]);
   (___stringlit_89, bytes_of [83;116;97;99;107;32;111;118;101;114;102;108;111;119;46]);
   (___stringlit_90, bytes_of [67;97;110;32;111;110;108;121;32;99;97;108;108;32;102;117;110;99;116;105;111;110;115;32;97;110;100;32;99;108;97;115;115;101;115;46]);
   (___stringlit_91, bytes_of [85;110;100;101;102;105;110;101;100;32;112;114;111;112;101;114;116;121;32;39]);
   (___stringlit_92, bytes_of [79;110;108;121;32;105;110;115;116;97;110;99;101;115;32;104;97;118;101;32;109;101;116;104;111;100;115;46]);
   (___stringlit_93, bytes_of [83;116;114;105;110;103;32;116;111;111;32;108;111;110;103;46]);
   (___stringlit_94, bytes_of [73;110;118;97;108;105;100;32;98;121;116;101;99;111;100;101;46]);
   (___stringlit_95, bytes_of [83;117;112;101;114;99;108;97;115;115;32;109;117;115;116;32;98;101;32;97;32;99;108;97;115;115;46]);
   (___stringlit_96, bytes_of [79;112;101;114;97;110;100;32;109;117;115;116;32;98;101;32;97;32;110;117;109;98;101;114;46]);
   (___stringlit_97, bytes_of [79;112;101;114;97;110;100;115;32;109;117;115;116;32;98;101;32;110;117;109;98;101;114;115;46]);
   (___stringlit_98, bytes_of [79;112;101;114;97;110;100;115;32;109;117;115;116;32;98;101;32;116;119;111;32;110;117;109;98;101;114;115;32;111;114;32;116;119;111;32;115;116;114;105;110;103;115;46]);
   (___stringlit_99, bytes_of [79;110;108;121;32;105;110;115;116;97;110;99;101;115;32;104;97;118;101;32;102;105;101;108;100;115;46]);
   (___stringlit_100, bytes_of [79;110;108;121;32;105;110;115;116;97;110;99;101;115;32;104;97;118;101;32;112;114;111;112;101;114;116;105;101;115;46]);
   (___stringlit_101, bytes_of [85;110;100;101;102;105;110;101;100;32;118;97;114;105;97;98;108;101;32;39]);
   (___stringlit_102, bytes_of [62;32]);
   (___stringlit_103, bytes_of [34;46;10]);
   (___stringlit_104, bytes_of [114;98]);
   (___stringlit_105, bytes_of [67;111;117;108;100;32;110;111;116;32;111;112;101;110;32;102;105;108;101;32;34]);
   (___stringlit_106, bytes_of [78;111;116;32;101;110;111;117;103;104;32;109;101;109;111;114;121;32;116;111;32;114;101;97;100;32;34]);
   (___stringlit_107, bytes_of [85;115;97;103;101;58;32;99;108;111;120;32;91;112;97;116;104;93;10])].

(* All string literals of the program (read-only). *)
Definition lits (gv : globals) : mpred :=
  fold_right sepcon emp (map (fun e => cstring Ers (snd e) (gv (fst e))) lit_table).

Definition is_lit (gv : globals) (m : val) (s : list byte) : Prop :=
  exists id, In (id, s) lit_table /\ m = gv id.

(* The three standard stream pointers (clox_vst.c, const). *)
Definition stdio (gv : globals) : mpred :=
  data_at Ers FILEp (gv ___stdin_FILE) (gv _stdin) *
  data_at Ers FILEp (gv ___stdout_FILE) (gv _stdout) *
  data_at Ers FILEp (gv ___stderr_FILE) (gv _stderr).

(* ---------- The scanner ---------- *)

Definition scanner_ok (s : list byte) (i j line : Z) : Prop :=
  0 <= i <= j /\ j <= Zlength s /\ 1 <= line <= j + 1 /\ Zlength s < Int.max_signed.

Definition scanner_at (gv : globals) (base : val) (i j line : Z) : mpred :=
  data_at Ews tScanner (offset_val i base, (offset_val j base, vint line)) (gv _scanner).

(* the character at the scanner's position (the terminator at the end) *)
Definition char_at (s : list byte) (j : Z) : byte := Znth j (s ++ [Byte.zero]).

(* The token the scanner returns with start = base+i, current = base+j:
   an error token (its message a literal), or the lexeme base[i..j)
   (empty only for TOKEN_EOF). *)
Definition tok_at (gv : globals) (base : val) (i j : Z) (t : reptype tToken) : Prop :=
  match t with (ty, (st, (len, ln))) =>
    tc_val tint ln /\
    ((ty = vint 38 /\ ((st = gv ___stringlit_76 /\ len = vint 20) \/
                       (st = gv ___stringlit_77 /\ len = vint 21))) \/
     (exists k, ty = vint k /\ 0 <= k < 40 /\ k <> 38 /\
                st = offset_val i base /\ len = vint (j - i) /\ (k <> 39 -> i < j) /\
                (k = 20 -> i + 2 <= j)))
  end.

(* ---------- The compiler ---------- *)

(* the literal texts a token may have: "", "this", "super" (initCompiler,
   syntheticToken) and the scanner's two error messages *)
Definition lit_tok (gv : globals) (st : val) (l : Z) : Prop :=
  (st = gv ___stringlit_11 /\ l = 0) \/ (st = gv ___stringlit_12 /\ l = 4) \/
  (st = gv ___stringlit_25 /\ l = 5) \/ (st = gv ___stringlit_76 /\ l = 20) \/
  (st = gv ___stringlit_77 /\ l = 21).

(* A token whose text is the source s at base (o = Some off: s[off..off+l))
   or a literal (o = None). *)
Definition tok_src (gv : globals) (s : list byte) (base : val)
    (t : reptype tToken) (o : option Z) : Prop :=
  match t with (ty, (st, (len, ln))) =>
    (exists k, ty = vint k /\ 0 <= k < 40) /\ tc_val tint ln /\
    exists l, len = vint l /\ 0 <= l /\
      match o with
      | Some off => st = offset_val off base /\ 0 <= off /\ off + l <= Zlength s
      | None => lit_tok gv st l
      end
  end.

Definition tok_typed (t : reptype tToken) : Prop :=
  match t with (ty, (st, (len, ln))) =>
    tc_val tint ty /\ tc_val (tptr tschar) st /\ tc_val tint len /\ tc_val tint ln
  end.

Definition tok_type (t : reptype tToken) : val := fst t.
Definition tok_len (t : reptype tToken) : val := fst (snd (snd t)).

(* The parser during a compilation.  If pv, previous is a token of the
   source (ending at or before the scanner's start i, non-empty unless
   TOKEN_EOF) or a literal; if cv, current is the scanner's last token
   (tok_at).  Before the first advance neither holds (the tokens are left
   from the last compilation, or zero). *)
Definition parser_in (gv : globals) (s : list byte) (base : val)
    (pv cv : bool) (i j : Z) (ps : reptype tParser) : Prop :=
  match ps with (cur, (prev, (he, pm))) =>
    tc_val tbool he /\ tc_val tbool pm /\ tok_typed cur /\ tok_typed prev /\
    (if pv then exists o, tok_src gv s base prev o /\
        (forall off l, o = Some off -> tok_len prev = vint l -> 0 <= l <= Int.max_signed ->
           off + l <= i /\ (tok_type prev <> vint 39 -> 1 <= l))
     else True) /\
    (if cv then tok_at gv base i j cur else True)
  end.

(* A token's text: start and length (its type and line may be unset, as
   in a compiler's slot 0, which initCompiler names "" or "this"). *)
Definition tok_text (gv : globals) (s : list byte) (base : val)
    (t : reptype tToken) (o : option Z) : Prop :=
  match t with (ty, (st, (len, ln))) =>
    exists l, len = vint l /\ 0 <= l /\
      match o with
      | Some off => st = offset_val off base /\ 0 <= off /\ off + l <= Zlength s
      | None => lit_tok gv st l
      end
  end.

(* a local: its name's text in the source or a literal *)
Definition local_in (gv : globals) (s : list byte) (base : val) (lc : reptype tLocal) : Prop :=
  match lc with (nm, (d, cap)) =>
    (exists o, tok_text gv s base nm o) /\ tc_val tint d /\ tc_val tbool cap
  end.

Definition upv_in (u : reptype tUpv) : Prop :=
  match u with (ix, isl) => tc_val tuchar ix /\ tc_val tbool isl end.

(* What the specs track of a compiler besides its struct and function:
   (scopeDepth, (localCount, its function's arity)) (owner-approved,
   2026-12-18).  A compiler of the chain: ((struct, hinfo), (function,
   that function's chunk count)). *)
Definition hinfo : Type := (Z * (Z * Z))%type.
Definition centry : Type := ((val * hinfo) * (val * Z))%type.

(* a local's depth *)
Definition loc_depth (l : reptype tLocal) : val := fst (snd l).

(* The chain of Compiler structs, current first.  Each struct is a local
   of a caller (Tsh); each function is lent out of the object list.  Slot 0
   is the compiler's own (depth 0), so localCount >= 1.  i + 1 bounds every
   scope depth and arity (each `{`, `for`, superclass and parameter is a
   token of the source consumed before the scanner's start i), so they
   cannot overflow. *)
Fixpoint compilers (gv : globals) (U : universe) (s : list byte) (base : val) (i : Z)
    (cs : list centry) (p : val) : mpred :=
  match cs with
  | nil => !! (p = nullval) && emp
  | ((c, h), (f, n)) :: cs' =>
      EX ty : Z, EX locs : list (reptype tLocal), EX lc : Z,
      EX ups : list (reptype tUpv), EX sd : Z,
      EX ar : Z, EX uc : Z, EX nm : val, EX bs : list Z, EX ls : list Z, EX cap : Z,
      EX code : val, EX lines : val, EX vals : list (reptype tValue), EX vcap : Z,
      EX varr : val,
        !! (p = c /\ 0 <= ty <= 3 /\ 1 <= lc <= 256 /\ Zlength locs = 256 /\
            Zlength ups = 256 /\ 0 <= sd <= i + 1 /\ ar <= i + 1 /\ Zlength bs = n /\
            In (f, 3) U /\ h = (sd, (lc, ar)) /\ loc_depth (Znth 0 locs) = vint 0 /\
            (forall a, 0 <= a < lc -> local_in gv s base (Znth a locs)) /\
            (forall a, 0 <= a < uc -> upv_in (Znth a ups))) &&
        data_at Tsh tCompiler (head_ptr (map (fun e => (fst (fst e), 0)) cs'),
          (f, (vint ty, (locs, (vint lc, (ups, vint sd)))))) c *
        fun_node gv U f ar uc nm bs ls cap code lines vals vcap varr *
        compilers gv U s base i cs' (head_ptr (map (fun e => (fst (fst e), 0)) cs'))
  end.

Definition cur_ptr (cs : list centry) : val := head_ptr (map (fun e => (fst (fst e), 0)) cs).
Definition fns (cs : list centry) : list val := map (fun e => fst (snd e)) cs.
Definition cptrs (cs : list centry) : list val := map (fun e => fst (fst e)) cs.

(* the ClassCompiler chain, currentClass first (locals of callers) *)
(* (owner-approved, 2026-12-18) each entry carries its hasSuperclass, so
   classDeclaration knows at its end whether it began a scope *)
Fixpoint classes (ccs : list (val * bool)) (p : val) : mpred :=
  match ccs with
  | nil => !! (p = nullval) && emp
  | (c, hs) :: ccs' =>
      !! (p = c) &&
      data_at Tsh tClassCompiler (head_ptr (map (fun q => (fst q, 0)) ccs'), Val.of_bool hs) c *
      classes ccs' (head_ptr (map (fun q => (fst q, 0)) ccs'))
  end.

Definition cls_ptr (ccs : list (val * bool)) : val := head_ptr (map (fun q => (fst q, 0)) ccs).

(* The VM with the constant data and the allocator: what every function
   that may allocate, push or report a runtime error needs. *)
Definition vmw (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  vm_state gv U L js t stk * lits gv * stdio gv * mem_mgr gv.

Definition vmw0 (gv : globals) (U : universe) (L : list val)
    (js : list Z) (t : Z) (stk : list (reptype tValue)) : mpred :=
  vm_state0 gv U L js t stk * lits gv * stdio gv * mem_mgr gv.

(* The whole state during a compilation of the source s (at base, share
   sh): the parser and scanner over s, the compiler and class chains, the
   rules, the VM (no frame; the compiler's functions and the objects in L
   lent out), the literals, the streams and the allocator.  i is the
   scanner's start. *)
Definition cstate (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs : list centry) (ccs : list (val * bool)) (L : list val)
    (pv cv : bool) (i : Z) : mpred :=
  EX j : Z, EX line : Z, EX ps : reptype tParser, EX t : Z, EX stk : list (reptype tValue),
    !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps) &&
    data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
    data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current) *
    compilers gv U s base i cs (cur_ptr cs) *
    data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) *
    classes ccs (cls_ptr ccs) *
    data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
    vmw gv U (fns cs ++ L) [] t stk.

(* cstate with the parser's value ps exposed (advance, check, string) *)
Definition cstate_ps (gv : globals) (U : universe) (sh : share) (s : list byte) (base : val)
    (cs : list centry) (ccs : list (val * bool)) (L : list val)
    (pv cv : bool) (i : Z) (ps : reptype tParser) : mpred :=
  EX j : Z, EX line : Z, EX t : Z, EX stk : list (reptype tValue),
    !! (readable_share sh /\ scanner_ok s i j line /\ parser_in gv s base pv cv i j ps) &&
    data_at Ews tParser ps (gv _parser) * scanner_at gv base i j line * cstring sh s base *
    data_at Ews (tptr tCompiler) (cur_ptr cs) (gv _current) *
    compilers gv U s base i cs (cur_ptr cs) *
    data_at Ews (tptr tClassCompiler) (cls_ptr ccs) (gv _currentClass) *
    classes ccs (cls_ptr ccs) *
    data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules) *
    vmw gv U (fns cs ++ L) [] t stk.

Lemma cstate_ps_in : forall gv U sh s base cs ccs L pv cv i,
  cstate gv U sh s base cs ccs L pv cv i |-- EX ps, cstate_ps gv U sh s base cs ccs L pv cv i ps.
Proof.
  intros. unfold cstate, cstate_ps. Intros j line ps t stk. Exists ps j line t stk. entailer!.
Qed.

Lemma cstate_ps_out : forall gv U sh s base cs ccs L pv cv i ps,
  cstate_ps gv U sh s base cs ccs L pv cv i ps |-- cstate gv U sh s base cs ccs L pv cv i.
Proof.
  intros. unfold cstate, cstate_ps. Intros j line t stk. Exists j line ps t stk. entailer!.
Qed.

Lemma cstate_ps_facts : forall gv U sh s base cs ccs L pv cv i ps,
  cstate_ps gv U sh s base cs ccs L pv cv i ps |--
  !! (exists j line, scanner_ok s i j line /\ parser_in gv s base pv cv i j ps).
Proof.
  intros. unfold cstate_ps. Intros j line t stk. apply prop_right. eauto.
Qed.

(* ---------- The whole state between compilations ---------- *)

(* the compiler's globals when no compilation runs *)
Definition cidle (gv : globals) : mpred :=
  (EX ps : reptype tParser,
     !! (match ps with (cur, (prev, (he, pm))) =>
           tok_typed cur /\ tok_typed prev /\ tc_val tbool he /\ tc_val tbool pm end) &&
     data_at Ews tParser ps (gv _parser)) *
  data_at_ Ews tScanner (gv _scanner) *
  data_at Ews (tptr tCompiler) nullval (gv _current) *
  data_at Ews (tptr tClassCompiler) nullval (gv _currentClass) *
  data_at Ews (tarray tRule 40) (rules_init gv) (gv _rules).

(* The state outside the compiler: no call frame, no object lent. *)
Definition world (gv : globals) (U : universe) : mpred :=
  cidle gv * (EX t : Z, EX stk : list (reptype tValue), vmw gv U [] [] t stk).

(* the state after a call, from world gv U *)
Definition world_post (gv : globals) (U : universe) : mpred :=
  EX U' : universe, !! grows U U' && world gv U'.
