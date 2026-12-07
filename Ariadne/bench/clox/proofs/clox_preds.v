(* Representation predicates for clox's data structures. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox.

Local Open Scope logic.

Notation vint z := (Vint (Int.repr z)).

Notation tValue := (Tstruct __661 noattr).
Notation tVArr := (Tstruct __663 noattr).
Notation tChunk := (Tstruct __732 noattr).
Notation tEntry := (Tstruct __745 noattr).
Notation tTable := (Tstruct __747 noattr).
Notation tObj := (Tstruct _Obj noattr).
Notation tFunction := (Tstruct __782 noattr).
Notation tNative := (Tstruct __788 noattr).
Notation tString := (Tstruct _ObjString noattr).
Notation tUpvalue := (Tstruct _ObjUpvalue noattr).
Notation tClosure := (Tstruct __792 noattr).
Notation tClass := (Tstruct __794 noattr).
Notation tInstance := (Tstruct __796 noattr).
Notation tBound := (Tstruct __798 noattr).
Notation tFrame := (Tstruct __831 noattr).
Notation tVM := (Tstruct __833 noattr).
Notation tToken := (Tstruct __908 noattr).
Notation tParser := (Tstruct __917 noattr).
Notation tRule := (Tstruct __934 noattr).
Notation tCompiler := (Tstruct _Compiler noattr).
Notation tClassCompiler := (Tstruct _ClassCompiler noattr).
Notation tScanner := (Tstruct __1290 noattr).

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

(* A table stored at p, with its entry array. *)
Definition table_rep (p : val) : mpred :=
  EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
    !! (0 <= cnt <= Int.max_signed) &&
    data_at Ews tTable (table_val cnt cap e) p * table_heap cap es e.

(* ---------- Objects ---------- *)

Definition obj_type (k : Z) : type :=
  match k with
  | 0 => tBound | 1 => tClass | 2 => tClosure | 3 => tFunction
  | 4 => tInstance | 5 => tNative | 6 => tString | _ => tUpvalue
  end.

(* The fields of an object other than its header, and what it owns. *)
Definition obj_body (k : Z) (p : val) : mpred :=
  match k with
  | 0 => EX r : reptype tValue, EX m : val,
           field_at Ews tBound (DOT _receiver) r p * field_at Ews tBound (DOT _method) m p
  | 1 => EX n : val, EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
           field_at Ews tClass (DOT _name) n p *
           field_at Ews tClass (DOT _methods) (table_val cnt cap e) p * table_heap cap es e
  | 2 => EX f : val, EX n : Z, EX ups : val, EX us : list val,
           field_at Ews tClosure (DOT _function) f p *
           field_at Ews tClosure (DOT _upvalueCount) (vint n) p *
           field_at Ews tClosure (DOT _upvalues) ups p *
           (if zeq n 0 then !! (ups = nullval) && emp
            else (malloc_token Ews (tarray (tptr tUpvalue) n) ups *
                 data_at Ews (tarray (tptr tUpvalue) n) us ups)%logic)
  | 3 => EX ar : Z, EX uc : Z, EX nm : val,
         EX bs : list Z, EX ls : list Z, EX cap : Z, EX code : val, EX lines : val,
         EX vals : list (reptype tValue), EX vcap : Z, EX varr : val,
           field_at Ews tFunction (DOT _arity) (vint ar) p *
           field_at Ews tFunction (DOT _upvalueCount) (vint uc) p *
           field_at Ews tFunction (DOT _name) nm p *
           field_at Ews tFunction (DOT _chunk) (chunk_val bs ls cap code lines vals vcap varr) p *
           chunk_heap bs ls cap code lines vals vcap varr
  | 4 => EX kl : val, EX cnt : Z, EX cap : Z, EX es : list (reptype tEntry), EX e : val,
           field_at Ews tInstance (DOT _klass) kl p *
           field_at Ews tInstance (DOT _fields) (table_val cnt cap e) p * table_heap cap es e
  | 5 => EX f : val, field_at Ews tNative (DOT _function) f p
  | 6 => EX s : list byte, EX cp : val, EX h : int,
           !! (~ In Byte.zero s /\ Zlength s < Int.max_signed) &&
           field_at Ews tString (DOT _length) (vint (Zlength s)) p *
           field_at Ews tString (DOT _chars) cp p *
           field_at Ews tString (DOT _hash) (Vint h) p *
           malloc_token Ews (tarray tschar (Zlength s + 1)) cp *
           data_at Ews (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) cp
  | _ => EX loc : val, EX c : reptype tValue, EX nx : val,
           field_at Ews tUpvalue (DOT _location) loc p *
           field_at Ews tUpvalue (DOT _closed) c p *
           field_at Ews tUpvalue (DOT _next) nx p
  end.

(* The list vm.objects: each node a header (type, next), its body, and the
   allocation it came from. *)
Fixpoint objlist (l : list (val * Z)) (p : val) : mpred :=
  match l with
  | nil => !! (p = nullval) && emp
  | (q, k) :: l' => EX nxt : val,
      !! (p = q /\ 0 <= k <= 7) &&
      malloc_token Ews (tarray (obj_type k) 1) q *
      data_at Ews tObj (vint k, nxt) q * obj_body k q * objlist l' nxt
  end.

(* ---------- The VM ---------- *)

Definition vm_globals (v : reptype tVM) : reptype tTable :=
  fst (snd (snd (snd (snd v)))).
Definition vm_strings (v : reptype tVM) : reptype tTable :=
  fst (snd (snd (snd (snd (snd v))))).
Definition vm_objects (v : reptype tVM) : val :=
  snd (snd (snd (snd (snd (snd (snd (snd v))))))).

Definition table_heap_of (t : reptype tTable) : mpred :=
  match t with
  | (Vint cnt, (Vint cap, e)) => EX es : list (reptype tEntry), table_heap (Int.signed cap) es e
  | _ => FF
  end.

Definition vm_rep (gv : globals) : mpred :=
  EX v : reptype tVM, EX objs : list (val * Z),
    data_at Ews tVM v (gv _vm) *
    table_heap_of (vm_globals v) * table_heap_of (vm_strings v) *
    objlist objs (vm_objects v).

(* ---------- The whole mutable state (vm, compiler, scanner) ---------- *)

Definition world (gv : globals) : mpred :=
  vm_rep gv *
  (EX ps : reptype tParser, data_at Ews tParser ps (gv _parser)) *
  (EX sc : reptype tScanner, data_at Ews tScanner sc (gv _scanner)) *
  (EX c : val, data_at Ews (tptr tCompiler) c (gv _current)) *
  (EX c : val, data_at Ews (tptr tClassCompiler) c (gv _currentClass)).

(* ---------- The scanner ---------- *)

Definition scanner_ok (s : list byte) (i j line : Z) : Prop :=
  0 <= i <= j /\ j <= Zlength s /\ 1 <= line <= j + 1 /\ Zlength s < Int.max_signed.

Definition scanner_at (gv : globals) (base : val) (i j line : Z) : mpred :=
  data_at Ews tScanner (offset_val i base, (offset_val j base, vint line)) (gv _scanner).

(* the character at the scanner's position (the terminator at the end) *)
Definition char_at (s : list byte) (j : Z) : byte := Znth j (s ++ [Byte.zero]).
