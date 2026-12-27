(* Frozen specs for clox (clox_vst.c).  Do not edit in a run.

   1. The trusted specs approved by the owner (../../libc/TRUSTED_SPECS.md),
      with one body axiom each (as VST's own body_malloc): the trust base.
   2. The specs of the libc functions verified from source
      (../../libc/proofs/): not trusted, proved again inside clox's
      semax_prog.
   3. clox_main's spec (every argv, C11 5.1.2.2.1, as huffcode_main's)
      and main's (VST's main_pre; leak-free: main ends with mem_mgr and
      the globals only).  The writable globals come back with any
      contents (globvars_any): clox leaves vm, parser and scanner
      non-zero at exit (owner-approved, 2026-12-10).  A global with no
      initializer (the externs __stdin_FILE, __stdout_FILE and
      __stderr_FILE) comes back as nothing (emp), as the precondition's
      globvars2pred gives it (owner-approved, 2026-12-11).
   Each `(* @libc f ... *)` line stands for ../../libc/specs/f.v ...
   (ariadne/targets.py expands it). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* ---- 1. Trusted (../../libc/TRUSTED_SPECS.md) -------------------- *)

(* @libc FILE_handle realloc fopen fclose fputs fread fwrite fgets strtod fmt_number clock_seconds *)

(* exit and free: VST's own exit_spec and free_spec (floyd/library.v,
   axioms body_exit, body_free), which with_library adds. *)

(* ---- 2. Verified from source ----------------------------------------- *)

(* @libc memcpy memcmp strlen *)

(* ---- 3. clox_main and main ------------------------------------------- *)

(* argv's strings: ptrs[k] is a writable cstring args[k]. *)
Fixpoint args_pred (args : list (list byte)) (ptrs : list val) : mpred :=
  match args, ptrs with
  | a :: args', p :: ptrs' => sepcon (cstring Ews a p) (args_pred args' ptrs')
  | _, _ => emp
  end.

(* Each global's storage: one with no initializer (an extern) nothing, as
   globvar2pred gives it; a read-only one as initialised; a writable one
   with any contents. *)
Definition globvar_any (gv : globals) (idv : ident * globvar type) : mpred :=
  match gvar_init (snd idv) with
  | nil => emp
  | _ => if gvar_readonly (snd idv) then globvar2pred gv idv
         else data_at_ Ews (gvar_info (snd idv)) (gv (fst idv))
  end.

Definition globvars_any (gv : globals) (vl : list (ident * globvar type)) : mpred :=
  fold_right sepcon emp (map (globvar_any gv) vl).

Definition clox_main_spec :=
 DECLARE _clox_main
 WITH gv : globals, argc : Z, argv : val, args : list (list byte), ptrs : list val
 PRE [ tint, tptr (tptr tschar) ]
   PROP (argc = Zlength args; Zlength ptrs = argc; 0 <= argc <= Int.max_signed)
   PARAMS (Vint (Int.repr argc); argv) GLOBALS (gv)
   SEP (mem_mgr gv; globvars2pred gv (prog_vars prog);
        data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
        args_pred args ptrs)
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; globvars_any gv (prog_vars prog);
        data_at Ews (tarray (tptr tschar) (argc + 1)) (ptrs ++ [nullval]) argv;
        args_pred args ptrs).

Definition main_spec :=
 DECLARE _main
 WITH gv : globals
 PRE [ ] main_pre prog tt gv
 POST [ tint ] EX r : int,
   PROP () RETURN (Vint r)
   SEP (mem_mgr gv; globvars_any gv (prog_vars prog); has_ext tt).

(* The frozen entries a run's Gprog must contain (checked by find_id). *)
Definition frozen_specs : funspecs :=
  [realloc_spec; fopen_spec; fclose_spec; fputs_spec; fread_spec;
   fwrite_spec; fgets_spec; strtod_spec; fmt_number_spec; clock_seconds_spec;
   memcpy_spec; memcmp_spec; strlen_spec; clox_main_spec; main_spec].
