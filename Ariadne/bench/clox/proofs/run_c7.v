(* body_run, the cases of properties and classes *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox Clox.clox_preds Clox.clox_specs Clox.clox_world.
Require Import Clox.objl_lemmas.
Require Import Clox.ariadne_tactics.
Require Import Clox.clox_lemmas Clox.obj_lemmas Clox.grp_vmhelp Clox.grp_run Clox.grp_vmcall Clox.run_frame Clox.run_cdefs.
#[export] Existing Instance NullExtension.Espec.
Local Ltac simplify_remove_localdef_temp ::= try fast_remove_localdef_temp.
Local Open Scope logic.

(* OP_GET_PROPERTY: run_c7p.v *)

(* OP_SET_PROPERTY: run_c7q.v *)

(* OP_GET_SUPER: run_c7s.v *)

(* OP_CLASS and OP_METHOD: run_c7c.v; OP_INHERIT: run_c7i.v *)
