(* Proofs of one group of a split run (ariadne/split.py).
   The proofs are split over grpA.v, grpB.v and grpC.v (compiling them in
   one file takes about 40 minutes); this file re-exports them. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Clox.clox_full Clox.spec_clox.
Require Export Clox.grpA Clox.grpB Clox.grpC.
#[export] Existing Instance NullExtension.Espec.
