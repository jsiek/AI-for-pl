# Task: VST proof of memory safety and leak freedom for huffman

You are verifying a complete C program with VST (Verifiable C 2.17,
CompCert 3.17 clightgen, Rocq 9.0.1): huffcode, a Huffman-coding
compressor (`huffcode [-i<in>] [-o<out>] [-d|-c] [-m]`).
Files in this directory:

* `huffman_full.c`: the program to verify, one self-contained file:
  `huffman.c` and `huffcode.c` (with `main` renamed `huffcode_main`),
  musl libc's definitions of `stdin`/`stdout`/`stderr`, musl's
  `memcpy`, Ariadne's own `memset` and `qsort` (with its helpers
  `qsort_insertion`, `qsort_merge`, `qsort_merge_sort`, `qsort_bytes`),
  and a `main(void)` that calls `huffcode_main` with no options.
  `huffman.c`, `huffcode.c`, `huffman.h` and `huffman_vst.c` are the
  readable sources (with comments); `huffman_full.c` is what is
  verified.
* `spec_huffman.v`: `CompSpecs`, `Vprog`, and frozen funspecs: the
  external functions (`realloc`, `fopen`, `fclose`, `fputs`, `fread`,
  `fwrite`, `fgetc`, `fputc`, `fseek`, `errno_value`,
  `fputs_strerror`, `__assert_fail`, each with an axiom `body_X`;
  `exit` is VST's library spec, `body_exit`), the verified libc
  functions (`memcpy`, `memset`, `qsort`), `huffcode_main_spec` and
  `main_spec`.
* `libc_proofs/`: VST proofs of the libc functions against these specs
  for a program containing only them; they replay unchanged against
  `huffman_full.c` (drop their `Require Import Libc...` line).  The
  other files there are for other programs.

## What to produce

`verif_huffman.v` (you may split the work over more files; then list
all your .v files, in compilation order, one per line, in
`proof_files.txt`, ending with `verif_huffman.v`) that

1. starts with `Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Huffman.huffman_full
   Huffman.spec_huffman. #[export] Existing Instance
   NullExtension.Espec.` and uses `CompSpecs`, `Vprog` and the
   funspecs of `spec_huffman.v` (do not redefine them);
2. defines a funspec for every other function of `huffman_full.c`:
   your choice, whatever the proofs need;
3. defines `Gprog : funspecs` (e.g. `ltac:(with_library prog [...])`),
   once, in any of your files, containing every frozen funspec of
   `spec_huffman.v` and yours;
4. proves `semax_body Vprog Gprog f_X X_spec` for every function, and
5. proves `Lemma prog_correct : semax_prog prog tt Vprog Gprog.`
   (`prove_semax_prog`, then `semax_func_cons body_X` for each function
   in the order of `prog`'s definitions, the external ones with the
   `body_X` axioms of `spec_huffman.v` and VST's `body_exit`).

**Leak freedom.**  No postcondition of yours may contain `TT`, an
existential over `mpred`, or `!! P` outside a conjunction: a function
must give back exactly the memory it owns.  (The check lints every
funspec.)

## Notes

* huffman sorts arrays of `huffman_node *` with `qsort` and the
  comparator `SFComp`.  `qsort_spec` gives the comparator the spec
  `qsort_cmp_spec she E ok`: `E x` is the list of cells the comparator
  may read for element `x` (for huffman: `[]` for NULL, the node's cell
  for a node), `ok` what it may assume of an element.  The call needs
  `func_ptr' (qsort_cmp_spec she E ok) (gv _SFComp)`; VST's
  `progs64/verif_funcptr.v` (in the image) shows how.
* The frozen `fread` and `memcpy` specs describe `char` cells
  (`tschar`, `Vbyte`); huffman's buffers are `unsigned char`.  Convert
  with VST's `data_at_tarray_tschar_tuchar` (`map Vbyte bytes` as
  `char` cells equals `map Vubyte bytes` as `unsigned char` cells) and
  `memory_block_data_at__tarray_tschar_eq` /
  `memory_block_data_at__tarray_tuchar_eq` (unset cells); after
  `fread`, split the array between the known and the unset cells.
  `libc_proofs/verif_memcpy.v` uses both.
* `exit` and `__assert_fail` never return (postcondition `FF`).
* String literals are global variables; `main_pre` (and
  `globvars2pred gv (prog_vars prog)` in `huffcode_main_spec`) holds
  them (see `expand_main_pre` in VST).
* For an external function, `semax_func_cons body_X` may leave a goal
  that the return value is well typed; it follows from the frozen
  postcondition.  `eapply semax_func_cons_ext` shows the goals.
* Compiling a large proof file takes a while: split into several files
  if that helps you iterate, and run one large build at a time.
