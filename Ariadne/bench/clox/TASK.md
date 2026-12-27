# Task: VST proof of memory safety and leak freedom for clox

You are verifying a complete C program with VST (Verifiable C 2.17,
CompCert 3.17 clightgen, Rocq 9.0.1): clox, the bytecode interpreter
of *Crafting Interpreters* (`clox [path]`: run a Lox file, or a REPL
on standard input), prepared for VST (`README.md` of the bench, here
summarised).  Files in this directory:

* `clox_full.c`: the program to verify, one self-contained file:
  clox's sources (`chunk.c`, `compiler.c`, `memory.c`, `object.c`,
  `scanner.c`, `table.c`, `value.c`, `vm.c`, `main.c` with `main`
  renamed `clox_main`), musl's definitions of `stdin`/`stdout`/
  `stderr`, musl's `memcpy`, `memcmp`, `strlen`, and a `main(void)`
  that calls `clox_main` with no path (the REPL).  The `.c`/`.h`
  files and `clox_vst.c` are the readable sources (with comments);
  `clox_full.c` is what is verified.
* `spec_clox.v`: `CompSpecs`, `Vprog`, and frozen funspecs: the
  external functions (`realloc`, `fopen`, `fclose`, `fputs`, `fread`,
  `fwrite`, `fgets`, `strtod`, `fmt_number`, `clock_seconds`, each with an
  axiom `body_X`; `exit` and `free` are VST's library specs,
  `body_exit`, `body_free`), the verified libc functions (`memcpy`,
  `memcmp`, `strlen`), `clox_main_spec` and `main_spec`.
* `libc_proofs/`: VST proofs of the libc functions against these specs
  for a program containing only them; they replay unchanged against
  `clox_full.c` (drop their `Require Import Libc...` line).  The other
  files there are for other programs.

## What to produce

`verif_clox.v` (you may split the work over more files; then list
all your .v files, in compilation order, one per line, in
`proof_files.txt`, ending with `verif_clox.v`) that

1. starts with `Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Clox.clox_full Clox.spec_clox.
   #[export] Existing Instance NullExtension.Espec.` and uses
   `CompSpecs`, `Vprog` and the funspecs of `spec_clox.v` (do not
   redefine them);
2. defines a funspec for every other function of `clox_full.c`: your
   choice, whatever the proofs need;
3. defines `Gprog : funspecs` (e.g. `ltac:(with_library prog [...])`),
   once, in any of your files, containing every frozen funspec of
   `spec_clox.v` and yours;
4. proves `semax_body Vprog Gprog f_X X_spec` for every function, and
5. proves `Lemma prog_correct : semax_prog prog tt Vprog Gprog.`
   (`prove_semax_prog`, then `semax_func_cons body_X` for each function
   in the order of `prog`'s definitions, the external ones with the
   `body_X` axioms of `spec_clox.v` and VST's `body_exit`,
   `body_free`).

**Leak freedom.**  No postcondition of yours may contain `TT`, an
existential over `mpred`, or `!! P` outside a conjunction: a function
must give back exactly the memory it owns.  (The check lints every
funspec.)

## Notes

* **No garbage collector.**  Every object is allocated by
  `allocateObject` and pushed on the list `vm.objects`; nothing is
  freed before `freeVM` walks the list (`freeObjects`).  So an
  invariant over the object list (each node an object of its
  `type`, owning its own arrays: a string's `chars`, a function's
  chunk, a closure's upvalue array, a class's or instance's table)
  is the heart of the proof; pointers between objects (a closure's
  function, an upvalue's location, a table entry's key) are pointers
  into that list, not ownership.
* `Obj` is the first field of every object struct (`ObjString`,
  `ObjFunction`, ...), and the code casts between `Obj*` and the
  object's own type after checking `obj->type`.
* `Value` is a struct `{type, boolean, number, obj}` without a union
  (fix 4), always passed by pointer; it is copied field by field
  (`copyValue`).  `Token` likewise (`copyToken`).
* The VM checks every operand it reads (fix 3): a byte read stays in
  the chunk's code, a constant index in the constant array, a local
  slot below the stack top, a jump target in the code, an upvalue
  index below the closure's count, and tags before casts.  A failed
  check reports "Invalid bytecode." and returns
  `INTERPRET_RUNTIME_ERROR`, so `run` needs no invariant about the
  compiler's output beyond the shapes of the objects.  `push` checks
  the stack bound (fix 1).
* Function pointers: the parse table `rules[]` in `compiler.c` holds
  the parse functions (type `ParseFn`) and `defineNative` stores
  `clockNative` (type `NativeFn`) in an `ObjNative`.  A call through
  a pointer needs `func_ptr' spec p`; VST's `progs64/verif_funcptr.v`
  (in the image) shows how.  `rules` is a global initialised with
  the functions' addresses.
* The frozen `fwrite` spec describes `unsigned char` cells, `memcpy`,
  `memcmp` and `fmt_number` `char` cells; clox's strings are `char`.
  Convert with VST's `data_at_tarray_tschar_tuchar` and
  `memory_block_data_at__tarray_tschar_eq` /
  `memory_block_data_at__tarray_tuchar_eq`; `libc_proofs/verif_memcpy.v`
  uses both.
* `exit` never returns (postcondition `FF`).  `push` and `readFile`
  exit on errors; leak freedom is required only at `main`'s return.
* String literals are global variables; `main_pre` (and
  `globvars2pred gv (prog_vars prog)` in `clox_main_spec`) holds them
  (see `expand_main_pre` in VST).
* For an external function, `semax_func_cons body_X` may leave a goal
  that the return value is well typed; it follows from the frozen
  postcondition.  `eapply semax_func_cons_ext` shows the goals.
* Compiling a large proof file takes a while: split into several files
  if that helps you iterate, and run one large build at a time.  Work
  bottom-up over the call graph (`memory.c`, `value.c`, `table.c`,
  `object.c`, `chunk.c`, then `scanner.c`, `compiler.c`, `vm.c`,
  `main.c`).
