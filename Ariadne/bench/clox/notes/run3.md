## Continuation (run 3)

Your previous files are here: 88 of 162 goals proved, 74 bodies
`Admitted` (`cli.py check` agrees).  The previous session stopped at its
time limit mid-work (it was writing `newClosure` and string allocation),
so it left no summary.  Rebuild the chain in `proof_files.txt` first,
then continue on the open bodies.  Open groups: the compiler functions
that use `current`'s `Compiler` (the invariant holds only the pointer),
object allocation and the tables, and the VM (`run`, calls, upvalues,
`push`, `interpret`, `readFile`, `runFile`, `clox_main`, `main`).
