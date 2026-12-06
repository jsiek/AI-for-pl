# clox

The bytecode interpreter of *Crafting Interpreters* (plan §13, step 2,
milestone M9).  `upstream/` = `c/` and `test/` of
github.com/munificent/craftinginterpreters at commit `4a840f70`
(2024-08-01), MIT (`upstream/PIN.md`).  2,609 code lines in 10 `.c`
files (with headers).

The goal is the same as for picol and huffman: `semax_prog` for the
whole program, memory safety and leak freedom at `main`'s return, every
internal funspec the agent's.  **The garbage collector is off for the
first proof** (owner, 2026-12-06): objects live until `freeVM`.  The
collector is 133 lines in 11 functions (`memory.c`, `table.c`'s
`markTable` and `tableRemoveWhite`, `compiler.c`'s
`markCompilerRoots`).

## The tests (`run_tests.py`, `run_asan.py`)

`run_tests.py CLOX` is a port of upstream's Dart runner
(`upstream/test.dart`) for its "clox" suite: the 246 programs under
`upstream/test` outside `scanning/` and `expressions/` (those are for
the book's earlier chapters), each checked for its expected standard
output, compile errors (status 65) or runtime error and line (status
70), exactly as `test.dart` checks them.  `--benchmarks` also runs the
11 benchmarks, which print timings, so they pass if they end without a
crash or sanitizer report.

`run_asan.py [SRC]` builds clox three ways and runs the suite on each:
plain `gcc -O2`; ASan + UBSan + LSan; and the same with
`DEBUG_STRESS_GC` (a collection at every allocation).

Result on upstream (2026-12-06): 246/246 in each of the three builds,
no sanitizer or leak report.  The suite has no test of the two bugs
below; `repro/c1_stack_overflow.lox` is C1's.

## Bugs

- **C1. The value stack overflows.**  `push` (`vm.c:150`) stores at
  `vm.stackTop` with no bound; `STACK_MAX` is 64 × 256 = 16,384
  values, and only the number of call frames is checked
  (`vm.c:189`).  A recursive function with 250 locals, 62 calls deep:

  ```lox
  fun f(n) { var a0 = nil; ... var a249 = nil;
             if (n > 0) print true == (true == ( ... f(n - 1) ...)); }
  f(62);
  ```

  (20 nested `true == (`) needs 63 × 272 > 16,384 slots.  Plain build:
  SIGSEGV (status 139); ASan/UBSan build: `vm.c:151:16: runtime error:
  store to misaligned address 0x7ffc00000000000b` (the overflow has
  overwritten `vm.stackTop`, which follows `vm.stack`).  A single
  expression nested 20,000 deep (`print true == (true == (...));`)
  does the same.
- **C2. A file whose size `ftell` cannot tell overflows the source
  buffer.**  `readFile` (`main.c:34`): if `ftell` fails it returns -1,
  so `fileSize` is `SIZE_MAX`, `malloc(fileSize + 1)` is `malloc(0)`,
  and `fread` writes the whole input into it.
  `echo 'print 1;' | clox /dev/stdin`: plain build aborts (status 134,
  heap corruption).

## What VST cannot verify as it stands (`../../ariadne/vst_ready.py`)

Each file preprocessed against musl's headers, then `vst_ready`:

| What | Where | Why it blocks VST |
|---|---|---|
| `Token` returned or passed by value | `scanner.c` (rejected by clightgen), `compiler.c` (rejected) | clightgen without `-fstruct-passing`; VST has no struct arguments |
| NaN boxing (`NAN_BOXING`, on upstream) | `value.h`: `OBJ_VAL(obj)` is `SIGN_BIT \| QNAN \| (uint64_t)(uintptr_t)obj`, `AS_OBJ` masks it back | a pointer cast to an integer has no integer value in CompCert's memory model, so the `\|` is undefined |
| `Value` by value (if NaN boxing is off) | `push(Value)`, `valuesEqual(Value, Value)`, `printValue(Value)`, ... | as `Token` |
| variadic `runtimeError` and `printf`/`fprintf`/`vfprintf` | `vm.c`, `value.c`, `object.c`, `compiler.c`, `main.c` | no VST rule for variadic calls |
| `switch` without `default` | `run`, `printObject`, `freeObject`, `blackenObject` | an unmatched case is `FF` in VST: `run` would need every byte it reads as an opcode to be one |
| `stdin`, `stderr` used, not defined | `main.c`, `vm.c` | no permission on an undefined global (picol and huffman define them in `*_vst.c`) |
| `clockNative`'s address taken | `initVM` | a callback: needs `func_ptr'` (as huffman's `SFComp`) |

`debug.c` (the disassembler) and the `DEBUG_*` code are compiled out
upstream (`common.h` `#undef`s them) and are not part of the verified
program.

External functions: `clock`, `exit`, `fclose`, `fgets`, `fopen`,
`fprintf`, `fputs`, `fread`, `free`, `fseek`, `ftell`, `memcmp`,
`memcpy`, `printf`, `realloc`, `rewind`, `strlen`, `strtod`,
`vfprintf`.  Already with specs: `realloc`, `fopen`, `fclose`,
`fputs`, `fread`, `fgets`, `fseek`, `exit`, `strtod` (trusted);
`memcpy`, `strlen` (verified, `../../libc/`).
