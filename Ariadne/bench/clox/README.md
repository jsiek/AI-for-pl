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
collector was 133 lines in 11 functions (`memory.c`, `table.c`'s
`markTable` and `tableRemoveWhite`, `compiler.c`'s
`markCompilerRoots`); fix 7 removes it.

The program verified is `c/` (upstream's sources with fixes 1-10
below, each change commented `// Ariadne fix N`), `trusted.c` (the one
trusted function) and `clox_vst.c` (the single translation unit given
to clightgen), as `../huffman/`.  `upstream/` is never edited.

## The tests (`run_tests.py`, `run_asan.py`, `diff_upstream.py`)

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
`DEBUG_STRESS_GC` (a collection at every allocation).  If `SRC` has no
collector (no `#undef DEBUG_STRESS_GC` in `common.h`, as `c/`) the
stress build is skipped with a note; `SRC/../trusted.c` is linked in
if it exists.

`diff_upstream.py` builds `upstream/c` plain and `c/` + `trusted.c`
with ASan + UBSan + LSan, runs all 265 programs under `upstream/test`
(`scanning/`, `expressions/` and the 11 benchmarks included) on both,
and requires the same standard output, standard error and exit status
(for the benchmarks only standard error and status: they print
timings) and no sanitizer report; the same for three command lines
(the REPL on standard input, a usage error, a missing file).  Then it
runs the three bug reproducers on `c/`, expecting the fixed behavior.

Results (2026-12-06):

- upstream, `run_asan.py`: 246/246 in each of the three builds, no
  sanitizer or leak report.
- `c/`, `run_asan.py c`: 246/246 plain, 246/246 ASan; stress skipped
  (no collector).
- `diff_upstream.py` (2026-12-09, fixes 1-15): 271 passed, 0 failed
  (265 programs, 3 command lines, 3 reproducers).  So the fixes change
  no output byte on the suite, and fix 3's checks never fire on it.
- `gcc -std=c99 -Wall -Wextra -pedantic` on `c/*.c trusted.c`: the 13
  warnings upstream has (unused `canAssign` in 11 parse functions,
  unused `argCount` and `args` in `clockNative`), no new one.

## Bugs (fixed in `c/`)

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
  does the same.  `repro/c1_stack_overflow.lox` is this program.
  Fixed (fix 1): `Stack overflow.`, a stack trace of 62 `[line 1] in
  f()` and `[line 2] in script`, status 70.
- **C2. A file whose size `ftell` cannot tell overflows the source
  buffer.**  `readFile` (`main.c:34`): if `ftell` fails it returns -1,
  so `fileSize` is `SIZE_MAX`, `malloc(fileSize + 1)` is `malloc(0)`,
  and `fread` writes the whole input into it.
  `echo 'print 1;' | clox /dev/stdin`: plain build aborts (status 134,
  heap corruption).  Fixed (fix 2): prints `1`, status 0.
- **C3. String concatenation overflows `int`.**  `concatenate`
  (`vm.c:380`): `int length = a->length + b->length;`.  Doubling a
  one-character string 31 times (`repro/c3_concat_overflow.lox`):

  ```lox
  var s = "a";
  for (var i = 0; i < 31; i = i + 1) { s = s + s; }
  ```

  UBSan build: `vm.c:380:7: runtime error: signed integer overflow:
  1073741824 + 1073741824 cannot be represented in type 'int'`, status
  1; it needs about 3 GB.  Found while writing the redesigned
  invariant: the trusted `realloc` spec lets every allocation succeed,
  so a proof cannot rely on memory running out first.  Fixed (fix 15):
  `String too long.`, a stack trace, status 70.

## Fixes

`c/` is a copy of `upstream/c/*.c,*.h` without `debug.c`/`debug.h`
(the disassembler, compiled out upstream: `common.h` `#undef`s every
`DEBUG_*` switch); its `#include "debug.h"` lines and `#ifdef DEBUG_*`
blocks are deleted.  Diff against `upstream/c` (`git diff --no-index
--numstat`, `debug.*` excluded): +677 −1,016 lines, in every file:
`vm.c` +326 −336, `scanner.c` +90 −63, `compiler.c` +63 −65,
`value.c` +56 −43, `main.c` +38 −24, `value.h` +28 −99, `object.c` +26
−29, `object.h` +16 −16, `table.c` +9 −26, `memory.c` +6 −255, and
2-28 lines in each of the other eight files.  Non-blank, non-comment
lines: 2,454 upstream (without `debug.*`), 2,430 in `c/`.

**Fix 1 (C1): `push` checks the bound** (`vm.c`).  If `vm.stackTop ==
vm.stack + STACK_MAX`, `push` reports the runtime error "Stack
overflow." (the message, then the stack trace, as every runtime error)
and calls `exit(70)`.  Leak freedom is required only at `main`'s
return, so the exit needs no cleanup.  No program that ran before
behaves differently.

**Fix 2 (C2): `readFile` reads until end of file** (`main.c`).  No
`fseek`/`ftell`/`rewind`: a 1,024-byte buffer from `realloc(NULL,
...)`, filled with `fread` and doubled with `realloc` while `fread`
returns all it was asked for; a short count ends the loop.  Doubling is
refused (and reported as out of memory) past `SIZE_MAX / 2`.  Pipes and
`/dev/stdin` work.  Upstream's messages and status 74 stay for a file
that cannot be opened and for out of memory (one helper, `fileError`,
writes them).  Behavior change: a read error now ends the input like
end of file, so "Could not read file" is gone; telling the two apart
needs `ferror`, a libc function with no spec yet (the owner preferred
no new libc function).

**Fix 3: the VM checks the bytecode** (`vm.c`).  The VM no longer
trusts its compiler where memory safety depends on it.  One checked
reader per kind of operand, before `run`: `readByte` (`ip` is within
the chunk's code), `readShort`, `readConstant` (index below the
constants' count), `readString` (that constant is a string: every name
operand), `readUpvalue` (index below the closure's `upvalueCount`, and
the upvalue set), and `jump` (the target stays within the code; jumps
and loops).  In `run`, `CHECK(ok)` reports the runtime error "Invalid
bytecode." and returns `INTERPRET_RUNTIME_ERROR` if `ok` is false;
`NEED(n)` checks that the frame has `n` values on the stack (from its
slot 0) before every pop and peek, local slot (`slot < vm.stackTop -
frame->slots`) and captured local; tag checks precede the casts the
compiler guarantees: `OP_GET_SUPER`'s and `OP_SUPER_INVOKE`'s
superclass, `OP_INHERIT`'s subclass, `OP_CLOSURE`'s function constant,
and `OP_METHOD`'s class and method (a closure: so every value in a
class's `methods` table is a closure, as `call(AS_CLOSURE(...))`
assumes).  `run`'s `switch` has a `default:` (not an opcode).  Also:
the stack trace prints a line only for an instruction inside the chunk
(`[line 0]` otherwise, which no frame reaches); `interpret` returns a
runtime error if `call` cannot push the script's frame; and `hack()`
(it called `run()` with no frame, to silence an unused-function
warning in the book's scanning chapter) is deleted.  The other
`switch`es without `default` get `default: break;`: `printObject`,
`freeObject`, `printValue`, and in `scanner.c` `identifierType`'s
three and `scanToken`'s.  The differential test shows no check fires
on the suite.

```c
/* upstream */                       /* c/ */
case OP_GET_LOCAL: {                 case OP_GET_LOCAL: {
  uint8_t slot = READ_BYTE();          uint8_t slot;
  push(frame->slots[slot]);            READ_BYTE(slot);  /* readByte */
  break;                               NEED(slot + 1);
}                                      push(&frame->slots[slot]);
                                       break;
                                     }
```

**Fix 4: no NaN boxing** (`common.h`, `value.h`, `value.c`).
`NAN_BOXING` is not defined and its code is deleted: a pointer cast to
an integer has no integer value in CompCert's memory model.  `Value`
is a struct with no union (VST's support for unions is weak): fields
`type`, `boolean`, `number`, `obj`, always all four set (`setValue`).
The `IS_`/`AS_` macros keep their names (`AS_NUMBER(v)` is
`(v).number`).  Output unchanged (`%g` of the same doubles; equality as
before: numbers by `==`, objects by identity).

**Fix 5: no struct by value, no struct assignment** (`value.[ch]`,
`chunk.[ch]`, `object.[ch]`, `table.[ch]`, `scanner.[ch]`, `compiler.c`,
`vm.[ch]`).  `Value` and `Token` are passed as pointers and
returned through out-parameters: `push(const Value*)`, `Value* pop()`
(the popped slot, read before the next push), `peek` returns `Value*`,
`valuesEqual`, `printValue`, `printObject`, `writeValueArray`,
`addConstant`, `tableSet`, `newBoundMethod`, `isFalsey`, `callValue`
take pointers, `NativeFn` stores its result through a third parameter,
`scanToken(Token*)` and the scanner's token builders store into
`*token`, `addLocal`/`namedVariable` take `Token*`.  A struct
assignment or compound literal would become `__builtin_memcpy_aligned`
in clightgen's output, which VST does not handle, so values and tokens
are copied field by field (`copyValue`, `copyToken`) and built by
`setValue` through the macros `BOOL_VAL(dst, b)`, `NIL_VAL(dst)`,
`NUMBER_VAL(dst, n)`, `OBJ_VAL(dst, o)`.  `syntheticToken` now sets
every field (it left `type` and `line` uninitialized, and `copyToken`
reads them).  The comment is once per function or hunk.

```c
/* upstream */                       /* c/ */
case OP_EQUAL: {                     case OP_EQUAL: {
  Value b = pop();                     NEED(2);
  Value a = pop();                     Value* b = pop();
  push(BOOL_VAL(valuesEqual(a, b)));   Value* a = pop();
  break;                               BOOL_VAL(&value, valuesEqual(a, b));
}                                      push(&value);
                                       break;
                                     }
```

**Fix 6: no variadic function or call** (`vm.c`, `compiler.c`,
`value.c`, `object.c`, `main.c`).  `runtimeError(message)` takes one
string; `nameError(message, name)` writes "Undefined variable
'NAME'." and "Undefined property 'NAME'."; `arityError(arity,
argCount)` writes "Expected A arguments but got N." (also the
"Expected 0 arguments" case); all three end with `errorTrace`, the
stack trace.  `printf`/`fprintf`/`vfprintf` are replaced by `fputs`,
`fwrite` (for `%.*s` in `errorAt`), `printInt` (`value.c`: an `int` in
decimal, verified, not trusted) and the trusted `fmt_number`
(`trusted.c`, `snprintf(buf, n, "%g", v)`, `fmt_double`'s spec with
"%g"; a 32-byte buffer).  Output bytes unchanged.

```c
/* upstream */
runtimeError("Undefined variable '%s'.", name->chars);
fprintf(stderr, "[line %d] in ", function->chunk.lines[instruction]);
/* c/ */
nameError("Undefined variable '", name);
fputs("[line ", stderr);
printInt(stderr, ... function->chunk.lines[instruction] ...);
fputs("] in ", stderr);
```

**Fix 7: no garbage collector** (`memory.c`, `memory.h`, `table.c`,
`table.h`, `compiler.c`, `compiler.h`, `object.h`, `object.c`, `vm.h`,
`vm.c`).  `reallocate` no longer collects; `markObject`, `markValue`,
`markArray`, `blackenObject`, `markRoots`, `traceReferences`, `sweep`,
`collectGarbage`, `tableRemoveWhite`, `markTable`,
`markCompilerRoots`, the gray stack, `bytesAllocated`, `nextGC` and
`Obj`'s `isMarked` are deleted, with `DEBUG_STRESS_GC` and
`DEBUG_LOG_GC`.  Objects live until `freeVM` frees the object list
(interned strings stay in `vm.strings` until then too).  The
`push`/`pop` pairs that only protected objects from the collector
stay.

**Fix 8: the standard streams defined** (`clox_vst.c`): `stdin`,
`stdout`, `stderr` as musl's `&__stdin_FILE` etc., as
`huffman_vst.c`.

**Fix 9: `int main(void)`** (`clox_vst.c`): clox's `main(argc, argv)`
is renamed `clox_main` (proved for every `argv`); `main` calls
`clox_main(1, {"clox", NULL})`, the REPL on standard input.

**Fix 10: one translation unit** (`scanner.c`, `compiler.c`): the
static functions whose names clash when all files are compiled
together are renamed: `scanner.c`'s `advance`, `peek`, `match`,
`number`, `string` are `scanAdvance`, `scanPeek`, `scanMatch`,
`scanNumber`, `scanString` (comment once, at the top of the file), and
`compiler.c`'s `call` is `call_` (as its `and_`, `or_`, `super_`,
`this_`).

**Fix 11: `(void)` for no parameters** (all of `c/`, 57 declarations
and definitions; found by the first proof run): `void expression();`
declares `expression` without a prototype, so clightgen marks each
call `cc_unproto` while the definition has the default convention, and
no VST funspec fits both.  Now `void expression(void);`.

**Fix 12: `clock_seconds`** (`trusted.c`, `vm.c`): `clockNative`'s
`(double)clock() / CLOCKS_PER_SEC` casts `long` to `double`, which
VST's `isCastResultType` rejects.  The trusted `double
clock_seconds(void)` computes it; `clockNative` calls that.

**Fix 13: `default: break;`** (`compiler.c`, `synchronize`; found by
run 3): `default: ;` falls off the end of the `switch`, and VST's switch
rule gives that path the postcondition `FF` (control may leave a switch
only by `break` or `return`).  The other 14 switches end in `break`,
`return` or `CHECK(false)`.

**Fix 14: `CallFrame.ip` an index** (`vm.h`, `vm.c`; for the redesigned
invariant, `DESIGN_WORLD.md`): `int ip` counts bytes from the chunk's
code.  `readByte` checks `frame->ip >= chunk->count` and reads
`chunk->code[frame->ip]`; `jump`, `call` (`ip = 0`) and `errorTrace`
likewise.  `frame->ip - chunk->code` needed ip and code in one block,
which tied each frame to another object's fields.

**Fix 15 (C3): size limits** (`vm.c`, `memory.c`, `memory.h`,
`main.c`; `value.c`, `chunk.c`, `table.c` call the new function).
Under the trusted `realloc` spec any allocation may succeed, so every
`int` size must be bounded in the code:

- `concatenate` reports the runtime error "String too long." if the
  result would have `INT_MAX` characters or more (bug C3).
- `growCapacity` replaces the `GROW_CAPACITY` macro and exits 1 (as
  `reallocate` does if `realloc` fails) if the new capacity would pass
  2^30: doubling a value array, chunk or table could overflow `int`.
- `readFile` grows its buffer to at most 2^30 bytes, then reports "Not
  enough memory to read": a longer source could overflow the scanner's
  line count and the compiler's `int` offsets.

**Fix 16: `OP_INHERIT` checks its classes differ** (`vm.c`; found by the
redesign): with one class both superclass and subclass, `tableAddAll`
copies a table into itself, and growing it frees the entry array it is
reading.  Only hand-made bytecode does this (the compiler reports "A
class can't inherit from itself."), so it is one more fix 3 check:
`CHECK(AS_CLASS(*superclass) != subclass)`.

## VST readiness (`../../ariadne/vst_ready.py`)

Upstream, each file preprocessed against musl's headers, then
`vst_ready`:

| What | Where | Why it blocks VST | Fix |
|---|---|---|---|
| `Token` returned or passed by value | `scanner.c` (rejected by clightgen), `compiler.c` (rejected) | clightgen without `-fstruct-passing`; VST has no struct arguments | 5 |
| NaN boxing (`NAN_BOXING`, on upstream) | `value.h`: `OBJ_VAL(obj)` is `SIGN_BIT \| QNAN \| (uint64_t)(uintptr_t)obj`, `AS_OBJ` masks it back | a pointer cast to an integer has no integer value in CompCert's memory model, so the `\|` is undefined | 4 |
| `Value` by value (if NaN boxing is off) | `push(Value)`, `valuesEqual(Value, Value)`, `printValue(Value)`, ... | as `Token` | 5 |
| variadic `runtimeError` and `printf`/`fprintf`/`vfprintf` | `vm.c`, `value.c`, `object.c`, `compiler.c`, `main.c` | no VST rule for variadic calls | 6 |
| `switch` without `default` | `run`, `printObject`, `freeObject`, `blackenObject` | an unmatched case is `FF` in VST: `run` would need every byte it reads as an opcode to be one | 3 (7) |
| `stdin`, `stderr` used, not defined | `main.c`, `vm.c` | no permission on an undefined global (picol and huffman define them in `*_vst.c`) | 8 |
| `clockNative`'s address taken | `initVM` | a callback: needs `func_ptr'` (as huffman's `SFComp`) | stays |

`clox_vst.c` (2026-12-06), preprocessed with `gcc -E -P -std=c99
-nostdinc` and `-I` each of `../huffman/targets.toml`'s `includes`
plus `-I c`: clightgen `-normalize` succeeds with no message, and
`vst_ready` finds only

- `address taken`: `clockNative` in `initVM` (the native-function
  callback);
- `extern global`: `__stdin_FILE`, `__stdout_FILE`, `__stderr_FILE`
  (musl's `FILE` objects, which the stream pointers point to; the
  same in `huffman_vst.c`).

No variadic call or definition, no struct parameter or result, no
`switch` without `default`, no `goto`.  The Clight has no call of
`__builtin_memcpy_aligned` (only its standard declaration).  Not
reported by `vst_ready`, which looks only inside function bodies: the
parse table `rules[]` (`compiler.c`) holds the addresses of 13 parse
functions (`grouping`, `call_`, `dot`, `unary`, `binary`, `variable`,
`string`, `number`, `and_`, `literal`, `or_`, `super_`, `this_`),
called through `ParseFn` in `parsePrecedence`; like `clockNative`
they need `func_ptr'` specs.

External functions of the verified program: `exit`,
`fclose`, `fgets`, `fopen`, `fputs`, `fread`, `free`, `fwrite`,
`realloc`, `strtod`, and the trusted `fmt_number` and `clock_seconds`
(`trusted.c`, fix 12); `memcmp`, `memcpy`, `strlen` are musl's,
verified inside the program.  Gone: `fprintf`, `printf`, `vfprintf`,
`fseek`, `ftell`, `rewind`, `malloc`, `clock` (inside `clock_seconds`).
Specs: `../../libc/specs/`; `exit`, `free` are VST's.

## Proof runs

| Run | Cost | Result |
|---|---|---|
| `run-20261206-194100` ($50 cap) | $47.10 | 58 of 162 goals; 104 bodies `Admitted`.  Blocked by the unprototyped calls (fix 11) and `clockNative`'s cast (fix 12). |
| `run-20261207-145343` (continuation, $50 cap, fixes 11-12) | $31.90 | 88 of 162 goals; 74 bodies `Admitted` (`proofs/`).  Stopped at the 10-hour limit.  New: `world gv`, an invariant over the VM (object list, both tables), the parser, scanner and parse-rule globals; `expression`, `statement`, `declaration`, `initVM`, `freeVM`, `pop`, `clockNative` proved. |
| `run-20261208-131020` (run 3, $50 cap, 20 h) | $36.95 | Ended when the prover's login expired; its final check timed out on `verif_value.v` (the machine at load 25 from other jobs). |
| `run-20261209-091105` (run 3 resumed, $13.05) | $11.43 | 108 of 162 goals; 54 bodies `Admitted` (`proofs/`, `proofs/status.out`).  New: object allocation, the tables, `readString`, `readUpvalue`, `call`, `printValue`, much of the compiler.  Blocked: `world` does not own `*current`, the source text, the message literals or a bound on `vm.stackTop`; `synchronize`'s `default: ;` falls off its `switch` (VST: `FF`); `call`'s spec assumes `argCount == arity`. |
| Redesign by Claude (2026-12-10, no paid run) | $0 | The invariant of `DESIGN_WORLD.md` ("As built") and every spec rewritten against it; fixes 14-15 in the Clight; all files compile.  43 of 162 bodies proved (`proofs/status.out`), among them `growCapacity`, and `readByte`, `jump` and `currentChunk` against the new specs; the bodies the new specs invalidate are `Admitted`.  The four split runs: `notes/split4.toml`. |
| Four split runs (`split-20261210-193614` compiler; `split-20261210-205937` objects, vmhelp, run; $50 cap each) | $169.54 | 130 of 164 bodies proved, 34 `Admitted` (`proofs/status.out`): compiler 45/65, objects 21/25, vmhelp 14/22, run 5/7.  Merged by hand, with two repairs where the objects group's constructor specs (lent headers) met the other groups' calls.  Blocked by specs: `clox_main` (`globvars_any` asks for `__stdin_FILE`), `run` (`push` of a value inside an object; `call_post`), and in vmhelp method tables, `readUpvalue`, `invoke`. |
| Spec changes by Claude (2026-12-12, owner-approved, no paid run) | $0 | 134 of 164 bodies proved, 30 `Admitted`.  `globvars_any` gives `emp` for the stdio externs; `push` from inside a lent object; `call_post` ties frames to the result; method tables hold only closures; `readUpvalue` reads the object list; `callValue` takes a copy of the callee.  New: `readUpvalue`, `invokeFromClass`, `bindMethod`, `invoke`.  `callValue` needs `vm.initString` non-null in the invariant. |
| `initString` invariant by Claude (2026-12-12, owner-approved, no paid run) | $0 | 134 of 164 bodies proved, 30 `Admitted` (`errorAt` was still an `Admitted` stub).  `vm.initString` is a string of U in the invariant (NULL only inside `initVM`, so `copyString` takes a flag for that state); `callValue` proved. |
| split5 (compiler, objects) and split6 (VM), merged by Claude (2026-12-12 to 14, owner-approved) | $114.28 | 148 of 164 bodies proved, 16 `Admitted` (14 compiler bodies, `captureUpvalue`, `run`).  Objects 4/4, compiler 6/20, VM 3/5; `errorAt` replaces its stub. |
| Internal specs strengthened by a Claude Code subagent (2026-12-18, owner-approved; outside the ledger's cap, booked afterwards from its transcript) | $110.87 | 162 of 164 bodies proved, 2 `Admitted` (`forStatement`, `run`).  The compiler chain bounds `localCount`, depth and arity; `advance` says it moved past a non-error token; `newFunction` returns the new function's fields; `newUpvalue` keeps the open-upvalue list. |
| `forStatement` run (2026-12-21, owner-approved, capped at $50, `--once`) | $3.27 | 163 of 164 bodies proved; only `run` is `Admitted`.  `grp_for.v`, no spec change. |
| `run` run (2026-12-21/22, owner-approved, capped at $50; stopped at the 10-hour limit) | $23.48 | `body_run` is assembled from one lemma per opcode: 21 of 37 opcodes plus default proved, 16 case lemmas `Admitted` (163 of 164 bodies fully proved).  `OP_CONSTANT` needs an internal `push_spec` change. |
| `run` first attempt (2026-12-22, owner-approved, capped at $50) | $27.69 | Lost: the checkout was re-cloned during its final check. |
| `run` second run (2026-12-23/24, owner-approved, capped at $50) | $47.96 | 15 of the 16 open opcode cases proved; `OP_CLOSURE` (`case_31`) still `Admitted`, partial proof in `notes/run_partial/`.  Internal spec changes: `push_spec`, `newUpvalue_spec`, `captureUpvalue_spec`.  163 of 164 bodies fully proved; `body_run` rests on one case. |
| `OP_CLOSURE` run (2026-12-26, owner-approved, capped at $15) | $2.49 | `case_31` proved from the partial proof; no spec change.  **All 164 bodies and `prog_correct` proved.** |

## Total cost

Started 2026-12-06 (the owner's request to start the proof); finished
2026-12-26 (all 164 bodies and `prog_correct` proved, commit
`85ccf8e6`): 20 days.

Runs: 17 in all, 16 prover runs for clox and one libc run for
`memcmp`.  A capped run can restart its prover session up to 3 times;
each run is counted once, however many sessions it used.

| # | Run | Cost | Outcome |
|---|---|---|---|
| 1 | First run | $47.10 | 58 of 162 goals |
| 2 | Continuation | $31.90 | 88 of 162 goals |
| 3-4 | Run 3 and its resumption (the login expired) | $36.95 + $11.43 | 108 of 162 goals |
| 5-8 | Four split runs: compiler, objects, vmhelp, run | $169.54 | 130 of 164 bodies, after a hand merge |
| 9-11 | split5 (compiler, objects) and split6 (VM) | $114.28 | 148 of 164, after a hand merge |
| 12 | `forStatement` | $3.27 | 163 of 164 |
| 13 | `run` | $23.48 | 21 of 37 opcodes |
| 14 | `run`, first attempt | $27.69 | Lost to a re-clone of the checkout |
| 15 | `run`, second run | $47.96 | 36 of 37 opcodes |
| 16 | `OP_CLOSURE` | $2.49 | All 164 bodies and `prog_correct` |
| 17 | libc `memcmp` | $1.18 | Proved |

Steps between runs that were not prover runs: Claude's redesign of the
world invariant, two spec changes by Claude, and the two hand merges.
The internal-specs subagent (2026-12-18) was not a prover run either,
though its cost ($110.87) is booked in the table above.

API-equivalent prices from `budget.py`; the runs were billed to a
Claude Code plan, not per token.  Claude's own work is counted from the
owner's request to start the proof (2026-12-06); earlier exploration is
not.

| Part | Cost |
|---|---|
| Runs in the table above (with the booked spec subagent and the lost first `run` attempt) | $626.96 |
| `libc-memcmp` run (`memcmp` is verified inside the program) | $1.18 |
| Claude Code subagents not booked in the ledger (merges, the redesign, tool building) | $191.91 |
| The main Claude Code session (designs, fixes, merges, GitHub) | $68.67 |
| **Total** | **$888.72** |

Per line of C (`c/`, the VST-ready sources): $0.36 over 2,442 lines
without blanks and comments ($0.20 over all 4,394 lines); the runs
alone, $0.26.  The proof (`proofs/proof_files.txt`) is 25,809 lines,
about 10.6 per line of C.
