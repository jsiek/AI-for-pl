# clox: the redesigned `world` invariant (proposal, 2026-12-09)

After run 3 (108 of 162 goals), most of the 54 open bodies are blocked
by what `world` (`proofs/clox_preds.v`) does not say.  This note
proposes its replacement; the split runs then prove the open bodies
against it.

## What the current `world` cannot support

`run` executes `OP_GET_LOCAL` like this (fix 3's checks):

```c
case OP_GET_LOCAL: {
  uint8_t slot; READ_BYTE(slot);          // readByte: frame->ip - chunk->code < chunk->count
  CHECK(vm.stackTop - frame->slots > slot);
  push(&frame->slots[slot]);
```

1. `readByte` subtracts `chunk->code` from `frame->ip`.  CompCert
   defines that only if both point into the same block, so the
   invariant must say: frame i's `ip` points into the code array of
   its closure's function.  That function is another object on
   `vm.objects`, and `objlist` hides every object's fields behind
   existentials, so no fact can name its `code`.
2. `push(&frame->slots[slot])` copies a stack `Value`; the copy is later
   cast to an object (`AS_STRING`) after a tag check.  So every `Value`
   the VM can reach (stack slots, constants, table entries, upvalues,
   bound receivers) must, when tagged `VAL_OBJ`, point to an object of
   the list.  `value_ok` only says the fields are well typed.
3. `emitByte` writes `current->function->chunk`; `world` owns the
   pointer `current` but not the `Compiler` it points to, nor the
   function being compiled (which is also on `vm.objects`), nor the
   source text a token points into (`identifiersEqual` reads it).

## Proposal

**Fix 14 (C change, needs approval): `CallFrame.ip` becomes an index.**
`int ip;` counts bytes from `chunk.code`; `readByte` checks
`frame->ip < chunk->count` and reads `chunk->code[frame->ip++]`;
`jump`, `call` and `errorTrace` likewise (8 lines in `vm.c`, 1 in
`vm.h`; same output).  Then a frame needs no fact about another object's
fields: the check itself keeps the read in bounds.  Without fix 14, the
objects need an explicit model (a Coq value per object, with `code`,
`count`, ...), and every spec that mentions `objlist` changes.

**Objects know the list they live in.**  `obj_body gv U k p` adds pure
facts about the pointers in object p, relative to the list U of
(pointer, kind) pairs:

| Object | Facts added |
|---|---|
| closure | its function is a function of U; each upvalue slot is NULL or an upvalue of U; `upvalueCount <= 256` |
| function | its name is NULL or a string of U; its constants satisfy `value_in U` |
| bound method | receiver `value_in U`; method a closure of U |
| class, instance | name a string of U / class a class of U; table keys strings of U, values `value_in U` |
| native | its function is `clockNative` (for `func_ptr'`) |
| upvalue | `location` is a slot of `vm.stack` or its own `closed` field; `closed` is `value_in U`; `next` NULL or an upvalue of U |

`value_in U v`: tag 0..3, and if the tag is `VAL_OBJ`, the object
pointer is in U.  Nothing is freed before `freeVM`, so U only grows, and
`obj_body gv U k p` implies `obj_body gv U' k p` for any U' that extends U.

**Lending.**  `objlist_l gv U L objs p` is the list with the objects
whose pointers are in L lent out (header and body owned elsewhere):

```
objlist_l gv U L objs p = objlist_l gv U (q :: L) objs p * node gv U q k     (In (q,k) objs, q not in L)
```

`run` lends the object it is working on (a closure, its function, an
instance) and returns it; the compiler holds its functions lent for the
whole compilation.  No magic wands.

**Sizes (fix 15).**  Under the trusted `realloc` spec any allocation may
succeed, so the specs take their bounds from the code: string lengths
below `INT_MAX` (`concatenate` checks), capacities at most 2^30
(`growCapacity` exits past that), and a source of at most 2^30 bytes
(`readFile`).

**The VM part.**  `vm_rep gv` owns `vm`, with: all 16,384 (`STACK_MAX`)
stack slots `value_in U` (true from the start: `vm` is zero-initialised,
a nil `Value`), `stackTop = &stack[t]` with t <= 16,384, frames 0..frameCount
each with a closure of U and `slots = &stack[j]`, j <= t, both tables,
`openUpvalues` NULL or an upvalue of U, and `objlist_l gv U [] U
vm.objects`.

**The compiler part.**  `cw gv cs` (cs: the source's share, bytes and
base pointer) owns `parser`, `scanner` (as `scanner_at`, over the
source), the chain `current -> enclosing -> ...` of `Compiler` structs
(stack-allocated, `Tsh`), each with its function lent out of the list
and its locals' and upvalues' counts in bounds, every token's text
inside the source or one of the string literals the compiler uses, the
literals themselves, `currentClass`'s chain, and `rules` equal to its
initial table (each entry's functions with `func_ptr'`).  Compiler
functions take and return `cw gv cs * vm_rep gv`; `compile` builds `cw`
from `world gv * cstringn sh s n src` and takes it apart at the end.

## What changes

* Specs: every function whose spec says `world gv`, `objlist` or
  `obj_body` (about 100 of 162).
* Proved bodies that unfold those predicates must be redone: about 40
  of the 108 (the new* constructors, the tables, freeObject(s),
  initVM/freeVM, the compiler functions that read the parser, compile,
  repl, main, and the VM's operand readers after fix 14).  Bodies that
  only pass `world` through calls stay, with their `forward_call`
  arguments updated.
* Split groups: (1) objects, tables and strings; (2) the compiler;
  (3) the VM's helpers (calls, upvalues, `concatenate`, ...); (4) `run`,
  `interpret`, `runFile`, `clox_main`.  $50 cap each.
