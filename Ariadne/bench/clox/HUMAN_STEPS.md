# clox: human steps (G9)

Each question put to the owner, and why a machine could not decide it.

| Date | Question | Why a human | Decision |
|---|---|---|---|
| 2026-12-06 | clox is the next target (plan §13, step 2); verify the garbage collector or turn it off? | Choice of research target; scope of the proof. | Start clox; the collector off for the first proof. |
| 2026-12-06 | Fix 1 (C1, `README.md`): `push` checks the bound and reports "Stack overflow." (exit 70), or the compiler records each function's maximum stack depth, checked in `call()`? | Change to the program under verification. | `push` checks. |
| 2026-12-06 | Fix 2 (C2): `readFile` reads in chunks with `realloc` (pipes work; no `fseek`/`ftell`/`rewind`), or exits 74 if `ftell` fails? | Change to the program under verification (behavior on pipes). | Read in chunks. |
| 2026-12-06 | Fix 3: the VM trusts its compiler's bytecode (e.g. `OP_GET_LOCAL` reads `frame->slots[READ_BYTE()]` unchecked).  Checks in the VM where it reads an operand, or prove the compiler emits well-formed chunks? | Change to the program under verification; scope of the proof. | Checks in the VM. |
| 2026-12-06 | Fixes 4-9, for VST: NaN boxing off; `Value` and `Token` by pointer; fixed-argument `runtimeError`; `printf`/`fprintf` replaced by `fputs`/`fwrite`, a C integer printer and a trusted `fmt_number` ("%g", `fmt_double`'s spec); the collector removed; `stdin`/`stderr` and `main(void)` in `clox_vst.c`.  Each checked by the same output as upstream on the tests and benchmarks. | Changes to the program under verification; what is trusted. | Approved, all. |
| 2026-12-06 | Trusted specs for `clock` and `fmt_number` (`../../libc/TRUSTED_SPECS.md`); `memcmp` trusted or verified; `spec_clox.v`, the target and the first paid runs (`libc-memcmp` $10, `clox` $50, as huffman's). | What is trusted; public specs; paid runs. | "Go ahead": both trusted specs; `memcmp` verified from musl's source (Claude's choice under that approval: nothing added to the trust base); the runs. |
| 2026-12-07 | The first run ($47.10, 58 of 162 goals) is blocked by `void expression();` (unprototyped calls) and `clockNative`'s `long`-to-`double` cast.  Fix 11 (`(void)` everywhere), fix 12 (trusted `clock_seconds` in place of `clock`), and a continuation run ($50)? | Changes to the program under verification; what is trusted; a paid run. | "yes" |
| 2026-12-09 | After run 3 (108 of 162): fix 13 (`synchronize`'s `default: break;`); the `world` invariant redesigned by Claude then the open bodies split among runs (a), or one run redesigns it (b); weaken `call`'s spec. | Change to the program; how to spend paid runs. | Fix 13 yes; (a); `call` yes; $50 cap for each split run. |
