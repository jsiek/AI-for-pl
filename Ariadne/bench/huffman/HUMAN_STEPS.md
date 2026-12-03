# huffman: human steps (G9)

Each question put to the owner, and why a machine could not decide it.

| Date | Question | Why a human | Decision |
|---|---|---|---|
| 2026-11-26 | huffman is the next target, the first on the consolidated tool (`../../EVALUATION.md` §7). | Choice of research target. | Yes. |
| 2026-11-28 | Fixes 1–7 (`README.md`, "Proposed fixes"): bugs B1–B11. | Changes to the program under verification; fix 5 changes behavior (a pipe now exits 1). | Approved, all 7. |
| 2026-11-28 | Fix 4: `xmalloc`/`xrealloc` with `exit(1)`, or return errors up the call chain? | Error-handling design of the program. | `xmalloc`/`xrealloc` with `exit(1)`. |
| 2026-11-28 | Fixes 8–12: changes needed only for VST (no `fprintf`, local sort, local `argv` parsing, byte-array I/O, plain node fields). | Changes to the program under verification. | Approved, all 5 (fix 10 as a local parser, not a trusted `getopt` spec). |
| 2026-11-28 | Fix 9 again: sorting will recur, so a verified `qsort` in Ariadne's libc instead of a sort local to huffman? Insertion sort or O(n log n)? | Scope of the shared library; algorithm. | Yes, in `libc/ariadne/qsort.c`; a stable merge sort (insertion sort if `malloc` fails). huffman keeps its `qsort` calls; fix 9 is dropped. |
| 2026-11-29 | `qsort_spec` (`../../libc/specs/qsort.v`) also requires every element to be NULL or a pointer, as the prover run found? | Change to a public spec. | Approved. |
| 2026-11-30 | Fix 14 (`README.md`): loops storing `NULL` in place of `memset` on the two arrays of pointers, or a `memset` spec giving `mapsto_zeros` (a new lemma against VST's memory model)? | Change to the program under verification. | Fix 14, the loops. |
| 2026-11-30 | `qsort_cmp_spec`: the comparator gets two cells of the caller's array at a readable share `shc` (C11 7.22.5p2, Codex on #243), and a $10 re-run of `libc-qsort` from the earlier run? | Change to a public spec; paid run. | Approved, both. |
| 2026-11-28 | Fix 13: the 16 `assert`s: a trusted `__assert_fail` spec, or verify with `-DNDEBUG`? | What is trusted. | A trusted `__assert_fail` spec with postcondition `FF`, like `exit`; the C is unchanged. |
| 2026-11-30 | `fread_spec` (approved for picol) types the buffer's bytes `char`; huffman reads into `unsigned char` buffers. A flag picking `char` or `unsigned char`, or a second function? | Change to an approved trusted spec. | The flag (2026-11-30); withdrawn 2026-12-01, below. |
| 2026-11-30 | Fix 8 again: `errno_message` returns a string the caller can never give back. Replace it by `errno_value` and `fputs_strerror` (no string returned)? | Change to the program under verification; what is trusted. | Approved. |
| 2026-11-30 | `__assert_fail`'s spec: require its three strings readable, or nothing? | What is trusted. | Readable strings. |
| 2026-11-30 | Trusted specs for `fwrite`, `fgetc`, `fputc`, `fseek`, `errno_value`, `fputs_strerror`, `__assert_fail` (`../../libc/TRUSTED_SPECS.md`). | What is trusted. | Approved. |
| 2026-11-30 | `memset`: musl's cannot be verified (`k = -(uintptr_t)s & 3` is undefined in CompCert). Ariadne's own byte loop, verified (spec on `unsigned char` cells, $10 run), a trusted spec of musl's, or a loop in huffman? | Scope of the shared library; C, spec and paid run. | Ariadne's own `libc/ariadne/memset.c`, verified. |
| 2026-12-01 | `memcpy_spec` is also `char`-only: the same flag, a re-run of `libc-memcpy` and picol's proof updated? Then, on finding VST's conversion lemmas (`data_at_tarray_tschar_tuchar`, `memory_block_data_at__tarray_t{s,u}char_eq`), which the `memcpy` proof already uses: keep `memcpy_spec` unchanged and undo the `fread` flag? | Changes to public and trusted specs; paid run. | Approved the flag, then (after the correction) no flag on either: huffman's proof converts at its calls. |
| 2026-12-02 | Fix 15 (`README.md`): `calculate_huffman_codes` relies on `qsort` sorting `NULL`s last, which `qsort_spec` (a permutation) does not promise. Change the C, or strengthen `qsort_spec` to sortedness and re-prove `qsort`? | Change to the program under verification, or to a public spec. | Change the C. |
| 2026-12-02 | Fix 16: drop `assert(in && out)` in `memory_encode_file`/`memory_decode_file` (comparing `&__stdin_FILE`, a 0-byte block, with `NULL` is undefined in CompCert), or define the `FILE` objects in `huffman_vst.c` and pass their memory through the specs? | Change to the program under verification. | Drop the asserts. |
| 2026-12-02 | Fix 17: `-m` encode output can only be bounded by 32 bytes per input byte without Huffman optimality. Cap `-m` input at 134,217,455 bytes, add wrap checks to the cache, or leave `memory_encode_file` open? | Change to the program under verification (behavior on huge `-m` inputs). | Cap the input. |
