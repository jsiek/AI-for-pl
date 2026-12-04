# huffman

A Huffman compressor CLI, `upstream/` = github.com/drichardson/huffman
at commit `102150ac8ca5d5b8aa4a9ddd897a98e6793b8342` (2021-04-24),
the Unlicense (public domain, `upstream/LICENSE`; pin in
`upstream/PIN.md`).  Chosen from `../CANDIDATES.md` §3.  `huffman.c`
(the library: file mode and memory mode) and `huffcode.c` (the CLI,
`-m` selects memory mode) are the program.

The program under verification is `huffman.c`, `huffcode.c`,
`huffman.h` here: upstream's files plus the approved fixes 1–8,
10–12 (2026-11-29), 14 (2026-11-30) and 15–17 (2026-12-02) below, each
change commented with its fix number;
`upstream/` is unchanged.  `trusted.c` holds `errno_value` and `fputs_strerror` (fix 8),
which get trusted specs.  `qsort` comes from Ariadne's verified libc,
`../../libc/ariadne/qsort.c` (fix 9 dropped).  Diff against upstream:
`huffman.c` 47 lines removed, 125 added; `huffcode.c` 43 removed, 116
added; `huffman.h` unchanged.  The fixed sources build with plain
`gcc -std=c11` (no `-D_POSIX_C_SOURCE`; no warnings with `-Wall
-Wextra -pedantic`).

## `run_asan.sh`

`./run_asan.sh [SRC]` (default `upstream`; `.` is the fixed sources)
builds `huffcode` with `gcc -fsanitize=address,undefined
-fno-omit-frame-pointer -g -fno-sanitize-recover=all` (LSan on; a
sanitizer report exits 23, so it is never taken for huffcode's own
error status 1).  The fixed build links `trusted.c` and
`../../libc/ariadne/qsort.c` in place of glibc's `qsort` (checked with
`nm`).  It runs:

1. upstream's `run_tests.sh` in a temporary copy (9 round trips of
   `test_data/`, then the 15 issue-2 fuzzer files must fail with
   status 1); again with UBSan's nonnull check off, to see the rest;
2. round trips in file mode and in memory mode (`-m`) of an empty file,
   `x`, the 256 byte values, 4096 × `a`, and 1 MiB of seeded random
   bytes;
3. the reproducers of bugs B4–B8 below, each expecting the fixed
   behavior: B7 passes if the pipe round-trips or the encoder exits 1
   (fix 5); B8 passes if `-m` (and `-m -d`) on a directory does what
   file mode does (fix 6: encode as empty input; decode exits 1);
4. fixed sources only, "same output as upstream", against upstream
   built with plain gcc: encode and decode, file and memory mode, of
   `test_data/`, the edge inputs, 5000 random letters, upstream's
   `huffman.c`, 1024 random bytes and 2 MiB of `abab…` (byte-identical
   output and status 0 wherever upstream exits 0; where upstream fails
   on valid input, B2 or B3, the fixed output must be upstream's
   file-mode encoding or the original); encode and decode through
   standard input and output; decoding of the 15 issue-2 files and
   `leaf_on_path.huf` (same status 1 and same partial output wherever
   upstream exits 1; upstream crashes on all 16 in memory mode, B4/B5,
   printed as NOTE lines); and the same standard output, standard
   error and status as upstream (both run as `./huffcode`, since getopt
   prints `argv[0]`) for the file-open errors (fix 8: missing input,
   output in a missing directory, output a directory) and 27 command
   lines for fix 10 (`-x`, `-v`, `-:`, `-?`, `--foo`, missing
   arguments of `-i`/`-o`, clusters `-dx`, `-xd`, `-hx`, `-xh`,
   `-dmi`, `-iFILE`, `-mi FILE`, `-i -x`, `-i ''`, options ended by
   `--`, `-` or a word).

Result on upstream (2026-11-29, 10 s): **7 PASS, 12 FAIL**.

| Check | Result | Bug |
|---|---|---|
| upstream `run_tests.sh` | FAIL at `test_data/1_byte` (UBSan, `huffman.c:507`) | B1 |
| upstream `run_tests.sh`, nonnull check off | PASS (all 24) | |
| round trips, file mode: empty, all 256, random 1 MiB | PASS | |
| round trips, file mode: `x`, 4096 × `a` | FAIL (UBSan, `huffman.c:507`) | B1 |
| round trips, `-m`: all 256, random 1 MiB | PASS | |
| round trips, `-m`: `x`, 4096 × `a` | FAIL (assertion, `huffman.c:268`) | B2 |
| round trip, `-m`: empty | FAIL (decoder exits 1, no report) | B3 |
| file mode rejects `leaf_on_path.huf` | PASS | |
| `-m -d` rejects `leaf_on_path.huf` | FAIL (UBSan, `huffman.c:816`) | B4 |
| `-m -d` rejects the 15 issue-2 files | FAIL, all 15 (`huffman.c:805`, `:816`, `:1084`, SEGV) | B4, B5 |
| `-m -d` survives a failed `malloc` | FAIL (UBSan, `huffman.c:1086`) | B6 |
| `ab` from a pipe round-trips or the encoder exits 1 | FAIL (exits 0, decodes to nothing) | B7 |
| `-m` on a directory as file mode (plain gcc build) | FAIL (SIGSEGV in `free`, `huffcode.c:143`) | B8 |
| `-m -d` on a directory as file mode (plain gcc build) | FAIL (SIGSEGV, `huffcode.c:190`) | B8 |

No LSan report in any check that ran to the end.  (The 2026-11-26 run
had 11 FAIL; the `-m -d` directory check is new.)

Result on the fixed sources (2026-11-29, 31 s): **137 PASS, 0 FAIL**,
no sanitizer report.  Sections 1–3: 20 PASS (the failed `malloc` now
prints `Out of memory` and exits 1; the pipe encoder exits 1).
Section 4: 68 encode/decode comparisons (17 inputs) pass: 55
byte-identical to upstream, and 13 where upstream fails (6 × B2, `-m`
encode of one symbol aborts; 7 × B3, `-m -d` of an encoding of empty
or one-symbol input exits 1) give
upstream's file-mode encoding and the original; stdin/stdout encode
and decode are identical; the 16 invalid files decode in file mode
with upstream's status 1 and output (16 NOTE lines for memory mode,
where upstream crashes); 31 message checks give upstream's exact
bytes, e.g. `./huffcode: invalid option -- 'x'`, `./huffcode: option
requires an argument -- 'i'`, `Can't open output file '…/dir': Is a
directory`.

## Bugs

Observed (B1–B6 under the sanitizers; B7, B8 as wrong output or a
crash):

- **B1. `fwrite(NULL, 1, 0, out)`** (`huffman.c:507`).  If the input
  has one distinct byte value then its code has 0 bits and
  `p->bits == NULL` (`new_code`, `huffman.c:123-128`), and
  `write_code_table` passes it to `fwrite` (C11 7.1.4: undefined even
  for 0 bytes).  `printf x > one; huffcode -i one -o one.huf` →
  `huffman.c:507:8: runtime error: null pointer passed as argument 1`.
  Upstream's own `run_tests.sh` stops here.
- **B2. `-m` cannot encode one distinct byte value.**  The same NULL
  `bits` reaches `write_cache(pc, NULL, 0)` (`huffman.c:560`), whose
  `assert(pc && to_write)` (`huffman.c:268`) aborts:
  `huffcode -m -i one -o one.huf` → `Assertion 'pc && to_write'
  failed`, empty output.  (With `NDEBUG` it would be
  `memcpy(…, NULL, 0)`, `huffman.c:289`.)
- **B3. `-m -d` rejects valid encodings of empty and one-symbol
  inputs.**  `memread` (`huffman.c:730`) tests
  `readlen + *pindex >= buflen`, so a read that ends exactly at the end
  of the buffer fails: `: > empty; huffcode -m -i empty -o e.huf;
  huffcode -m -d -i e.huf -o e.out` exits 1 (the 8-byte header is the
  whole file).  Also found by reading: a 0-bit code adds no leaf
  (`huffman.c:801` loop runs 0 times), so if the off-by-one were fixed
  alone then `aaa` would decode to nothing.
- **B4. `-m -d` reads a leaf's `symbol` as child pointers.**  File mode
  checks `p->isLeaf` while inserting a code (`huffman.c:674`); memory
  mode does not (`huffman.c:801-825`).  `leaf_on_path.huf` (15 bytes:
  count 2, length 1; `a` with the 1-bit code 0; `b` with the 3-bit code
  000; one data byte):
  ```
  00 00 00 02  00 00 00 01  61 01 00  62 03 00  00
  ```
  `huffcode -m -d -i leaf_on_path.huf` → `huffman.c:816:10: runtime
  error: member access within misaligned address 0xbebebebebebebe61`
  (the union's `zero` is `a` plus 7 uninitialized bytes).  File mode
  exits 1.
- **B5. `-m -d` follows a missing child.**  `huffman_decode_memory`
  dereferences `p` without the `p == NULL` test that file mode has
  (`huffman.c:1081-1084` vs `:985`).  All 15 files in
  `upstream/test_data/reported_issues/issue2/` crash in memory mode
  (6 at `huffman.c:1084`, `member access within null pointer`; 5 at
  `:805` and 3 at `:816` as in B4; 1 ASan SEGV); file mode rejects
  them.
- **B6. Unchecked `malloc(data_count)`** (`huffman.c:1071`), where
  `data_count` comes from the input.  With
  `ASAN_OPTIONS=allocator_may_return_null=1:max_allocation_size_mb=1`,
  `huffcode -m -d` on the encoding of 2 MiB of `abab…` → `huffman.c:1086:19:
  runtime error: store to null pointer`.
- **B7. Encoding from a pipe loses the data.**  The encoder reads its
  input twice; `rewind(in)` (`huffman.c:934`, no result) fails on a
  pipe, so the second pass reads nothing: `printf ab | huffcode |
  huffcode -d` prints nothing and both exit 0.  Found by reading: if
  the second pass sees a byte value the first did not (input changed
  between passes) then `code` is NULL and `code->numbits`
  (`huffman.c:845`) dereferences it.
- **B8. `-m` on a directory: double free** (`huffcode.c:143`; likewise
  `:190` with `-d`).  `fread` fails without setting end of file, so
  `while (!feof(in))` grows the buffer 1 KiB at a time until the
  `unsigned int len` wraps to 0; `realloc(buf, 0)` frees `buf` and
  returns NULL, and `free(buf)` frees it again.  `mkdir d; huffcode -m
  -i d -o x` → SIGSEGV in glibc `free` (gdb: `huffcode.c:143`, `len =
  0`); about 1 s in a plain build.  Not run under ASan, whose `realloc`
  copies the buffer each time.

Found by reading (not run):

- **B9. Unchecked allocations:** `malloc` at `huffman.c:64`, `:126`,
  `:138`, `:148`, `:453`, `:658`, `:787`; `realloc` at `huffman.c:109`
  (`bits[newSize - 1] = 0` on NULL).  `flush_cache`'s failure is
  ignored at `huffman.c:277` and `:1042` (output silently truncated,
  status 0).
- **B10. Files left open:** with `-m`, `main` returns at
  `huffcode.c:100` before the `fclose` calls; if the output file does
  not open then `huffcode.c:93` returns with the input open
  (`huffcode -i one -o /nonexistent/x`).  No visible effect (exit
  closes them), but a `FILE_handle` left at `main`'s return fails leak
  freedom (`../../libc/TRUSTED_SPECS.md`).
- **B11. Wrap at 4 GiB** (`unsigned int`, defined but wrong): the byte
  count `total_count` (`huffman.c:311`) of an input of 2^32 + k bytes
  is written as k, so decoding stops after k bytes; `len` in
  `huffcode.c:138`/`:185` wraps into B8.

No signed overflow found (the signed variables are `int c`, `int opt`
and `long curbyte` at `huffman.c:66`, bounded by 32).

## Fixes to the C (approved by the owner 2026-11-28, HUMAN_STEPS.md)

Smallest change per item.  Fixes 1–8 and 10–12 applied 2026-11-29
(details below, "As applied"); fix 9 dropped; fix 13 needs no C
change; fix 14 is pending.  "Same output" means the bytes written for
every input on which upstream does not fail; checked by `run_asan.sh`
section 4 against `upstream/`.

1.  **Skip empty code writes** (B1, B2).  Bug.
    ```c
    if (fwrite(p->bits, 1, numbytes, out) != numbytes)        /* before, :507 */
    if (numbytes > 0 && fwrite(p->bits, 1, numbytes, out) != numbytes)  /* after */
    ```
    and `if (numbytes > 0 && write_cache(pc, p->bits, numbytes))` at
    `:560`.  Same output (0 bytes were written).
2.  **Memory decoder: same table rules as the file decoder** (B3, B4).
    Bug.  `memread`'s test becomes `if (readlen > buflen - *pindex)`
    (`:730`; also cannot wrap); `read_code_table_from_memory` takes
    `read_code_table`'s handling of a 0-bit code (`:626-653`: one leaf
    as the root) and its leaf test (`:674-680`):
    ```c
    for (curbit = 0; curbit < numbits; ++curbit)
    {
        if (p->isLeaf) { free(bytes); free_huffman_tree(root); return NULL; }  /* new */
        if (get_bit(bytes, curbit))
    ```
    and `huffman_decode_memory` handles a leaf root (repeat its symbol
    `data_count` times) and an empty table as `huffman_decode_file`
    does (`:957-974`).  Same output where upstream succeeds; empty and
    one-symbol encodings now decode.
3.  **Memory decoder: test for a missing child** (B5).  Bug.  As in
    file mode (`:985`):
    ```c
    p = byte & mask ? p->one : p->zero;
    if (p == NULL) { free(buf); free_huffman_tree(root); return 1; }   /* new */
    ```
4.  **Check every allocation** (B6, B9).  Bug.  As picol's `xrealloc`:
    `xmalloc`/`xrealloc` print `Out of memory` to `stderr` and
    `exit(1)` on NULL (the owner's 2026-11-22 decision: memory held at
    `exit` is outside leak freedom).
    ```c
    bits = (unsigned char*)realloc(bits, newSize);    /* before, :109 */
    bits = (unsigned char*)xrealloc(bits, newSize);   /* after */
    ```
    The `if (!tmp)` branches after `realloc` become unreachable and go.
    Same output unless memory runs out.  (Alternative: return errors up
    through `new_code`, `build_symbol_encoder` and
    `calculate_huffman_codes`; more code.)
5.  **Fail if the input cannot be read twice** (B7).  Bug, and needed
    for the proof: a `FILE` spec says nothing that relates the second
    pass's bytes to the first's, so `code` must be tested.
    ```c
    rewind(in);                                         /* before, :934 */
    if (fseek(in, 0, SEEK_SET) != 0) { rc = 1; ... }    /* after: skip to the frees */
    huffman_code* code = (*se)[uc];
    if (code == NULL) return 1;                         /* new, :842 */
    ```
    Same output for regular files; a pipe now exits 1 (upstream: a
    header only, status 0).  Replaces `rewind` by `fseek`.
6.  **`-m` read loop stops on a short read** (B8, B11).  Bug.
    ```c
    while (!feof(in)) { ...; cur += fread(buf + cur, 1, inc, in); }   /* before */
    do { ...; n = fread(buf + cur, 1, inc, in); cur += n; }           /* after */
    while (n == inc && len <= UINT_MAX - inc);
    ```
    (and fail if the bound stops it).  Same output for files; a
    directory then encodes as empty input, as file mode already does.
    Removes `feof`.
7.  **Close files on every path** (B10).  Bug (handles).  `return
    compress ? memory_encode_file(in, out) : ...;` (`huffcode.c:100`)
    becomes `rc = ...;` and falls through to the `fclose` calls; the
    output-open failure (`huffcode.c:93`) closes `in` first.  Same
    output.
8.  **No variadic calls** (VST cannot verify a call to `fprintf`,
    `huffcode.c:78`, `:91`; the owner's 2026-11-22 rule).
    ```c
    fprintf(stderr, "Can't open input file '%s': %s\n", file_in, strerror(errno));  /* before */
    fputs("Can't open input file '", stderr); fputs(file_in, stderr);              /* after */
    fputs("': ", stderr); fputs_strerror(e, stderr); fputs("\n", stderr);
    ```
    with `int e = errno_value();` first.  Two trusted wrappers in place
    of `strerror` and `__errno_location`: `errno_value()` (`return
    errno;`) and `fputs_strerror(e, f)` (`fputs(strerror(e), f);`).  As
    first applied, one wrapper `errno_message()` returned
    `strerror(errno)`, but its string could never be given back, so
    `open_error` would not verify (owner, 2026-11-30).  Same output
    (`stderr` is unbuffered; the same bytes in more writes).
9.  **Dropped (owner, 2026-11-28): huffman keeps `qsort`, which comes
    from Ariadne's verified libc (`../../libc/ariadne/qsort.c`, a stable
    merge sort); its proof uses `SFComp` against `qsort_cmp_spec`
    (`../../libc/specs/qsort.v`).**  As proposed: a local sort instead
    of `qsort` (musl's `qsort.c` is rejected by clightgen, below).
    Ties (equal counts) decide the tree, so the order matters.  A
    scratch build with a stable insertion sort gave byte-identical
    compressed output to glibc's `qsort` on 13 inputs (`test_data/`,
    `huffman.c`, the 256 byte values, 1 MiB random, 5000 random
    letters); upstream's output already depends on the libc's `qsort`.
10. **Parse `argv` locally instead of `getopt`** (VST: `getopt` writes
    the extern global `optarg`, `huffcode.c:44-52`; musl's `getopt.c`
    is rejected by clightgen).  A loop over `argv` for `-i FILE`,
    `-iFILE`, `-o`, `-c`, `-d`, `-h`, `-m`, clusters such as `-dm`,
    `--`, and the first non-option ending the options (POSIX getopt, as
    `__posix_getopt` does).  Same output on valid command lines; for an
    invalid option glibc's messages (`huffcode: invalid option -- 'x'`,
    `option requires an argument -- 'i'`) must be reproduced with
    `fputs`.  Note `-v` is in upstream's option string but has no case:
    it prints the usage and exits 1, like an unknown option.
    (Alternative: a trusted spec of `getopt` with `optarg`, `optind`.)
11. **Byte order without `htonl`/`ntohl` and without reading an `int`
    as bytes** (VST: `fread(&count, 4, 1, in)` at `huffman.c:580`,
    `:594`, `memcpy` into a `uint32_t` at `:747`, `:756`, `fwrite(&i,
    4, 1, out)` at `:486`, `:491` treat a `uint32_t` as 4 `char`s; the
    approved `fread` spec gives `char` cells, and VST has no rule that
    turns 4 bytes into an `int`).
    ```c
    if (fread(&count, sizeof(count), 1, in) != 1) ...; count = ntohl(count);  /* before */
    unsigned char b[4];                                                        /* after */
    if (fread(b, 1, 4, in) != 4) ...;
    count = (uint32_t)b[0] << 24 | (uint32_t)b[1] << 16 | (uint32_t)b[2] << 8 | b[3];
    ```
    and the inverse for writing.  Same bytes (network order is
    big-endian).  Removes `htonl`, `ntohl`.
12. **Name the union's members, or drop the union** (VST:
    `huffman.c:24-31` has an anonymous union holding an anonymous
    struct; clightgen names both members with the same bare number,
    `18727075383868559167%positive`, with no `Definition`, so proofs
    must spell field paths with it).  Smallest for the proofs: plain
    fields `zero`, `one`, `symbol` (8 more bytes per node), with
    `new_leaf_node` setting `zero = one = NULL`.  Same output.
13. **`assert`** (16 calls, `huffman.c:218`, `:235`, `:245`, `:268`,
    `:269`, `:655`, `:684`, `:690`, `:693`, `:698`, `:704`, `:707`,
    `:726`, `:727`; `huffcode.c:132`, `:179`) call `__assert_fail`.
    No C change: either a trusted spec of `__assert_fail` like the
    approved `exit` (postcondition `FF`), or verify a build with
    `-DNDEBUG` (fix 1 removes the one assertion that fails).
14. **Store `NULL` in a loop instead of `memset` on arrays of pointers**
    (VST; approved by the owner 2026-11-30, applied).
    `init_frequencies` (`huffman.c:193`) zero-fills `SymbolFrequencies`
    (`huffman_node*[256]`) and `calculate_huffman_codes` (`:454`) the
    `SymbolEncoder` (`huffman_code*[256]`) with `memset`.  The proof
    then needs `data_at sh (tarray (tptr t) 256) (repeat nullval 256)`:
    `qsort_spec` requires every element to be NULL or a pointer
    (`../../libc/specs/qsort.v`, `Forall is_pointer_or_null l`), and the
    `if (!pSF[uc])` / `if (p)` tests read the elements as pointers.
    VST 2.17 cannot get there from a byte-level `memset` postcondition
    (evidence below), so:
    ```c
    memset(pSF, 0, sizeof(SymbolFrequencies));             /* before, :193 */
    unsigned int k;                                        /* after */
    for (k = 0; k < MAX_SYMBOLS; ++k)
        pSF[k] = NULL;

    memset(pSE, 0, sizeof(SymbolEncoder));                 /* before, :454 */
    for (i = 0; i < MAX_SYMBOLS; ++i)                      /* after (i is free here) */
        (*pSE)[i] = NULL;
    ```
    Same output: `run_asan.sh` on a scratch copy of the fixed sources
    with this change, 137 PASS, 0 FAIL (2026-11-29).  `memset` is then
    left only at `:68` (`unsigned char` bytes, which a byte-level spec
    covers); if that one became a loop too, `memset` would leave the
    externals.

    Evidence (VST 2.17 sources in the image,
    `~/.opam/4.14.2/lib/coq/user-contrib/VST/`):
    - VST has the step from zero bytes to NULL pointers, but only from
      `mapsto_zeros`: `floyd/field_compat.v:1018`
      `mapsto_zeros_data_atTarrayTptr_nullval_N`: `mapsto_zeros (N *
      size_chunk Mptr) sh (Vptr b z) |-- data_at sh (tarray (Tpointer t
      noattr) N) (repeat nullval N) (Vptr b z)` (readable share,
      `Mptr`-aligned); in general `floyd/field_at.v:1030`
      `mapsto_zero_data_at_zero`: `mapsto_zeros (sizeof t) sh p |--
      data_at sh t (zero_val t) p`, with `zero_val` of an array =
      `Zrepeat (zero_val t0) n` (`floyd/reptype_lemmas.v:559`) and
      `zero_val (Tpointer t a) = nullval`
      (`floyd/data_at_rec_lemmas.v:202`).
    - Nothing produces `mapsto_zeros` except a zero-initialized global
      (`floyd/globals_lemmas.v:206`, `Init_space n => mapsto_zeros n sh
      v`) and splitting a `mapsto_zeros` (`floyd/aggregate_pred.v:1255`,
      `veric/mapsto_memory_block.v:1497`).  Every lemma that mentions
      `mapsto_zeros` or `address_mapsto_zeros'` has it on the left of
      `|--` (grep over `veric/` and `floyd/`).  In particular there is
      no lemma from `data_at sh (tarray tuchar n) (repeat (Vint
      Int.zero) n)` (or `tschar`) to `mapsto_zeros n sh`, and
      `memory_block` is strictly weaker (`veric/SeparationLogic.v:761`
      `mapsto_zeros_memory_block` goes only from zeros to
      `memory_block`; it forgets the contents).
    - The missing step is true in CompCert's memory model (a byte cell
      whose value decodes to `Vint Int.zero` holds `Byte Byte.zero`),
      but proving it means a resource-level proof inside `veric`, in
      the style of `veric/mapsto_memory_block.v:1635`
      `address_mapsto_address_mapsto_zeros` (which goes the other way,
      zeros to one `Mptr` `nullval`).  The alternative to this fix:
      a `memset` spec whose postcondition for `c == 0` is `mapsto_zeros
      n sh p`, with that one lemma proved once in Ariadne's libc (not
      in each target's proof).
15. **`calculate_huffman_codes` does not rely on `qsort` putting the
    `NULL`s last** (VST; approved by the owner 2026-12-02, applied).
    `qsort_spec` promises only a permutation.  With 3 leaves, the code
    sets `pSF[1] = NULL` and calls `qsort(pSF, 3, …)`; the spec allows
    `[NULL, N1, Lc]`, and then `m1 = pSF[0]` is `NULL` and
    `m1->count` dereferences it.  The fix moves the non-`NULL` entries to
    the front after the first sort, and after each merge closes the
    hole at `pSF[1]` by shifting the rest down (keeping their order), so
    entries `0..n-1` are never `NULL` whatever order `qsort` returns:
    ```c
    for (n = 0; n < MAX_SYMBOLS && pSF[n]; ++n) ;      /* before */
    for (i = 0, n = 0; i < MAX_SYMBOLS; ++i)           /* after */
        if (pSF[i]) { m1 = pSF[i]; pSF[i] = NULL; pSF[n++] = m1; }

    for (i = 1; i < n; ++i) { … pSF[1] = NULL; qsort(pSF, n, …); }   /* before */
    while (n > 1) { …                                                 /* after */
        for (i = 1; i + 1 < n; ++i) pSF[i] = pSF[i + 1];
        pSF[n - 1] = NULL; --n; qsort(pSF, n, …); }
    ```
    Same output: the sort is stable, so dropping the `NULL` (which
    sorted last) leaves the order of the rest unchanged.  (Filling the
    hole with the last entry instead changed the tree on ties: 10
    "same output" FAILs.)
16. **No `assert(in && out)` in `memory_encode_file`,
    `memory_decode_file`** (VST; approved 2026-12-02, applied).  With
    `huffcode -m`, `in` is `stdin = &__stdin_FILE`, which is only
    declared `extern`; CompCert gives it 0 bytes, and comparing its
    address with `NULL` is undefined there.  Every caller passes an
    open stream.  `huffcode.c` no longer includes `<assert.h>`.
17. **`-m` encode refuses inputs over 134,217,455 bytes** (VST;
    approved 2026-12-02, applied).  `flush_cache` and `write_cache`
    compute `newlen = *pbufoutlen + n` with no wrap check.  The proof
    bounds the output by 32 bytes per input byte (codes are at most 256
    bits) plus the code table (8712 bytes); a tighter bound would need
    Huffman's optimality.  So `memory_encode_file` returns 1 if `cur >
    (UINT_MAX - 8713) / 32`.  File mode is unchanged.

`run_asan.sh .` with fixes 15–17 (2026-12-02): **137 PASS, 0 FAIL**.

### As applied (2026-11-29)

Where the applied C differs in detail from the sketches above:

- Fix 2: `read_code_table_from_memory` keeps its initial non-leaf
  root; a 0-bit code is accepted only if it is the last entry and the
  root has no child yet (then every entry before it would have given
  the root a child, so it is the table's one entry), and the leaf
  becomes the root.  The 0-bit test comes before the `malloc` of the
  code bytes, so that `malloc` is never of 0 bytes.  It also rejects
  `count == 0` with data bytes, as `read_code_table` does (`:601`).
  `count > 256` is still accepted in memory mode (file mode rejects
  it, `:587`; not a safety issue, and upstream succeeds there).
- Fix 4: `xmalloc`/`xrealloc` are `static` in `huffman.c`;
  `init_cache`'s `malloc` (`:222`) and `huffcode.c`'s `realloc` loops
  were already checked and are unchanged.  `flush_cache` keeps its
  `int` result (now always 0).  `xmalloc(data_count)` in
  `huffman_decode_memory` asks for 0 bytes when the encoding has no
  data (empty input); glibc and musl return a non-NULL pointer, but a
  libc that returns NULL there would make it print `Out of memory`.
  `huffman.c` now writes to `stderr`
  (the `Out of memory` message), so it too reads `stderr` through
  `huffman_vst.c`.
- Fix 5: if `fseek` fails nothing is written (not even the header)
  and the status is 1.
- Fix 6: also makes `-m -d` on a directory exit 1, as file mode does.
- Fix 8: one helper `open_error(what, file)` with six `fputs` calls;
  it calls `errno_value()` before the first `fputs`, as upstream
  evaluated `strerror(errno)` before printing.
- Fix 10: a helper `option_error(prog, message, c)` prints glibc's
  `"%s: %s -- '%c'\n"` with `fputs` and one `fputc`; the parser sets
  `opt = 0` after a missing argument (getopt's `'?'`, which could also
  be a real option character) so `default` prints the usage without a
  second message, and `v` prints only the usage, as upstream.

Not changes to the C, by earlier decisions: `stdin`/`stdout`/`stderr`
(`huffcode.c:37`, `:38`, `:61`, `:67`, `:79`, `:92`) are read through a
`huffman_vst.c` with musl's definitions, as `picol_vst.c`; `main(argc,
argv)` is proved as `huffcode_main` for every `argv` with a
`main(void)` wrapper.

## What VST cannot verify as is (survey, 2026-11-26)

| Feature | Where | Fix |
|---|---|---|
| reachable `goto` | none | |
| `switch` that can fall off the end | none (`huffcode.c:46` has `default`) | |
| variadic calls | `fprintf` at `huffcode.c:78`, `:91` (`printf` at `huffman.c:373-422` is under `#if 0`) | 8 |
| variadic definitions | none | |
| extern globals without initializer | `stdin` `huffcode.c:37`; `stdout` `:38`, `:61`; `stderr` `:67`, `:79`, `:92`; `optarg` `:49`, `:52` (`errno` is a call to `__errno_location`) | `huffman_vst.c`; 10 |
| calls through function pointers | `qsort(…, SFComp)` `huffman.c:419`, `:449` | 9 |
| struct arguments/returns by value | none | |
| `setjmp`/`longjmp` | none | |
| signed overflow | none found | |
| an `int` read or written as bytes | `huffman.c:486`, `:491`, `:580`, `:594`, `:747`, `:756` | 11 |
| anonymous union/struct members | `huffman.c:24-31` | 12 |
| union type punning on bad input | `huffman.c:805`, `:816` (B4) | 2 |

## clightgen (2026-11-26, CompCert 3.17, `../../vst/run.sh`)

`clightgen -normalize huffman.c`: accepted, no output.
`clightgen -normalize huffcode.c`: rejected:
```
huffcode.c:44: warning: implicit declaration of function 'getopt' is invalid in C99 [-Wimplicit-function-declaration]
huffcode.c:49: error: use of undeclared identifier 'optarg'
```
With `-D_POSIX_C_SOURCE=200809L` (or upstream Makefile's
`-D_POSIX_C_SOURCE=2`): accepted, no output.  As `../CANDIDATES.md`
says.  The image's headers are glibc's (`getopt` is `__posix_getopt`).

Fixed sources (2026-11-29), `python3 ../../ariadne/cli.py ready FILE.c`
(clightgen plus the pre-pass).  `ready` copies only the `.c` file into
a scratch directory, so `#include "huffman.h"` is not found; it was run
on copies with `huffman.h` pasted in place of the `#include`.  Both are
accepted with no extra arguments (fix 10 removed the need for
`-D_POSIX_C_SOURCE`).  Findings:

- `huffcode.c`: extern globals `stdin`, `stdout`, `stderr` only
  (`huffman_vst.c`, as planned).
- `huffman.c`: extern global `stderr` (new: the `Out of memory`
  message of fix 4), and `SFComp` address taken in
  `calculate_huffman_codes` (expected: huffman keeps `qsort`, whose
  proof uses `SFComp` against `qsort_cmp_spec`).

## External functions

22, from the two Clight files' `External` declarations (`malloc`,
`free` are `EF_malloc`, `EF_free`), plus the globals above.
`musl_clight.py` was run on the new candidates (2026-11-26).

| Function | Call sites | Status |
|---|---|---|
| `memcpy` | `huffman.c:80`, `:254`, `:282`, `:289`, `:732` | **verified** from musl (`../../libc/proofs/verif_memcpy.v`) |
| `malloc`, `free` | many | VST's allocator specs (axioms on the allow-list) |
| `realloc` | `huffman.c:109`, `:250`, `:279`; `huffcode.c:139`, `:186` | **approved** trusted spec (`../../libc/TRUSTED_SPECS.md`) |
| `fopen`, `fclose` | `huffcode.c:75`, `:88`, `:116`, `:121` | **approved** |
| `fputs` | `huffcode.c:22` (fix 8 adds more) | **approved** |
| `fread` | `huffman.c:580`, `:594`, `:659`; `huffcode.c:148`, `:195` | **approved** (`char` cells; huffman's `unsigned char` buffers convert with VST's `data_at_tarray_tschar_tuchar`) |
| `memset` | `huffman.c:68`, `:193`, `:454` | new; musl `memset.c` accepted by clightgen: verify from musl |
| `htonl`, `ntohl` | `huffman.c:485`, `:490`, `:531`, `:537`, `:585`, `:599`, `:753`, `:762` | new; musl accepted; removed by fix 11 |
| `qsort` | `huffman.c:419`, `:449` | new; musl `qsort.c` rejected (`atomic_arch.h:114`: inline `asm`); removed by fix 9 |
| `fwrite` | `huffman.c:486`, `:491`, `:507`; `huffcode.c:164`, `:211` | **approved** 2026-11-30 |
| `fgetc` | `huffman.c:305`, `:612`, `:619`, `:839`, `:978` | **approved** 2026-11-30 |
| `fputc` | `huffman.c:502`, `:504`, `:854`, `:868`, `:970`, `:996` | **approved** 2026-11-30 |
| `rewind` | `huffman.c:934` | new; fix 5 replaces it by `fseek` (**approved** 2026-11-30) |
| `feof` | `huffcode.c:135`, `:182` | new; removed by fix 6 |
| `fprintf` | `huffcode.c:78`, `:91` | new, variadic; removed by fix 8 |
| `strerror`, `__errno_location` | `huffcode.c:79`, `:92` | new; musl rejected (`syscall_arch.h`); fix 8: trusted wrappers `errno_value`, `fputs_strerror` (**approved** 2026-11-30) |
| `getopt` (`__posix_getopt`) | `huffcode.c:44` | new; musl `getopt.c` rejected (`syscall_arch.h`); removed by fix 10 |
| `__assert_fail` | the 16 `assert`s | trusted spec (fix 13; **approved** 2026-11-30: readable strings, never returns) |

Counts: 1 verified (`memcpy`); 5 with approved trusted specs (`realloc`,
`fopen`, `fclose`, `fputs`, `fread`) plus VST's `malloc`/`free`; 14
new.  If fixes 5, 8–11 and 13 (`-DNDEBUG`) are taken then the new
ones left are `memset` (verify from musl) and trusted specs for
`fwrite`, `fgetc`, `fputc`, `fseek` and `errno_message`, each for the
owner's approval.

After the fixes (2026-11-29, from `ready`'s externals): `huffman.c`
calls `__assert_fail`, `exit`, `fgetc`, `fputc`, `fputs`, `fread`,
`fseek`, `fwrite`, `memcpy`, `memset`, `qsort`, `realloc` (plus
`malloc`, `free`); `huffcode.c` calls `__assert_fail`,
`errno_value`, `fputs_strerror`, `fclose`, `fopen`, `fputc` (fix 10's message),
`fputs`, `fread`, `fwrite`, `realloc`.  New since the survey: `exit`
(approved spec, picol) and `fputc` in `huffcode.c`.

## Prover runs (target `huffman`, `targets.toml`; task `TASK.md`)

| Run | Budget | Spent | Time | Result |
|---|---|---|---|---|
| 2026-12-01 | $50 | $48.65 | 5.3 h, two sessions | 30 of 48 bodies proved (`Qed`), including the replayed libc proofs (`memcpy`, `memset`, `qsort` and its helpers), `SFComp` (huffman's `qsort` comparator), the tree and cache functions, file encoding and `main`.  Open (18, `Admitted`; 17 are stubs in `huff_rest.v`): `memread`, `reverse_bits`, `new_code`, `build_symbol_encoder`, `calculate_huffman_codes`, `flush_cache`, `write_cache`, `write_code_table`, `write_code_table_to_memory`, `do_memory_encode`, `read_code_table`, `read_code_table_from_memory`, `huffman_decode_file`, `huffman_decode_memory`, `huffman_encode_memory`, `memory_encode_file`, `memory_decode_file`, `huffcode_main`; so `prog_correct` is open.  Run directory `../../runs/huffman/run-20261201-104210`; the proof is kept in `proofs/` (`proof_files.txt` gives the build order; re-check with `python3 Ariadne/ariadne/cli.py check huffman Ariadne/bench/huffman/proofs`). |
| 2026-12-01/03 | (Claude Code agents, no `cli.py run`) | | four agents in parallel, then two | **PROVED**: the other 18 bodies and `prog_correct`, on the C with fixes 15–17.  `cli.py check huffman Ariadne/bench/huffman/proofs` (with coqchk): all 48 bodies `Qed`, no axioms beyond VST's and the approved trusted specs of `spec_huffman.v`.  Spec changes, all to the group's own functions with every proved body still compiling: `write_cache` requires `0 < Zlength wb` (a zero-length buffer gives no valid pointer for `assert(pc && to_write)`); `write_code_table_to_memory`, `do_memory_encode` return 0 with lower bounds on the output; `huffman_encode_memory`'s post says if `r ≠ 0` then `out = NULL`, if `r = 0` then `out ≠ NULL`, and the output fits in an `unsigned`; `memread`, `read_code_table_from_memory`, `huffman_decode_memory` take the buffer with a tail `tl` of unused cells and `0 < Zlength bl + Zlength tl` (an empty input file gives `if (buf)` no valid pointer otherwise).  `prog_correct` gets past the out-of-memory step with picol's `my_sfc` tactic. |
