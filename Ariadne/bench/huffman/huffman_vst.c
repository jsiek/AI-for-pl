/* Ariadne: the translation unit verified with VST, as
 * ../picol/picol_vst.c (owner, 2026-11-22): huffman.c and huffcode.c,
 * musl's definitions of the standard streams, and the sources of the
 * libc functions verified from source (../../libc/proofs/), so one
 * semax_prog covers them.  trusted.c stays outside (trusted specs).
 * Preprocess with CompCert's defines and musl's public headers, as
 * picol_vst.c.
 *
 * CompCert's semantics start only `int main(void)`, so huffcode's
 * main(argc, argv) is renamed huffcode_main and proved for every argv;
 * the main below calls it once so that semax_prog also holds. */
#include "huffman.c"
#define main huffcode_main
#include "huffcode.c"
#undef main
/* musl 1.2.6, src/stdio/std{in,out,err}.c: the streams' pointers. */
extern FILE __stdin_FILE, __stdout_FILE, __stderr_FILE;
FILE *const stdin = &__stdin_FILE;
FILE *const stdout = &__stdout_FILE;
FILE *const stderr = &__stderr_FILE;
/* Verified libc: musl's memcpy, Ariadne's memset and qsort. */
#include "../../libc/musl-1.2.6/src/string/memcpy.c"
#include "../../libc/ariadne/memset.c"
#include "../../libc/ariadne/qsort.c"

/* Compress standard input to standard output (argv strings writable,
   as C11 says). */
int main(void) {
    char a0[] = "huffcode";
    char *argv[2];
    argv[0] = a0; argv[1] = 0;
    return huffcode_main(1, argv);
}
