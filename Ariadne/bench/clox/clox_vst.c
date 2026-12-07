/* Ariadne: the translation unit verified with VST, as
 * ../huffman/huffman_vst.c: clox's fixed sources (c/), musl's
 * definitions of the standard streams (fix 8) and the sources of the
 * libc functions verified from source (../../libc/proofs/), so one
 * semax_prog covers them.  trusted.c stays outside (trusted specs).  Preprocess with
 * musl's public headers, as huffman_vst.c (-I c).
 *
 * CompCert's semantics start only `int main(void)`, so clox's
 * main(argc, argv) is renamed clox_main and proved for every argv; the
 * main below calls it once, with no path, so it runs the REPL on
 * standard input (fix 9). */
#include "chunk.c"
#include "compiler.c"
#include "memory.c"
#include "object.c"
#include "scanner.c"
#include "table.c"
#include "value.c"
#include "vm.c"
#define main clox_main
#include "main.c"
#undef main
/* musl 1.2.6, src/stdio/std{in,out,err}.c: the streams' pointers. */
extern FILE __stdin_FILE, __stdout_FILE, __stderr_FILE;
FILE *const stdin = &__stdin_FILE;
FILE *const stdout = &__stdout_FILE;
FILE *const stderr = &__stderr_FILE;
/* Verified libc (../../libc/proofs/): musl's memcpy, memcmp, strlen. */
#include "../../libc/musl-1.2.6/src/string/memcpy.c"
#include "../../libc/musl-1.2.6/src/string/memcmp.c"
#include "../../libc/musl-1.2.6/src/string/strlen.c"

/* argv strings writable, as C11 says. */
int main(void) {
    char a0[] = "clox";
    const char *argv[2];
    argv[0] = a0; argv[1] = 0;
    return clox_main(1, argv);
}
