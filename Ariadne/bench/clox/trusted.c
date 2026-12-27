/* Ariadne: the functions clox calls that are trusted, not verified with
 * VST: printf's "%g" (fix 6), with fmt_double's spec
 * (../../libc/TRUSTED_SPECS.md) for "%g" in place of "%.12g"; and
 * clock() in seconds (fix 12: VST has no cast from long to double). */
#include <stdio.h>
#include <time.h>

void fmt_number(char *buf, size_t n, double v) { snprintf(buf, n, "%g", v); }
double clock_seconds(void) { return (double)clock() / CLOCKS_PER_SEC; }
