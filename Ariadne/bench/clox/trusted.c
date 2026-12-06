/* Ariadne: the function clox calls that is trusted, not verified with
 * VST: printf's "%g" (fix 6), with fmt_double's spec
 * (../../libc/TRUSTED_SPECS.md) for "%g" in place of "%.12g". */
#include <stdio.h>

void fmt_number(char *buf, size_t n, double v) { snprintf(buf, n, "%g", v); }
