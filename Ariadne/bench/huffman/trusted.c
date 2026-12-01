/* Ariadne: functions huffcode.c calls that are trusted, not verified with
 * VST (specs approved by the owner 2026-11-30: ../../libc/specs/).
 * musl's strerror and errno are rejected by clightgen (syscall_arch.h). */
#include <errno.h>
#include <stdio.h>
#include <string.h>

/* Fix 8: errno, read before fputs can change it. */
int errno_value(void)
{
	return errno;
}

/* Fix 8: strerror(e) written to f, so no string comes back to the
 * caller. */
void fputs_strerror(int e, FILE* f)
{
	fputs(strerror(e), f);
}
