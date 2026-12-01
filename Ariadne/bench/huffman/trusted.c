/* Ariadne: functions huffcode.c calls that are trusted, not verified with
 * VST.  Each will get a spec for the owner's approval (README.md). */
#include <errno.h>
#include <string.h>

/* Fix 8: strerror(errno) as one call; musl's strerror and errno are
 * rejected by clightgen (syscall_arch.h). */
const char* errno_message(void)
{
	return strerror(errno);
}
