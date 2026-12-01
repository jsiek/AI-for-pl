/* Ariadne's memset (owner, 2026-11-30; ../README.md).  musl's memset.c
 * rounds the pointer to a 4-byte boundary with k = -(uintptr_t)s & 3,
 * and in CompCert's semantics negating a pointer cast to an integer is
 * undefined, so it cannot be verified with VST; this is the plain byte
 * loop, verified (../proofs/verif_memset.v) against ../specs/memset.v. */
#include <string.h>

void *memset(void *dest, int c, size_t n)
{
	unsigned char *s = dest;
	size_t i;
	for (i = 0; i < n; i++)
		s[i] = (unsigned char)c;
	return dest;
}
