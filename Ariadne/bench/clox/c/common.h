//> Chunks of Bytecode common-h
#ifndef clox_common_h
#define clox_common_h

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
// Ariadne fix 4: NAN_BOXING is not defined (Value is a struct).
// Ariadne: the DEBUG_* switches (disassembler, trace, and fix 7's
// collector stress and log) are gone, with the code they guarded.
//> Local Variables uint8-count

#define UINT8_COUNT (UINT8_MAX + 1)
//< Local Variables uint8-count

#endif
