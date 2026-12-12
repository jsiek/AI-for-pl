//> Chunks of Bytecode memory-h
#ifndef clox_memory_h
#define clox_memory_h

#include "common.h"
//> Strings memory-include-object
#include "object.h"
//< Strings memory-include-object

//> Strings allocate
#define ALLOCATE(type, count) \
    (type*)reallocate(NULL, 0, sizeof(type) * (count))
//> free

#define FREE(type, pointer) reallocate(pointer, sizeof(type), 0)
//< free

//< Strings allocate
// Ariadne fix 15: a function instead of the GROW_CAPACITY macro, so
// doubling never overflows int: past 2^30 elements it exits 1, like a
// failed realloc.
int growCapacity(int capacity);
//> grow-array

#define GROW_ARRAY(type, pointer, oldCount, newCount) \
    (type*)reallocate(pointer, sizeof(type) * (oldCount), \
        sizeof(type) * (newCount))
//> free-array

#define FREE_ARRAY(type, pointer, oldCount) \
    reallocate(pointer, sizeof(type) * (oldCount), 0)
//< free-array

void* reallocate(void* pointer, size_t oldSize, size_t newSize);
//< grow-array
// Ariadne fix 7: no garbage collector (markObject, markValue,
// collectGarbage removed).
//> Strings free-objects-h
void freeObjects(void);
//< Strings free-objects-h

#endif
