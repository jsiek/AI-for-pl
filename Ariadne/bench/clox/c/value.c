//> Chunks of Bytecode value-c
#include <stdio.h>
//> Strings value-include-string
#include <string.h>
//< Strings value-include-string

//> Strings value-include-object
#include "object.h"
//< Strings value-include-object
#include "memory.h"
#include "value.h"

// Ariadne fix 5: every field set, so copyValue reads no uninitialized
// field.
void setValue(Value* dst, ValueType type, bool boolean, double number,
              Obj* obj) {
  dst->type = type;
  dst->boolean = boolean;
  dst->number = number;
  dst->obj = obj;
}

// Ariadne fix 5: a struct assignment, field by field.
void copyValue(Value* dst, const Value* src) {
  dst->type = src->type;
  dst->boolean = src->boolean;
  dst->number = src->number;
  dst->obj = src->obj;
}

void initValueArray(ValueArray* array) {
  array->values = NULL;
  array->capacity = 0;
  array->count = 0;
}
//> write-value-array
void writeValueArray(ValueArray* array, const Value* value) {
  if (array->capacity < array->count + 1) {
    int oldCapacity = array->capacity;
    array->capacity = GROW_CAPACITY(oldCapacity);
    array->values = GROW_ARRAY(Value, array->values,
                               oldCapacity, array->capacity);
  }

  copyValue(&array->values[array->count], value);
  array->count++;
}
//< write-value-array
//> free-value-array
void freeValueArray(ValueArray* array) {
  FREE_ARRAY(Value, array->values, array->capacity);
  initValueArray(array);
}
//< free-value-array
// Ariadne fix 6: n in decimal, as fprintf(file, "%d", n).
void printInt(FILE* file, int n) {
  char buf[12];
  int i = 11;
  unsigned int u = n < 0 ? 0u - (unsigned int)n : (unsigned int)n;
  buf[i] = '\0';
  do {
    i--;
    buf[i] = (char)('0' + u % 10);
    u = u / 10;
  } while (u != 0);
  if (n < 0) {
    i--;
    buf[i] = '-';
  }
  fputs(buf + i, file);
}
//> print-value
void printValue(const Value* value) {
/* Chunks of Bytecode print-value < Types of Values print-number-value
  printf("%g", value);
*/
/* Types of Values print-number-value < Types of Values print-value
 printf("%g", AS_NUMBER(value));
 */
//> Types of Values print-value
  // Ariadne fix 6: fputs and the trusted fmt_number, not printf.
  switch (value->type) {
    case VAL_BOOL:
      fputs(AS_BOOL(*value) ? "true" : "false", stdout);
      break;
    case VAL_NIL: fputs("nil", stdout); break;
    case VAL_NUMBER: {
      char buf[32];
      fmt_number(buf, sizeof(buf), AS_NUMBER(*value));
      fputs(buf, stdout);
      break;
    }
//> Strings call-print-object
    case VAL_OBJ: printObject(value); break;
//< Strings call-print-object
    default: break; // Ariadne fix 3: no type is unmatched.
  }
//< Types of Values print-value
}
//< print-value
//> Types of Values values-equal
bool valuesEqual(const Value* a, const Value* b) {
  if (a->type != b->type) return false;
  switch (a->type) {
    case VAL_BOOL:   return AS_BOOL(*a) == AS_BOOL(*b);
    case VAL_NIL:    return true;
    case VAL_NUMBER: return AS_NUMBER(*a) == AS_NUMBER(*b);
/* Strings strings-equal < Hash Tables equal
    case VAL_OBJ: {
      ObjString* aString = AS_STRING(a);
      ObjString* bString = AS_STRING(b);
      return aString->length == bString->length &&
          memcmp(aString->chars, bString->chars,
                 aString->length) == 0;
    }
 */
//> Hash Tables equal
    case VAL_OBJ:    return AS_OBJ(*a) == AS_OBJ(*b);
//< Hash Tables equal
    default:         return false; // Unreachable.
  }
}
//< Types of Values values-equal
