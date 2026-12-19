//> Chunks of Bytecode value-h
#ifndef clox_value_h
#define clox_value_h
//> Optimization include-string

#include <stdio.h>
#include <string.h>
//< Optimization include-string

#include "common.h"

//> Strings forward-declare-obj
typedef struct Obj Obj;
//> forward-declare-obj-string
typedef struct ObjString ObjString;
//< forward-declare-obj-string

//< Strings forward-declare-obj
// Ariadne fix 4: no NaN boxing; only the struct representation.
//> Types of Values value-type
typedef enum {
  VAL_BOOL,
  VAL_NIL, // [user-types]
  VAL_NUMBER,
//> Strings val-obj
  VAL_OBJ
//< Strings val-obj
} ValueType;

//< Types of Values value-type
/* Chunks of Bytecode value-h < Types of Values value
typedef double Value;
*/
//> Types of Values value
// Ariadne fix 4: no union (VST's support for unions is weak): one
// field per kind of value, all four always set (by setValue).
typedef struct {
  ValueType type;
  bool boolean;
  double number;
//> Strings union-object
  Obj* obj;
//< Strings union-object
} Value;
//< Types of Values value
//> Types of Values is-macros

#define IS_BOOL(value)    ((value).type == VAL_BOOL)
#define IS_NIL(value)     ((value).type == VAL_NIL)
#define IS_NUMBER(value)  ((value).type == VAL_NUMBER)
//> Strings is-obj
#define IS_OBJ(value)     ((value).type == VAL_OBJ)
//< Strings is-obj
//< Types of Values is-macros
//> Types of Values as-macros

//> Strings as-obj
#define AS_OBJ(value)     ((value).obj)
//< Strings as-obj
#define AS_BOOL(value)    ((value).boolean)
#define AS_NUMBER(value)  ((value).number)
//< Types of Values as-macros
//> Types of Values value-macros

// Ariadne fix 5: no struct compound literal (clightgen copies it with
// __builtin_memcpy_aligned): each macro stores a value into *dst.
#define BOOL_VAL(dst, value)   setValue(dst, VAL_BOOL, value, 0, NULL)
#define NIL_VAL(dst)           setValue(dst, VAL_NIL, false, 0, NULL)
#define NUMBER_VAL(dst, value) setValue(dst, VAL_NUMBER, false, value, NULL)
//> Strings obj-val
#define OBJ_VAL(dst, object) \
    setValue(dst, VAL_OBJ, false, 0, (Obj*)(object))
//< Strings obj-val
//< Types of Values value-macros
//> value-array

typedef struct {
  int capacity;
  int count;
  Value* values;
} ValueArray;
//< value-array
//> array-fns-h

// Ariadne fix 5: Values by pointer; no struct assignment (copyValue
// copies field by field).
void setValue(Value* dst, ValueType type, bool boolean, double number,
              Obj* obj);
void copyValue(Value* dst, const Value* src);
//> Types of Values values-equal-h
bool valuesEqual(const Value* a, const Value* b);
//< Types of Values values-equal-h
void initValueArray(ValueArray* array);
void writeValueArray(ValueArray* array, const Value* value);
void freeValueArray(ValueArray* array);
//< array-fns-h
//> print-value-h
void printValue(const Value* value);
//< print-value-h
// Ariadne fix 6: printf's "%d" and "%g" without a variadic call.
void printInt(FILE* file, int n);
void fmt_number(char* buf, size_t n, double v); // trusted (../trusted.c)
double clock_seconds(void); // trusted (../trusted.c), fix 12

#endif
