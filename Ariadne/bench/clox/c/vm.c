//> A Virtual Machine vm-c
//> vm-include-stdio
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
//> Strings vm-include-string
#include <string.h>
//< Strings vm-include-string
//> Calls and Functions vm-include-time
#include <time.h>
//< Calls and Functions vm-include-time

//< vm-include-stdio
#include "common.h"
//> Scanning on Demand vm-include-compiler
#include "compiler.h"
//< Scanning on Demand vm-include-compiler
//> Strings vm-include-object-memory
#include "object.h"
#include "memory.h"
//< Strings vm-include-object-memory
#include "vm.h"

VM vm; // [one]
//> Calls and Functions clock-native
static void clockNative(int argCount, Value* args, Value* result) {
  // Ariadne fix 12: the trusted clock_seconds() is
  // (double)clock() / CLOCKS_PER_SEC (VST has no long-to-double cast).
  NUMBER_VAL(result, clock_seconds()); // Ariadne fix 5
}
//< Calls and Functions clock-native
//> reset-stack
static void resetStack(void) {
  vm.stackTop = vm.stack;
//> Calls and Functions reset-frame-count
  vm.frameCount = 0;
//< Calls and Functions reset-frame-count
//> Closures init-open-upvalues
  vm.openUpvalues = NULL;
//< Closures init-open-upvalues
}
//< reset-stack
//> Types of Values runtime-error
// Ariadne fix 6: no variadic runtimeError.  runtimeError, nameError and
// arityError write the message with fputs and printInt; errorTrace ends
// its line and writes the stack trace.
static void errorTrace(void) {
  fputs("\n", stderr);
//> Calls and Functions runtime-error-stack
  for (int i = vm.frameCount - 1; i >= 0; i--) {
    CallFrame* frame = &vm.frames[i];
//> Closures runtime-error-function
    ObjFunction* function = frame->closure->function;
//< Closures runtime-error-function
    int instruction = frame->ip - 1; // Ariadne fix 14
    fputs("[line ", stderr); // [minus]
    // Ariadne fix 3: a line only for an instruction of the chunk.
    printInt(stderr, instruction >= 0 && instruction < function->chunk.count
                     ? function->chunk.lines[instruction] : 0);
    fputs("] in ", stderr);
    if (function->name == NULL) {
      fputs("script\n", stderr);
    } else {
      fputs(function->name->chars, stderr);
      fputs("()\n", stderr);
    }
  }

//< Calls and Functions runtime-error-stack
  resetStack();
}

static void runtimeError(const char* message) {
  fputs(message, stderr);
  errorTrace();
}

// "Undefined variable 'name'." and "Undefined property 'name'.".
static void nameError(const char* message, ObjString* name) {
  fputs(message, stderr);
  fputs(name->chars, stderr);
  fputs("'.", stderr);
  errorTrace();
}

static void arityError(int arity, int argCount) {
  fputs("Expected ", stderr);
  printInt(stderr, arity);
  fputs(" arguments but got ", stderr);
  printInt(stderr, argCount);
  fputs(".", stderr);
  errorTrace();
}
//< Types of Values runtime-error
//> Calls and Functions define-native
static void defineNative(const char* name, NativeFn function) {
  Value value; // Ariadne fix 5
  OBJ_VAL(&value, copyString(name, (int)strlen(name)));
  push(&value);
  OBJ_VAL(&value, newNative(function));
  push(&value);
  tableSet(&vm.globals, AS_STRING(vm.stack[0]), &vm.stack[1]);
  pop();
  pop();
}
//< Calls and Functions define-native

void initVM(void) {
//> call-reset-stack
  resetStack();
//< call-reset-stack
//> Strings init-objects-root
  vm.objects = NULL;
//< Strings init-objects-root
  // Ariadne fix 7: no collector fields.
//> Global Variables init-globals

  initTable(&vm.globals);
//< Global Variables init-globals
//> Hash Tables init-strings
  initTable(&vm.strings);
//< Hash Tables init-strings
//> Methods and Initializers init-init-string

//> null-init-string
  vm.initString = NULL;
//< null-init-string
  vm.initString = copyString("init", 4);
//< Methods and Initializers init-init-string
//> Calls and Functions define-native-clock

  defineNative("clock", clockNative);
//< Calls and Functions define-native-clock
}

void freeVM(void) {
//> Global Variables free-globals
  freeTable(&vm.globals);
//< Global Variables free-globals
//> Hash Tables free-strings
  freeTable(&vm.strings);
//< Hash Tables free-strings
//> Methods and Initializers clear-init-string
  vm.initString = NULL;
//< Methods and Initializers clear-init-string
//> Strings call-free-objects
  freeObjects();
//< Strings call-free-objects
}
//> push
// Ariadne fix 5 (push, pop, peek): Values by pointer.
void push(const Value* value) {
  // Ariadne fix 1 (bug C1): the stack is bounded.
  if (vm.stackTop == vm.stack + STACK_MAX) {
    runtimeError("Stack overflow.");
    exit(70);
  }
  copyValue(vm.stackTop, value);
  vm.stackTop++;
}
//< push
//> pop
Value* pop(void) {
  vm.stackTop--;
  return vm.stackTop;
}
//< pop
//> Types of Values peek
static Value* peek(int distance) {
  return vm.stackTop - 1 - distance;
}
//< Types of Values peek
/* Calls and Functions call < Closures call-signature
static bool call(ObjFunction* function, int argCount) {
*/
//> Calls and Functions call
//> Closures call-signature
static bool call(ObjClosure* closure, int argCount) {
//< Closures call-signature
/* Calls and Functions check-arity < Closures check-arity
  if (argCount != function->arity) {
    runtimeError("Expected %d arguments but got %d.",
        function->arity, argCount);
*/
//> Closures check-arity
  if (argCount != closure->function->arity) {
    arityError(closure->function->arity, argCount); // Ariadne fix 6
//< Closures check-arity
//> check-arity
    return false;
  }

//< check-arity
//> check-overflow
  if (vm.frameCount == FRAMES_MAX) {
    runtimeError("Stack overflow.");
    return false;
  }

//< check-overflow
  CallFrame* frame = &vm.frames[vm.frameCount++];
/* Calls and Functions call < Closures call-init-closure
  frame->function = function;
  frame->ip = function->chunk.code;
*/
//> Closures call-init-closure
  frame->closure = closure;
  frame->ip = 0; // Ariadne fix 14
//< Closures call-init-closure
  frame->slots = vm.stackTop - argCount - 1;
  return true;
}
//< Calls and Functions call
//> Calls and Functions call-value
// Ariadne fix 5: callee by pointer (it may be the stack slot that
// OBJ_BOUND_METHOD and OBJ_CLASS overwrite, after reading it).
static bool callValue(const Value* callee, int argCount) {
  if (IS_OBJ(*callee)) {
    switch (OBJ_TYPE(*callee)) {
//> Methods and Initializers call-bound-method
      case OBJ_BOUND_METHOD: {
        ObjBoundMethod* bound = AS_BOUND_METHOD(*callee);
//> store-receiver
        copyValue(&vm.stackTop[-argCount - 1], &bound->receiver);
//< store-receiver
        return call(bound->method, argCount);
      }
//< Methods and Initializers call-bound-method
//> Classes and Instances call-class
      case OBJ_CLASS: {
        ObjClass* klass = AS_CLASS(*callee);
        OBJ_VAL(&vm.stackTop[-argCount - 1], newInstance(klass));
//> Methods and Initializers call-init
        Value initializer;
        if (tableGet(&klass->methods, vm.initString,
                     &initializer)) {
          return call(AS_CLOSURE(initializer), argCount);
//> no-init-arity-error
        } else if (argCount != 0) {
          arityError(0, argCount); // Ariadne fix 6
          return false;
//< no-init-arity-error
        }
//< Methods and Initializers call-init
        return true;
      }
//< Classes and Instances call-class
//> Closures call-value-closure
      case OBJ_CLOSURE:
        return call(AS_CLOSURE(*callee), argCount);
//< Closures call-value-closure
//> call-native
      case OBJ_NATIVE: {
        NativeFn native = AS_NATIVE(*callee);
        Value result;
        native(argCount, vm.stackTop - argCount, &result);
        vm.stackTop -= argCount + 1;
        push(&result);
        return true;
      }
//< call-native
      default:
        break; // Non-callable object type.
    }
  }
  runtimeError("Can only call functions and classes.");
  return false;
}
//< Calls and Functions call-value
//> Methods and Initializers invoke-from-class
static bool invokeFromClass(ObjClass* klass, ObjString* name,
                            int argCount) {
  Value method;
  if (!tableGet(&klass->methods, name, &method)) {
    nameError("Undefined property '", name); // Ariadne fix 6
    return false;
  }
  return call(AS_CLOSURE(method), argCount);
}
//< Methods and Initializers invoke-from-class
//> Methods and Initializers invoke
static bool invoke(ObjString* name, int argCount) {
  Value* receiver = peek(argCount); // Ariadne fix 5
//> invoke-check-type

  if (!IS_INSTANCE(*receiver)) {
    runtimeError("Only instances have methods.");
    return false;
  }

//< invoke-check-type
  ObjInstance* instance = AS_INSTANCE(*receiver);
//> invoke-field

  Value value;
  if (tableGet(&instance->fields, name, &value)) {
    copyValue(&vm.stackTop[-argCount - 1], &value);
    return callValue(&value, argCount);
  }

//< invoke-field
  return invokeFromClass(instance->klass, name, argCount);
}
//< Methods and Initializers invoke
//> Methods and Initializers bind-method
static bool bindMethod(ObjClass* klass, ObjString* name) {
  Value method;
  if (!tableGet(&klass->methods, name, &method)) {
    nameError("Undefined property '", name); // Ariadne fix 6
    return false;
  }

  ObjBoundMethod* bound = newBoundMethod(peek(0),
                                         AS_CLOSURE(method));
  pop();
  OBJ_VAL(&method, bound); // Ariadne fix 5
  push(&method);
  return true;
}
//< Methods and Initializers bind-method
//> Closures capture-upvalue
static ObjUpvalue* captureUpvalue(Value* local) {
//> look-for-existing-upvalue
  ObjUpvalue* prevUpvalue = NULL;
  ObjUpvalue* upvalue = vm.openUpvalues;
  while (upvalue != NULL && upvalue->location > local) {
    prevUpvalue = upvalue;
    upvalue = upvalue->next;
  }

  if (upvalue != NULL && upvalue->location == local) {
    return upvalue;
  }

//< look-for-existing-upvalue
  ObjUpvalue* createdUpvalue = newUpvalue(local);
//> insert-upvalue-in-list
  createdUpvalue->next = upvalue;

  if (prevUpvalue == NULL) {
    vm.openUpvalues = createdUpvalue;
  } else {
    prevUpvalue->next = createdUpvalue;
  }

//< insert-upvalue-in-list
  return createdUpvalue;
}
//< Closures capture-upvalue
//> Closures close-upvalues
static void closeUpvalues(Value* last) {
  while (vm.openUpvalues != NULL &&
         vm.openUpvalues->location >= last) {
    ObjUpvalue* upvalue = vm.openUpvalues;
    copyValue(&upvalue->closed, upvalue->location); // Ariadne fix 5
    upvalue->location = &upvalue->closed;
    vm.openUpvalues = upvalue->next;
  }
}
//< Closures close-upvalues
//> Methods and Initializers define-method
static void defineMethod(ObjString* name) {
  Value* method = peek(0); // Ariadne fix 5
  ObjClass* klass = AS_CLASS(*peek(1));
  tableSet(&klass->methods, name, method);
  pop();
}
//< Methods and Initializers define-method
//> Types of Values is-falsey
static bool isFalsey(const Value* value) { // Ariadne fix 5
  return IS_NIL(*value) || (IS_BOOL(*value) && !AS_BOOL(*value));
}
//< Types of Values is-falsey
//> Strings concatenate
// Ariadne fix 15 (bug C3): concatenate reports "String too long." and
// returns false, instead of overflowing int, if the result would have
// INT_MAX characters or more.
static bool concatenate(void) {
/* Strings concatenate < Garbage Collection concatenate-peek
  ObjString* b = AS_STRING(pop());
  ObjString* a = AS_STRING(pop());
*/
//> Garbage Collection concatenate-peek
  ObjString* b = AS_STRING(*peek(0)); // Ariadne fix 5
  ObjString* a = AS_STRING(*peek(1));
//< Garbage Collection concatenate-peek

  if (a->length > INT_MAX - 1 - b->length) {
    runtimeError("String too long.");
    return false;
  }
  int length = a->length + b->length;
  char* chars = ALLOCATE(char, length + 1);
  memcpy(chars, a->chars, a->length);
  memcpy(chars + a->length, b->chars, b->length);
  chars[length] = '\0';

  ObjString* result = takeString(chars, length);
//> Garbage Collection concatenate-pop
  pop();
  pop();
//< Garbage Collection concatenate-pop
  Value value;
  OBJ_VAL(&value, result);
  push(&value);
  return true;
}
//< Strings concatenate
//> run
// Ariadne fix 3: the VM checks the bytecode wherever it reads an operand
// or relies on the compiler.  One checked reader per kind of operand;
// in run, CHECK reports "Invalid bytecode." and returns
// INTERPRET_RUNTIME_ERROR if a check fails, which no compiled program
// makes happen.

// The next byte of the frame's code, if ip is still within it.
// Ariadne fix 14: ip is an index (0 <= ip), so the check needs no
// pointer arithmetic.
static bool readByte(CallFrame* frame, uint8_t* byte) {
  Chunk* chunk = &frame->closure->function->chunk;
  if (frame->ip >= chunk->count) return false;
  *byte = chunk->code[frame->ip];
  frame->ip++;
  return true;
}

static bool readShort(CallFrame* frame, uint16_t* value) {
  uint8_t high;
  uint8_t low;
  if (!readByte(frame, &high) || !readByte(frame, &low)) return false;
  *value = (uint16_t)((high << 8) | low);
  return true;
}

// A constant of the frame's chunk: its index is below the count.
static bool readConstant(CallFrame* frame, Value** constant) {
  ValueArray* constants = &frame->closure->function->chunk.constants;
  uint8_t index;
  if (!readByte(frame, &index) || index >= constants->count) return false;
  *constant = &constants->values[index];
  return true;
}

// A name: a constant that is a string.
static bool readString(CallFrame* frame, ObjString** name) {
  Value* constant;
  if (!readConstant(frame, &constant) || !IS_STRING(*constant)) {
    return false;
  }
  *name = AS_STRING(*constant);
  return true;
}

// An upvalue of the frame's closure: an index below its count, and set.
static bool readUpvalue(CallFrame* frame, ObjUpvalue** upvalue) {
  uint8_t slot;
  if (!readByte(frame, &slot) || slot >= frame->closure->upvalueCount ||
      frame->closure->upvalues[slot] == NULL) {
    return false;
  }
  *upvalue = frame->closure->upvalues[slot];
  return true;
}

// ip moved offset bytes forward (or back), if it stays within the code.
static bool jump(CallFrame* frame, uint16_t offset, bool forward) {
  Chunk* chunk = &frame->closure->function->chunk;
  int at = frame->ip; // Ariadne fix 14
  if (forward ? offset > chunk->count - at : offset > at) return false;
  if (forward) {
    frame->ip += offset;
  } else {
    frame->ip -= offset;
  }
  return true;
}

static InterpretResult run(void) {
//> Calls and Functions run
  CallFrame* frame = &vm.frames[vm.frameCount - 1];
  Value value; // Ariadne fix 5: the value an instruction builds.

#define CHECK(ok) \
    do { \
      if (!(ok)) { \
        runtimeError("Invalid bytecode."); \
        return INTERPRET_RUNTIME_ERROR; \
      } \
    } while (false)
// The frame has n values on the stack (its slot 0 included).
#define NEED(n) CHECK(vm.stackTop - frame->slots >= (n))
#define READ_BYTE(byte) CHECK(readByte(frame, &(byte)))
#define READ_SHORT(offset) CHECK(readShort(frame, &(offset)))
#define READ_CONSTANT(constant) CHECK(readConstant(frame, &(constant)))
#define READ_STRING(name) CHECK(readString(frame, &(name)))

//< Calls and Functions run
//> Types of Values binary-op
#define BINARY_OP(valueType, op) \
    do { \
      NEED(2); \
      if (!IS_NUMBER(*peek(0)) || !IS_NUMBER(*peek(1))) { \
        runtimeError("Operands must be numbers."); \
        return INTERPRET_RUNTIME_ERROR; \
      } \
      double b = AS_NUMBER(*pop()); \
      double a = AS_NUMBER(*pop()); \
      valueType(&value, a op b); \
      push(&value); \
    } while (false)
//< Types of Values binary-op

  for (;;) {
    uint8_t instruction;
    READ_BYTE(instruction);
    switch (instruction) {
//> op-constant
      case OP_CONSTANT: {
        Value* constant;
        READ_CONSTANT(constant);
        push(constant);
        break;
      }
//< op-constant
//> Types of Values interpret-literals
      case OP_NIL: NIL_VAL(&value); push(&value); break;
      case OP_TRUE: BOOL_VAL(&value, true); push(&value); break;
      case OP_FALSE: BOOL_VAL(&value, false); push(&value); break;
//< Types of Values interpret-literals
//> Global Variables interpret-pop
      case OP_POP: NEED(1); pop(); break;
//< Global Variables interpret-pop
//> Local Variables interpret-get-local
      case OP_GET_LOCAL: {
        uint8_t slot;
        READ_BYTE(slot);
        NEED(slot + 1);
        push(&frame->slots[slot]);
        break;
      }
//< Local Variables interpret-get-local
//> Local Variables interpret-set-local
      case OP_SET_LOCAL: {
        uint8_t slot;
        READ_BYTE(slot);
        NEED(slot + 1);
        copyValue(&frame->slots[slot], peek(0));
        break;
      }
//< Local Variables interpret-set-local
//> Global Variables interpret-get-global
      case OP_GET_GLOBAL: {
        ObjString* name;
        READ_STRING(name);
        if (!tableGet(&vm.globals, name, &value)) {
          nameError("Undefined variable '", name);
          return INTERPRET_RUNTIME_ERROR;
        }
        push(&value);
        break;
      }
//< Global Variables interpret-get-global
//> Global Variables interpret-define-global
      case OP_DEFINE_GLOBAL: {
        ObjString* name;
        READ_STRING(name);
        NEED(1);
        tableSet(&vm.globals, name, peek(0));
        pop();
        break;
      }
//< Global Variables interpret-define-global
//> Global Variables interpret-set-global
      case OP_SET_GLOBAL: {
        ObjString* name;
        READ_STRING(name);
        NEED(1);
        if (tableSet(&vm.globals, name, peek(0))) {
          tableDelete(&vm.globals, name); // [delete]
          nameError("Undefined variable '", name);
          return INTERPRET_RUNTIME_ERROR;
        }
        break;
      }
//< Global Variables interpret-set-global
//> Closures interpret-get-upvalue
      case OP_GET_UPVALUE: {
        ObjUpvalue* upvalue;
        CHECK(readUpvalue(frame, &upvalue));
        push(upvalue->location);
        break;
      }
//< Closures interpret-get-upvalue
//> Closures interpret-set-upvalue
      case OP_SET_UPVALUE: {
        ObjUpvalue* upvalue;
        CHECK(readUpvalue(frame, &upvalue));
        NEED(1);
        copyValue(upvalue->location, peek(0));
        break;
      }
//< Closures interpret-set-upvalue
//> Classes and Instances interpret-get-property
      case OP_GET_PROPERTY: {
        NEED(1);
//> get-not-instance
        if (!IS_INSTANCE(*peek(0))) {
          runtimeError("Only instances have properties.");
          return INTERPRET_RUNTIME_ERROR;
        }

//< get-not-instance
        ObjInstance* instance = AS_INSTANCE(*peek(0));
        ObjString* name;
        READ_STRING(name);

        if (tableGet(&instance->fields, name, &value)) {
          pop(); // Instance.
          push(&value);
          break;
        }
//> Methods and Initializers get-method
        if (!bindMethod(instance->klass, name)) {
          return INTERPRET_RUNTIME_ERROR;
        }
        break;
//< Methods and Initializers get-method
      }
//< Classes and Instances interpret-get-property
//> Classes and Instances interpret-set-property
      case OP_SET_PROPERTY: {
        NEED(2);
//> set-not-instance
        if (!IS_INSTANCE(*peek(1))) {
          runtimeError("Only instances have fields.");
          return INTERPRET_RUNTIME_ERROR;
        }

//< set-not-instance
        ObjInstance* instance = AS_INSTANCE(*peek(1));
        ObjString* name;
        READ_STRING(name);
        tableSet(&instance->fields, name, peek(0));
        copyValue(&value, pop());
        pop();
        push(&value);
        break;
      }
//< Classes and Instances interpret-set-property
//> Superclasses interpret-get-super
      case OP_GET_SUPER: {
        ObjString* name;
        READ_STRING(name);
        NEED(2);
        CHECK(IS_CLASS(*peek(0)));
        ObjClass* superclass = AS_CLASS(*pop());

        if (!bindMethod(superclass, name)) {
          return INTERPRET_RUNTIME_ERROR;
        }
        break;
      }
//< Superclasses interpret-get-super
//> Types of Values interpret-equal
      case OP_EQUAL: {
        NEED(2);
        Value* b = pop();
        Value* a = pop();
        BOOL_VAL(&value, valuesEqual(a, b));
        push(&value);
        break;
      }
//< Types of Values interpret-equal
//> Types of Values interpret-comparison
      case OP_GREATER:  BINARY_OP(BOOL_VAL, >); break;
      case OP_LESS:     BINARY_OP(BOOL_VAL, <); break;
//< Types of Values interpret-comparison
//> Strings add-strings
      case OP_ADD: {
        NEED(2);
        if (IS_STRING(*peek(0)) && IS_STRING(*peek(1))) {
          if (!concatenate()) return INTERPRET_RUNTIME_ERROR;
        } else if (IS_NUMBER(*peek(0)) && IS_NUMBER(*peek(1))) {
          double b = AS_NUMBER(*pop());
          double a = AS_NUMBER(*pop());
          NUMBER_VAL(&value, a + b);
          push(&value);
        } else {
          runtimeError(
              "Operands must be two numbers or two strings.");
          return INTERPRET_RUNTIME_ERROR;
        }
        break;
      }
//< Strings add-strings
//> Types of Values op-arithmetic
      case OP_SUBTRACT: BINARY_OP(NUMBER_VAL, -); break;
      case OP_MULTIPLY: BINARY_OP(NUMBER_VAL, *); break;
      case OP_DIVIDE:   BINARY_OP(NUMBER_VAL, /); break;
//< Types of Values op-arithmetic
//> Types of Values op-not
      case OP_NOT:
        NEED(1);
        BOOL_VAL(&value, isFalsey(pop()));
        push(&value);
        break;
//< Types of Values op-not
//> Types of Values op-negate
      case OP_NEGATE:
        NEED(1);
        if (!IS_NUMBER(*peek(0))) {
          runtimeError("Operand must be a number.");
          return INTERPRET_RUNTIME_ERROR;
        }
        NUMBER_VAL(&value, -AS_NUMBER(*pop()));
        push(&value);
        break;
//< Types of Values op-negate
//> Global Variables interpret-print
      case OP_PRINT: {
        NEED(1);
        printValue(pop());
        fputs("\n", stdout); // Ariadne fix 6
        break;
      }
//< Global Variables interpret-print
//> Jumping Back and Forth op-jump
      case OP_JUMP: {
        uint16_t offset;
        READ_SHORT(offset);
        CHECK(jump(frame, offset, true));
        break;
      }
//< Jumping Back and Forth op-jump
//> Jumping Back and Forth op-jump-if-false
      case OP_JUMP_IF_FALSE: {
        uint16_t offset;
        READ_SHORT(offset);
        NEED(1);
        if (isFalsey(peek(0))) CHECK(jump(frame, offset, true));
        break;
      }
//< Jumping Back and Forth op-jump-if-false
//> Jumping Back and Forth op-loop
      case OP_LOOP: {
        uint16_t offset;
        READ_SHORT(offset);
        CHECK(jump(frame, offset, false));
        break;
      }
//< Jumping Back and Forth op-loop
//> Calls and Functions interpret-call
      case OP_CALL: {
        uint8_t argCount;
        READ_BYTE(argCount);
        NEED(argCount + 1);
        if (!callValue(peek(argCount), argCount)) {
          return INTERPRET_RUNTIME_ERROR;
        }
//> update-frame-after-call
        frame = &vm.frames[vm.frameCount - 1];
//< update-frame-after-call
        break;
      }
//< Calls and Functions interpret-call
//> Methods and Initializers interpret-invoke
      case OP_INVOKE: {
        ObjString* method;
        READ_STRING(method);
        uint8_t argCount;
        READ_BYTE(argCount);
        NEED(argCount + 1);
        if (!invoke(method, argCount)) {
          return INTERPRET_RUNTIME_ERROR;
        }
        frame = &vm.frames[vm.frameCount - 1];
        break;
      }
//< Methods and Initializers interpret-invoke
//> Superclasses interpret-super-invoke
      case OP_SUPER_INVOKE: {
        ObjString* method;
        READ_STRING(method);
        uint8_t argCount;
        READ_BYTE(argCount);
        NEED(argCount + 2);
        CHECK(IS_CLASS(*peek(0)));
        ObjClass* superclass = AS_CLASS(*pop());
        if (!invokeFromClass(superclass, method, argCount)) {
          return INTERPRET_RUNTIME_ERROR;
        }
        frame = &vm.frames[vm.frameCount - 1];
        break;
      }
//< Superclasses interpret-super-invoke
//> Closures interpret-closure
      case OP_CLOSURE: {
        Value* constant;
        READ_CONSTANT(constant);
        CHECK(IS_FUNCTION(*constant));
        ObjFunction* function = AS_FUNCTION(*constant);
        ObjClosure* closure = newClosure(function);
        OBJ_VAL(&value, closure);
        push(&value);
//> interpret-capture-upvalues
        for (int i = 0; i < closure->upvalueCount; i++) {
          uint8_t isLocal;
          uint8_t index;
          READ_BYTE(isLocal);
          READ_BYTE(index);
          if (isLocal) {
            NEED(index + 1);
            closure->upvalues[i] =
                captureUpvalue(frame->slots + index);
          } else {
            CHECK(index < frame->closure->upvalueCount);
            closure->upvalues[i] = frame->closure->upvalues[index];
          }
        }
//< interpret-capture-upvalues
        break;
      }
//< Closures interpret-closure
//> Closures interpret-close-upvalue
      case OP_CLOSE_UPVALUE:
        NEED(1);
        closeUpvalues(vm.stackTop - 1);
        pop();
        break;
//< Closures interpret-close-upvalue
      case OP_RETURN: {
//> Calls and Functions interpret-return
        NEED(2); // The result and slot 0.
        copyValue(&value, pop());
//> Closures return-close-upvalues
        closeUpvalues(frame->slots);
//< Closures return-close-upvalues
        vm.frameCount--;
        if (vm.frameCount == 0) {
          pop();
          return INTERPRET_OK;
        }

        vm.stackTop = frame->slots;
        push(&value);
        frame = &vm.frames[vm.frameCount - 1];
        break;
//< Calls and Functions interpret-return
      }
//> Classes and Instances interpret-class
      case OP_CLASS: {
        ObjString* name;
        READ_STRING(name);
        OBJ_VAL(&value, newClass(name));
        push(&value);
        break;
      }
//< Classes and Instances interpret-class
//> Superclasses interpret-inherit
      case OP_INHERIT: {
        NEED(2);
        Value* superclass = peek(1);
//> inherit-non-class
        if (!IS_CLASS(*superclass)) {
          runtimeError("Superclass must be a class.");
          return INTERPRET_RUNTIME_ERROR;
        }

//< inherit-non-class
        CHECK(IS_CLASS(*peek(0)));
        ObjClass* subclass = AS_CLASS(*peek(0));
        // Ariadne fix 16: tableAddAll of a table into itself may free the
        // entries it is reading; the compiler rejects `class A < A`.
        CHECK(AS_CLASS(*superclass) != subclass);
        tableAddAll(&AS_CLASS(*superclass)->methods,
                    &subclass->methods);
        pop(); // Subclass.
        break;
      }
//< Superclasses interpret-inherit
//> Methods and Initializers interpret-method
      case OP_METHOD: {
        ObjString* name;
        READ_STRING(name);
        NEED(2);
        CHECK(IS_CLOSURE(*peek(0)) && IS_CLASS(*peek(1)));
        defineMethod(name);
        break;
      }
//< Methods and Initializers interpret-method
      default:
        CHECK(false); // Not an opcode.
    }
  }

#undef CHECK
#undef NEED
#undef READ_BYTE
//> Jumping Back and Forth undef-read-short
#undef READ_SHORT
//< Jumping Back and Forth undef-read-short
//> undef-read-constant
#undef READ_CONSTANT
//< undef-read-constant
//> Global Variables undef-read-string
#undef READ_STRING
//< Global Variables undef-read-string
//> undef-binary-op
#undef BINARY_OP
//< undef-binary-op
}
//< run
// Ariadne fix 3: hack() removed (it called run() with no call frame, to
// silence an unused-function warning in the book's scanning chapter).
//> interpret
//> Scanning on Demand vm-interpret-c
InterpretResult interpret(const char* source) {
//> Calls and Functions interpret-stub
  ObjFunction* function = compile(source);
  if (function == NULL) return INTERPRET_COMPILE_ERROR;

  Value value; // Ariadne fix 5
  OBJ_VAL(&value, function);
  push(&value);
//< Calls and Functions interpret-stub
//> Closures interpret
  ObjClosure* closure = newClosure(function);
  pop();
  OBJ_VAL(&value, closure);
  push(&value);
  // Ariadne fix 3: run needs the frame that call pushes.
  if (!call(closure, 0)) return INTERPRET_RUNTIME_ERROR;
//< Closures interpret
//< Scanning on Demand vm-interpret-c
//> Calls and Functions end-interpret
  return run();
//< Calls and Functions end-interpret
}
//< interpret
