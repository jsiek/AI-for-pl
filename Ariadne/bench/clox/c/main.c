//> Chunks of Bytecode main-c
//> Scanning on Demand main-includes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

//< Scanning on Demand main-includes
#include "common.h"
//> main-include-chunk
#include "chunk.h"
//< main-include-chunk
//> A Virtual Machine main-include-vm
#include "vm.h"
//< A Virtual Machine main-include-vm
//> Scanning on Demand repl

static void repl(void) {
  char line[1024];
  for (;;) {
    fputs("> ", stdout); // Ariadne fix 6: fputs, not printf.

    if (!fgets(line, sizeof(line), stdin)) {
      fputs("\n", stdout);
      break;
    }

    interpret(line);
  }
}
//< Scanning on Demand repl
//> Scanning on Demand read-file
// Ariadne fix 6: the message, path and suffix with fputs, not fprintf.
static void fileError(const char* message, const char* path) {
  fputs(message, stderr);
  fputs(path, stderr);
  fputs("\".\n", stderr);
  exit(74);
}

static char* readFile(const char* path) {
  FILE* file = fopen(path, "rb");
//> no-file
  if (file == NULL) {
    fileError("Could not open file \"", path);
  }
//< no-file

  // Ariadne fix 2 (bug C2): no fseek/ftell/rewind.  Read until fread
  // returns less than asked for (end of file, or a read error, which
  // stdio cannot tell apart without ferror), doubling the buffer with
  // realloc; pipes work.
  size_t capacity = 1024;
  size_t size = 0;
  char* buffer = (char*)realloc(NULL, capacity);
//> no-buffer
  if (buffer == NULL) {
    fileError("Not enough memory to read \"", path);
  }

//< no-buffer
  for (;;) {
    size_t room = capacity - 1 - size;
    size_t bytesRead = fread(buffer + size, sizeof(char), room, file);
    size += bytesRead;
    if (bytesRead < room) break;

    char* grown = NULL;
    // Ariadne fix 15: at most 2^30 bytes, so int counts in the
    // scanner and compiler (line numbers, lengths) cannot overflow.
    if (capacity <= (1 << 29)) {
      grown = (char*)realloc(buffer, capacity * 2);
    }
    if (grown == NULL) {
      free(buffer);
      fileError("Not enough memory to read \"", path);
    }
    buffer = grown;
    capacity *= 2;
  }
  buffer[size] = '\0';

  fclose(file);
  return buffer;
}
//< Scanning on Demand read-file
//> Scanning on Demand run-file
static void runFile(const char* path) {
  char* source = readFile(path);
  InterpretResult result = interpret(source);
  free(source); // [owner]

  if (result == INTERPRET_COMPILE_ERROR) exit(65);
  if (result == INTERPRET_RUNTIME_ERROR) exit(70);
}
//< Scanning on Demand run-file

int main(int argc, const char* argv[]) {
//> A Virtual Machine main-init-vm
  initVM();

//< A Virtual Machine main-init-vm
/* Chunks of Bytecode main-chunk < Scanning on Demand args
  Chunk chunk;
  initChunk(&chunk);
*/
/* Chunks of Bytecode main-constant < Scanning on Demand args

  int constant = addConstant(&chunk, 1.2);
*/
/* Chunks of Bytecode main-constant < Chunks of Bytecode main-chunk-line
  writeChunk(&chunk, OP_CONSTANT);
  writeChunk(&chunk, constant);

*/
/* Chunks of Bytecode main-chunk-line < Scanning on Demand args
  writeChunk(&chunk, OP_CONSTANT, 123);
  writeChunk(&chunk, constant, 123);
*/
/* A Virtual Machine main-chunk < Scanning on Demand args

  constant = addConstant(&chunk, 3.4);
  writeChunk(&chunk, OP_CONSTANT, 123);
  writeChunk(&chunk, constant, 123);

  writeChunk(&chunk, OP_ADD, 123);

  constant = addConstant(&chunk, 5.6);
  writeChunk(&chunk, OP_CONSTANT, 123);
  writeChunk(&chunk, constant, 123);

  writeChunk(&chunk, OP_DIVIDE, 123);
*/
/* A Virtual Machine main-negate < Scanning on Demand args
  writeChunk(&chunk, OP_NEGATE, 123);
*/
/* Chunks of Bytecode main-chunk < Chunks of Bytecode main-chunk-line
  writeChunk(&chunk, OP_RETURN);
*/
/* Chunks of Bytecode main-chunk-line < Scanning on Demand args

  writeChunk(&chunk, OP_RETURN, 123);
*/
/* Chunks of Bytecode main-disassemble-chunk < Scanning on Demand args

  disassembleChunk(&chunk, "test chunk");
*/
/* A Virtual Machine main-interpret < Scanning on Demand args
  interpret(&chunk);
*/
//> Scanning on Demand args
  if (argc == 1) {
    repl();
  } else if (argc == 2) {
    runFile(argv[1]);
  } else {
    fputs("Usage: clox [path]\n", stderr); // Ariadne fix 6
    exit(64);
  }
  
  freeVM();
//< Scanning on Demand args
/* A Virtual Machine main-free-vm < Scanning on Demand args
  freeVM();
*/
/* Chunks of Bytecode main-chunk < Scanning on Demand args
  freeChunk(&chunk);
*/
  return 0;
}
