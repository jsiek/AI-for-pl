//> Scanning on Demand scanner-c
#include <stdio.h>
#include <string.h>

#include "common.h"
#include "scanner.h"

typedef struct {
  const char* start;
  const char* current;
  int line;
} Scanner;

Scanner scanner;
// Ariadne fix 10 (one translation unit): advance, peek, match, number
// and string are renamed scanAdvance, scanPeek, scanMatch, scanNumber
// and scanString (compiler.c and vm.c have functions with those names).
// Ariadne fix 5: every function that returned a Token stores it into
// *token instead.
void copyToken(Token* dst, const Token* src) {
  dst->type = src->type;
  dst->start = src->start;
  dst->length = src->length;
  dst->line = src->line;
}
//> init-scanner
void initScanner(const char* source) {
  scanner.start = source;
  scanner.current = source;
  scanner.line = 1;
}
//< init-scanner
//> is-alpha
static bool isAlpha(char c) {
  return (c >= 'a' && c <= 'z') ||
         (c >= 'A' && c <= 'Z') ||
          c == '_';
}
//< is-alpha
//> is-digit
static bool isDigit(char c) {
  return c >= '0' && c <= '9';
}
//< is-digit
//> is-at-end
static bool isAtEnd(void) {
  return *scanner.current == '\0';
}
//< is-at-end
//> advance
static char scanAdvance(void) {
  scanner.current++;
  return scanner.current[-1];
}
//< advance
//> peek
static char scanPeek(void) {
  return *scanner.current;
}
//< peek
//> peek-next
static char peekNext(void) {
  if (isAtEnd()) return '\0';
  return scanner.current[1];
}
//< peek-next
//> match
static bool scanMatch(char expected) {
  if (isAtEnd()) return false;
  if (*scanner.current != expected) return false;
  scanner.current++;
  return true;
}
//< match
//> make-token
static void makeToken(Token* token, TokenType type) {
  token->type = type;
  token->start = scanner.start;
  token->length = (int)(scanner.current - scanner.start);
  token->line = scanner.line;
}
//< make-token
//> error-token
static void errorToken(Token* token, const char* message) {
  token->type = TOKEN_ERROR;
  token->start = message;
  token->length = (int)strlen(message);
  token->line = scanner.line;
}
//< error-token
//> skip-whitespace
static void skipWhitespace(void) {
  for (;;) {
    char c = scanPeek();
    switch (c) {
      case ' ':
      case '\r':
      case '\t':
        scanAdvance();
        break;
//> newline
      case '\n':
        scanner.line++;
        scanAdvance();
        break;
//< newline
//> comment
      case '/':
        if (peekNext() == '/') {
          // A comment goes until the end of the line.
          while (scanPeek() != '\n' && !isAtEnd()) scanAdvance();
        } else {
          return;
        }
        break;
//< comment
      default:
        return;
    }
  }
}
//< skip-whitespace
//> check-keyword
static TokenType checkKeyword(int start, int length,
    const char* rest, TokenType type) {
  if (scanner.current - scanner.start == start + length &&
      memcmp(scanner.start + start, rest, length) == 0) {
    return type;
  }

  return TOKEN_IDENTIFIER;
}
//< check-keyword
//> identifier-type
static TokenType identifierType(void) {
//> keywords
  switch (scanner.start[0]) {
    case 'a': return checkKeyword(1, 2, "nd", TOKEN_AND);
    case 'c': return checkKeyword(1, 4, "lass", TOKEN_CLASS);
    case 'e': return checkKeyword(1, 3, "lse", TOKEN_ELSE);
//> keyword-f
    case 'f':
      if (scanner.current - scanner.start > 1) {
        switch (scanner.start[1]) {
          case 'a': return checkKeyword(2, 3, "lse", TOKEN_FALSE);
          case 'o': return checkKeyword(2, 1, "r", TOKEN_FOR);
          case 'u': return checkKeyword(2, 1, "n", TOKEN_FUN);
          default: break; // Ariadne fix 3 (also below): a default.
        }
      }
      break;
//< keyword-f
    case 'i': return checkKeyword(1, 1, "f", TOKEN_IF);
    case 'n': return checkKeyword(1, 2, "il", TOKEN_NIL);
    case 'o': return checkKeyword(1, 1, "r", TOKEN_OR);
    case 'p': return checkKeyword(1, 4, "rint", TOKEN_PRINT);
    case 'r': return checkKeyword(1, 5, "eturn", TOKEN_RETURN);
    case 's': return checkKeyword(1, 4, "uper", TOKEN_SUPER);
//> keyword-t
    case 't':
      if (scanner.current - scanner.start > 1) {
        switch (scanner.start[1]) {
          case 'h': return checkKeyword(2, 2, "is", TOKEN_THIS);
          case 'r': return checkKeyword(2, 2, "ue", TOKEN_TRUE);
          default: break;
        }
      }
      break;
//< keyword-t
    case 'v': return checkKeyword(1, 2, "ar", TOKEN_VAR);
    case 'w': return checkKeyword(1, 4, "hile", TOKEN_WHILE);
    default: break;
  }

//< keywords
  return TOKEN_IDENTIFIER;
}
//< identifier-type
//> identifier
static void identifier(Token* token) {
  while (isAlpha(scanPeek()) || isDigit(scanPeek())) scanAdvance();
  makeToken(token, identifierType());
}
//< identifier
//> number
static void scanNumber(Token* token) {
  while (isDigit(scanPeek())) scanAdvance();

  // Look for a fractional part.
  if (scanPeek() == '.' && isDigit(peekNext())) {
    // Consume the ".".
    scanAdvance();

    while (isDigit(scanPeek())) scanAdvance();
  }

  makeToken(token, TOKEN_NUMBER);
}
//< number
//> string
static void scanString(Token* token) {
  while (scanPeek() != '"' && !isAtEnd()) {
    if (scanPeek() == '\n') scanner.line++;
    scanAdvance();
  }

  if (isAtEnd()) {
    errorToken(token, "Unterminated string.");
    return;
  }

  // The closing quote.
  scanAdvance();
  makeToken(token, TOKEN_STRING);
}
//< string
//> scan-token
void scanToken(Token* token) {
//> call-skip-whitespace
  skipWhitespace();
//< call-skip-whitespace
  scanner.start = scanner.current;

  if (isAtEnd()) {
    makeToken(token, TOKEN_EOF);
    return;
  }
//> scan-char
  
  char c = scanAdvance();
//> scan-identifier
  if (isAlpha(c)) {
    identifier(token);
    return;
  }
//< scan-identifier
//> scan-number
  if (isDigit(c)) {
    scanNumber(token);
    return;
  }
//< scan-number

  switch (c) {
    case '(': makeToken(token, TOKEN_LEFT_PAREN); return;
    case ')': makeToken(token, TOKEN_RIGHT_PAREN); return;
    case '{': makeToken(token, TOKEN_LEFT_BRACE); return;
    case '}': makeToken(token, TOKEN_RIGHT_BRACE); return;
    case ';': makeToken(token, TOKEN_SEMICOLON); return;
    case ',': makeToken(token, TOKEN_COMMA); return;
    case '.': makeToken(token, TOKEN_DOT); return;
    case '-': makeToken(token, TOKEN_MINUS); return;
    case '+': makeToken(token, TOKEN_PLUS); return;
    case '/': makeToken(token, TOKEN_SLASH); return;
    case '*': makeToken(token, TOKEN_STAR); return;
//> two-char
    case '!':
      makeToken(token,
          scanMatch('=') ? TOKEN_BANG_EQUAL : TOKEN_BANG);
      return;
    case '=':
      makeToken(token,
          scanMatch('=') ? TOKEN_EQUAL_EQUAL : TOKEN_EQUAL);
      return;
    case '<':
      makeToken(token,
          scanMatch('=') ? TOKEN_LESS_EQUAL : TOKEN_LESS);
      return;
    case '>':
      makeToken(token,
          scanMatch('=') ? TOKEN_GREATER_EQUAL : TOKEN_GREATER);
      return;
//< two-char
//> scan-string
    case '"': scanString(token); return;
//< scan-string
    default: break; // Ariadne fix 3: a default.
  }
//< scan-char

  errorToken(token, "Unexpected character.");
}
//< scan-token
