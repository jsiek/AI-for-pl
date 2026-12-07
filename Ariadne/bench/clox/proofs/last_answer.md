The proof is still not finished: 58 of the 162 goals are proved and 104 are still `Admitted`. `prog_correct` ends in `Qed`, but it rests on those 104 unproved bodies. The whole chain in `proof_files.txt` was rebuilt against the final specs, ending with `verif_clox.v`, and every file compiled.

**This session** proved 12 more functions, each with a new, stronger spec:
- **Compiler:** `getRule`, `identifiersEqual`, `beginScope`.
- **Object:** `isObjType`.
- **VM:** `resetStack`, `peek`, `readByte`, `readShort`, `readConstant`, `jump`, `runtimeError`, `fileError`.

Every caller of these is still open, so no earlier proof broke. The new postconditions contain no `TT`, no existential over `mpred`, and no `!!`.

**Why the rest are hard:**
- **Unprototyped calls can't be verified.** `expression`, `statement`, `declaration`, `initVM`, `freeVM` and `pop` are declared with `()`, so their calls are marked unprototyped. The definitions use the default calling convention, and VST's `semax_func_cons` requires the funspec's convention to equal the definition's (`f.(fn_callconv) = cc`). No funspec can satisfy both, so every caller of these functions is blocked.
- **`clockNative` can't be verified.** It casts `clock()`'s `long` result to `double`. VST's `isCastResultType` only allows a cast to `double` from a float type, so the goal reduces to `invalid_cast_result tdouble tdouble`, which can't be proved.
- **Weak specs.** Most of the remaining specs only pass `world gv` through without owning the memory the body reads. Each one needs a stronger spec like the 12 above. Functions that compare pointers (`valuesEqual`, `readUpvalue`, ...) also need the pointed-to objects owned, because VST requires valid pointers for a comparison.

**New spec assumptions:**
- **`getRule`:** the token type is in 0..39, and the caller holds the `rules` array.
- **`isObjType`:** the caller holds the Value, and the object's header when the tag is `VAL_OBJ` (3).
- **`peek`:** `stackTop` is a pointer and 0 ≤ distance < `Int.max_signed`.
- **`readByte`, `readShort`, `readConstant`, `jump`:**
  - `frame->ip` is `code + pos` with 0 ≤ pos ≤ count ≤ capacity.
  - `code` is a non-null pointer (capacity > 0).
  - Code bytes are in 0..255.
  - For `readConstant`, if there are constants the values array is a pointer.
- **`runtimeError`, `fileError`:** the message (and path) are readable C strings, and the caller holds the `stderr` global and the `"\".\n"` literal.
- **`identifiersEqual`:** both tokens and the characters they cover are readable, with lengths ≤ `Int.max_signed`.
- **`beginScope`:** the caller holds `current` and its `scopeDepth` field, and the depth is below `Int.max_signed`.

The earlier assumptions still apply:
- **Scanner:**
  - The source is shorter than `Int.max_signed`.
  - The scanner state satisfies 0 ≤ start ≤ current ≤ length and 1 ≤ line ≤ current + 1.
  - `checkKeyword` needs its start and length arguments to be at most 8.
  - `identifierType` needs start < current.
  - The token functions need their two error-message literals to be readable strings.
  - `initScanner` needs the source to be a pointer.
- **Array growth:** `writeValueArray` and `writeChunk` need count < 2^28.
- **`printInt`:** the file must be `stdin`, `stdout` or `stderr`.

My request to delete the scratch files was denied, so `scratch_cn.v`, `scratch_ie.v`, `scratch_rb.v`, `scratch_rc.v` and their build outputs are still in the directory. They aren't in `proof_files.txt`.

```
memcpy PROVED
memcmp PROVED
strlen PROVED
reallocate PROVED
setValue PROVED
copyValue PROVED
initValueArray PROVED
freeValueArray PROVED
writeValueArray PROVED
printInt PROVED
initChunk PROVED
freeChunk PROVED
writeChunk PROVED
initTable PROVED
freeTable PROVED
hashString PROVED
isFalsey PROVED
clockNative OPEN
initScanner PROVED
isAtEnd PROVED
scanAdvance PROVED
scanPeek PROVED
peekNext PROVED
scanMatch PROVED
makeToken PROVED
errorToken PROVED
copyToken PROVED
isDigit PROVED
isAlpha PROVED
skipWhitespace PROVED
checkKeyword PROVED
identifierType PROVED
identifier PROVED
scanNumber PROVED
scanString PROVED
scanToken PROVED
isObjType PROVED
addConstant OPEN
freeObject OPEN
freeObjects OPEN
allocateObject OPEN
newBoundMethod OPEN
newClass OPEN
newClosure OPEN
newFunction OPEN
newInstance OPEN
newNative OPEN
allocateString OPEN
takeString OPEN
copyString OPEN
newUpvalue OPEN
printFunction OPEN
printObject OPEN
findEntry OPEN
tableGet OPEN
adjustCapacity OPEN
tableSet OPEN
tableDelete OPEN
tableAddAll OPEN
tableFindString OPEN
printValue OPEN
valuesEqual OPEN
error PROVED
errorAtCurrent PROVED
match PROVED
emitBytes PROVED
emitConstant PROVED
and_ PROVED
or_ PROVED
call_ PROVED
expression PROVED
funDeclaration PROVED
getRule PROVED
identifiersEqual PROVED
beginScope PROVED
currentChunk OPEN
errorAt OPEN
advance OPEN
consume OPEN
check OPEN
emitByte OPEN
emitLoop OPEN
emitJump OPEN
emitReturn OPEN
makeConstant OPEN
patchJump OPEN
initCompiler OPEN
endCompiler OPEN
endScope OPEN
identifierConstant OPEN
resolveLocal OPEN
addUpvalue OPEN
resolveUpvalue OPEN
addLocal OPEN
declareVariable OPEN
parseVariable OPEN
markInitialized OPEN
defineVariable OPEN
argumentList OPEN
binary OPEN
dot OPEN
literal OPEN
grouping OPEN
number OPEN
string OPEN
namedVariable OPEN
variable OPEN
syntheticToken OPEN
super_ OPEN
this_ OPEN
unary OPEN
parsePrecedence OPEN
block OPEN
function OPEN
method OPEN
classDeclaration OPEN
varDeclaration OPEN
expressionStatement OPEN
forStatement OPEN
ifStatement OPEN
printStatement OPEN
returnStatement OPEN
whileStatement OPEN
synchronize OPEN
declaration OPEN
statement OPEN
compile OPEN
resetStack PROVED
runtimeError PROVED
peek PROVED
readByte PROVED
readShort PROVED
readConstant PROVED
jump PROVED
fileError PROVED
errorTrace OPEN
nameError OPEN
arityError OPEN
defineNative OPEN
initVM OPEN
freeVM OPEN
push OPEN
pop OPEN
call OPEN
callValue OPEN
invokeFromClass OPEN
invoke OPEN
bindMethod OPEN
captureUpvalue OPEN
closeUpvalues OPEN
defineMethod OPEN
concatenate OPEN
readString OPEN
readUpvalue OPEN
run OPEN
interpret OPEN
repl OPEN
readFile OPEN
runFile OPEN
clox_main OPEN
main OPEN
prog_correct PROVED (depends on the OPEN bodies above)
```
