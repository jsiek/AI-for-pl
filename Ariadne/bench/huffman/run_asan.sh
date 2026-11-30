#!/bin/sh
# Build huffcode from SRC (default upstream/; "." is the fixed sources
# huffman.c, huffcode.c, trusted.c, linked with Ariadne's verified qsort,
# ../../libc/ariadne/qsort.c) under gcc ASan/UBSan/LSan and run:
#   1. upstream's run_tests.sh;
#   2. round trips on edge inputs in file mode and memory mode (-m);
#   3. the reproducers of bugs B4-B8 in README.md (the round trips show
#      B1-B3), each expecting the fixed behavior;
#   4. for the fixed sources only: "same output as upstream" checks
#      against upstream built with plain gcc (README.md, "run_asan.sh").
# Prints PASS/FAIL per check, with the sanitizer's or assertion's message
# for each FAIL, then the counts; exits non-zero on any FAIL.  2026-11-29:
# upstream 7 PASS, 12 FAIL; fixed sources (".") 137 PASS, 0 FAIL.
#   ./run_asan.sh [SRC]    (needs gcc, nm and python3)
set -u
cd "$(dirname "$0")"
src=${1:-upstream}
up=upstream
npass=0
nfail=0
tmp=$(mktemp -d)
# A sanitizer report exits 23, so it is never mistaken for huffcode's
# own error status 1 (which the decompress tests expect).
export ASAN_OPTIONS=detect_leaks=1:exitcode=23
export UBSAN_OPTIONS=print_stacktrace=1:exitcode=23
export LSAN_OPTIONS=exitcode=23
export LC_ALL=C
san="-g -O0 -fno-omit-frame-pointer -fsanitize=address,undefined
     -fno-sanitize-recover=all"
if [ -f "$src/trusted.c" ]; then
  fixed=1
  files="$src/huffman.c $src/huffcode.c $src/trusted.c ../../libc/ariadne/qsort.c"
  # qsort.c reads huffman_node * elements as void * (its header comment)
  cc="gcc -std=c11 -fno-strict-aliasing"
else  # upstream's huffcode.c needs getopt from <unistd.h>
  fixed=0
  files="$src/huffman.c $src/huffcode.c"
  cc="gcc -std=c11 -D_POSIX_C_SOURCE=2"
fi
# huffcode_nn: without UBSan's nonnull check (bug B1), to see whether the
# rest of upstream's tests pass.  huffcode_plain: no sanitizers (B8).
# up/huffcode: upstream with plain gcc, the reference for section 4.
mkdir "$tmp/up" "$tmp/fx"
$cc $san -o "$tmp/huffcode" $files \
  && $cc $san -fno-sanitize=nonnull-attribute -o "$tmp/huffcode_nn" $files \
  && $cc -g -O0 -o "$tmp/huffcode_plain" $files \
  && gcc -std=c11 -D_POSIX_C_SOURCE=2 -O0 -o "$tmp/up/huffcode" \
       $up/huffman.c $up/huffcode.c \
  || { echo "FAIL: build"; exit 1; }
hc=$tmp/huffcode
cp "$hc" "$tmp/fx/huffcode"
uhc=$tmp/up/huffcode

report() {  # the sanitizer's or assertion's message in $tmp/err, if any
  grep -E 'ERROR|runtime error|Assertion|double free' "$tmp/err" \
    | head -2 | sed 's/^/    /'
}
pass() { echo "PASS: $1"; npass=$((npass+1)); }
fail() { echo "FAIL: $1"; report; nfail=$((nfail+1)); }
check() {  # label; passes if the last command's test ($?) succeeded
  if [ "$2" = 0 ]; then pass "$1"; else fail "$1"; fi
}

if [ $fixed = 1 ]; then
  nm "$hc" | grep -q ' T qsort$'
  check "the build links Ariadne's qsort" $?
fi

# Inputs: upstream's test files plus edge cases.
mkdir "$tmp/in"
cp -r "$up/test_data" "$up/run_tests.sh" "$tmp/"
python3 - "$tmp/in" "$up/huffman.c" <<'EOF'
import os, random, sys
d = sys.argv[1]
def w(name, data): open(os.path.join(d, name), "wb").write(data)
w("empty", b"")
w("one_byte", b"x")
w("all_256", bytes(range(256)))
w("repeat_4096", b"a" * 4096)
random.seed(1)
w("random_1M", bytes(random.getrandbits(8) for _ in range(1 << 20)))
w("letters_5000", bytes(random.choice(b"abcdefghij") for _ in range(5000)))
w("huffman_c", open(sys.argv[2], "rb").read())
w("exact_1024", bytes(random.getrandbits(8) for _ in range(1024)))
# Two symbols, 2 MiB: decoding it in memory mode needs a 2 MiB malloc.
w("ab_2M", b"ab" * (1 << 20))
# A code table that file mode rejects: 'a' has code 0 (1 bit), 'b' has
# code 000 (3 bits), so b's path runs through a's leaf.
w("leaf_on_path.huf", bytes([0,0,0,2, 0,0,0,1, 0x61,1,0, 0x62,3,0, 0]))
EOF

# 1. Upstream's own tests (round trips of test_data/, and the issue-2
#    fuzzer files must fail cleanly with status 1), run in a copy.
upstream_tests() {  # binary, label
  if (cd "$tmp" && ./run_tests.sh --huffcode "$1") > "$tmp/out" 2> "$tmp/err"
  then pass "$2 ($(tail -1 "$tmp/out"))"
  else tail -2 "$tmp/out" | sed 's/^/    /'; fail "$2"
  fi
}
upstream_tests "$hc" "upstream run_tests.sh"
upstream_tests "$tmp/huffcode_nn" "upstream run_tests.sh, nonnull check off"

# 2. Round trips: encode then decode (flags: '' file mode, -m memory mode).
roundtrip() {  # mode-flag, input-file
  f=$tmp/in/$2; label="round trip $2 (${1:-file mode})"
  if "$hc" $1 -i "$f" -o "$f.huf$1" 2> "$tmp/err" \
     && "$hc" $1 -d -i "$f.huf$1" -o "$f.out$1" 2> "$tmp/err" \
     && cmp -s "$f" "$f.out$1"
  then pass "$label"
  else fail "$label"
  fi
}
for x in empty one_byte all_256 repeat_4096 random_1M; do
  roundtrip "" $x
  roundtrip -m $x
done

# 3. Bug reproducers (README.md, "Bugs").
# B4: memory-mode decode follows a leaf's union as child pointers.
"$hc" -d -i "$tmp/in/leaf_on_path.huf" -o "$tmp/o1" 2> "$tmp/err"
[ $? = 1 ]; check "file-mode decode rejects leaf_on_path.huf" $?
"$hc" -m -d -i "$tmp/in/leaf_on_path.huf" -o "$tmp/o2" 2> "$tmp/err"
[ $? = 1 ]; check "memory-mode decode rejects leaf_on_path.huf" $?
# B5: the issue-2 fuzzer files in memory mode (file mode: run_tests.sh).
n=0; bad=""
for f in "$tmp"/test_data/reported_issues/issue2/*; do
  "$hc" -m -d -i "$f" -o "$tmp/o3" 2> "$tmp/err"
  [ $? = 1 ] || { n=$((n+1)); bad=$f; cp "$tmp/err" "$tmp/err.keep"; }
done
if [ $n = 0 ]; then pass "memory-mode decode rejects the issue-2 files"
else cp "$tmp/err.keep" "$tmp/err"
     fail "memory-mode decode rejects the issue-2 files ($n bad; last: $(basename "$bad"))"
fi
# B6: memory-mode decode does not check malloc; make a 2 MiB malloc fail.
"$hc" -i "$tmp/in/ab_2M" -o "$tmp/in/ab_2M.huf" 2> "$tmp/err"
if ASAN_OPTIONS=$ASAN_OPTIONS:allocator_may_return_null=1:max_allocation_size_mb=1 \
   "$hc" -m -d -i "$tmp/in/ab_2M.huf" -o "$tmp/o4" 2> "$tmp/err" \
   || [ $? = 1 ]
then pass "memory-mode decode survives a failed malloc"
else fail "memory-mode decode survives a failed malloc"
fi
# B7: encoding from a pipe: rewind fails, the second pass reads nothing.
# Either the data round-trips or (fix 5) the encoder fails with status 1.
printf 'ab' | "$hc" > "$tmp/pipe.huf" 2> "$tmp/err"
rc=$?
if [ $rc = 1 ] || { [ $rc = 0 ] \
     && [ "$("$hc" -d < "$tmp/pipe.huf" 2>> "$tmp/err")" = ab ]; }
then pass "encoding 'ab' from a pipe round-trips or fails with status 1"
else echo "    encoder status $rc"
     fail "encoding 'ab' from a pipe round-trips or fails with status 1"
fi
# B8: -m on a directory: fread fails without EOF, so the read loop grows
# the buffer until `len` wraps to 0; realloc(buf, 0) frees buf and
# returns NULL, and buf is freed again.  Plain build: under ASan each
# realloc copies the buffer.  Expected (fix 6): what file mode does
# (encode: the encoding of empty input; decode: status 1).
mkdir "$tmp/dir"
for d in "" -d; do
  "$tmp/huffcode_plain" $d -i "$tmp/dir" -o "$tmp/o5" 2> /dev/null
  frc=$?
  timeout 60 "$tmp/huffcode_plain" -m $d -i "$tmp/dir" -o "$tmp/o6" 2> "$tmp/err"
  rc=$?
  label="-m${d:+ $d} on a directory does what file mode does (plain build)"
  if [ $rc = $frc ] && cmp -s "$tmp/o5" "$tmp/o6"; then pass "$label"
  else echo "    exit status $rc, file mode $frc"; fail "$label"
  fi
done

# 4. Same output as upstream (fixed sources only): upstream built with
#    plain gcc is the reference.  Valid input: the fixed build (ASan)
#    must exit 0 and write the expected bytes (encode: upstream's
#    file-mode encoding; decode: the original), and wherever upstream
#    exits 0 it wrote the same bytes; where upstream fails (B2: -m encode
#    of one symbol aborts; B3: -m decode of an encoding without data
#    bytes exits 1) the label says so.  Invalid input: wherever upstream
#    exits 1 cleanly, the fixed build must exit 1 and write the same
#    bytes; where upstream crashes, or (memory mode) exits 0 after
#    undefined behavior (B4, B5), a NOTE line says so.
same() {  # kind (valid|invalid), name, expected output ("-": none),
          # huffcode args (with @O@ for the output file)
  kind=$1; name=$2; want=$3; shift 3
  label="same output as upstream: $name"
  memory=0; echo " $* " | grep -q ' -m ' && memory=1
  a=$(echo "$*" | sed "s|@O@|$tmp/u.out|")
  rm -f "$tmp/u.out" "$tmp/f.out"
  timeout 60 "$uhc" $a > /dev/null 2> /dev/null < /dev/null
  urc=$?
  a=$(echo "$*" | sed "s|@O@|$tmp/f.out|")
  "$hc" $a > /dev/null 2> "$tmp/err" < /dev/null
  frc=$?
  if [ $kind = valid ]; then
    if [ $urc = 0 ]; then cmp -s "$tmp/u.out" "$tmp/f.out"; same=$?
    else label="expected output: $name (upstream exits $urc)"; same=0
    fi
    if [ $frc = 0 ] && [ $same = 0 ] && cmp -s "$want" "$tmp/f.out"
    then pass "$label"
    else echo "    status $frc, upstream $urc"; fail "$label"
    fi
  elif [ $urc = 1 ]; then
    if [ $frc = 1 ] && cmp -s "$tmp/u.out" "$tmp/f.out"
    then pass "$label (status 1)"
    else echo "    status $frc, upstream 1"; fail "$label"
    fi
  elif [ $urc = 0 ] && [ $memory = 1 ]; then
    echo "NOTE: $name: upstream exits 0 (undefined behavior); fixed exits $frc"
  else
    echo "NOTE: $name: upstream exits $urc; fixed exits $frc"
  fi
}
# Compare stdout, stderr and status of `huffcode ARGS < /dev/null` run as
# ./huffcode from the binary's directory (getopt prints argv[0]).
same_msg() {  # label, huffcode args
  label="same messages as upstream: $1"; shift
  (cd "$tmp/up" && timeout 60 ./huffcode "$@") \
    > "$tmp/u.so" 2> "$tmp/u.se" < /dev/null
  urc=$?
  (cd "$tmp/fx" && ./huffcode "$@") > "$tmp/f.so" 2> "$tmp/f.se" < /dev/null
  frc=$?
  if [ $urc = $frc ] && cmp -s "$tmp/u.so" "$tmp/f.so" \
     && cmp -s "$tmp/u.se" "$tmp/f.se"
  then pass "$label (status $urc: $(head -1 "$tmp/u.se"))"
  else echo "    status $frc, upstream $urc"
       diff "$tmp/u.se" "$tmp/f.se" | head -4 | sed 's/^/    /'
       cp "$tmp/f.se" "$tmp/err"; fail "$label"
  fi
}
if [ $fixed = 1 ]; then
  inputs="$tmp/test_data/* $tmp/in/one_byte $tmp/in/all_256
          $tmp/in/repeat_4096 $tmp/in/random_1M $tmp/in/letters_5000
          $tmp/in/huffman_c $tmp/in/exact_1024 $tmp/in/ab_2M"
  for f in $inputs; do
    [ -f "$f" ] || continue
    b=$(basename "$f")
    # upstream's encoding, the input of the decode checks
    "$uhc" -i "$f" -o "$f.uhuf" 2> /dev/null
    for m in "" -m; do
      same valid "encode $b (${m:-file mode})" "$f.uhuf" $m -i "$f" -o @O@
      same valid "decode $b (${m:-file mode})" "$f" $m -d -i "$f.uhuf" -o @O@
    done
  done
  # standard input and output (regular files)
  f=$tmp/test_data/3_line
  for d in "" -d; do
    [ -z "$d" ] && i=$f || i=$f.uhuf
    "$uhc" $d < "$i" > "$tmp/u.out" 2> /dev/null; urc=$?
    "$hc" $d < "$i" > "$tmp/f.out" 2> "$tmp/err"; frc=$?
    [ $urc = 0 ] && [ $frc = 0 ] && cmp -s "$tmp/u.out" "$tmp/f.out"
    check "same output as upstream: ${d:-encode} 3_line (stdin to stdout)" $?
  done
  for f in "$tmp"/test_data/reported_issues/issue2/* "$tmp/in/leaf_on_path.huf"
  do
    b=$(basename "$f" | cut -c1-9)
    cp "$f" "$tmp/bad.huf"  # names with commas and colons
    for m in "" -m; do
      same invalid "decode $b (${m:-file mode})" - $m -d -i "$tmp/bad.huf" -o @O@
    done
  done
  # Error messages: fix 8 (file opens), fix 10 (options).
  in=$tmp/in/all_256
  same_msg "missing input file" -i "$tmp/nonexistent"
  same_msg "output in a missing directory" -i "$in" -o "$tmp/no/x"
  same_msg "output is a directory" -i "$in" -o "$tmp/dir"
  same_msg "-m, missing input file" -m -d -i "$tmp/nonexistent"
  set -f  # -? is not a pattern
  for a in -x -v -: -? --foo --long -i -o "-c -i" "-d -o" -dx -xd -hx -xh \
           -h -vh "-i $in -o" "-dmi" "-m -q"; do
    same_msg "option $a" $a
  done
  set +f
  same_msg "-iFILE -oFILE" -i"$in" -o"$tmp/o7"
  same_msg "-dmi FILE (empty file)" -dmi "$tmp/test_data/empty"
  same_msg "-mi FILE" -mi "$in"
  same_msg "-- ends the options" -d -- -x
  same_msg "- ends the options" -d - -x
  same_msg "a word ends the options" -d word -x
  same_msg "-i -x (the argument is -x)" -i -x
  same_msg "-i '' (empty argument)" -i ""
fi

rm -r "$tmp"
echo "$npass PASS, $nfail FAIL"
[ $nfail = 0 ]
