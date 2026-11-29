#!/bin/sh
# Native test of qsort.c under ASan and UBSan, against glibc's qsort.
# Usage: test_qsort.sh OUT_DIR
set -e
here=$(dirname "$0")
out=${1:?usage: test_qsort.sh OUT_DIR}
mkdir -p "$out"
cc -std=c11 -Wall -Wextra -O1 -g -fsanitize=address,undefined \
   -fno-sanitize-recover=all -Dqsort=ariadne_qsort -Dmalloc=test_malloc \
   -c "$here/qsort.c" -o "$out/qsort.o"
cc -std=c11 -Wall -Wextra -O1 -g -fsanitize=address,undefined \
   -fno-sanitize-recover=all "$here/test_qsort.c" "$out/qsort.o" \
   -o "$out/test_qsort"
"$out/test_qsort"
