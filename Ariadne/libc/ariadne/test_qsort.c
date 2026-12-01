/* Tests of qsort.c against glibc's qsort and against the definition of a
   stable sort.  Built by test_qsort.sh with qsort renamed ariadne_qsort
   and malloc renamed test_malloc (so the insertion fallback can be
   forced). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void ariadne_qsort(void *, size_t, size_t, int (*)(const void *, const void *));

static int fail_malloc;
void *test_malloc(size_t n) { return fail_malloc ? NULL : malloc(n); }

typedef struct { int key, id; } item;

/* The array being sorted: the comparator's arguments must point to its
   elements (C11 7.22.5p2). */
static item **sorting;
static size_t sorting_n;
static int outside;
static void in_array(const void *p)
{
  size_t i;
  for (i = 0; i < sorting_n; i++)
    if (p == (const void *)&sorting[i])
      return;
  outside++;
}

/* huffman's SFComp shape: NULLs last, then by key. */
static int cmp_ptr(const void *p, const void *q)
{
  const item *a = *(item *const *)p, *b = *(item *const *)q;
  if (sorting) {
    in_array(p);
    in_array(q);
  }
  if (a == NULL && b == NULL) return 0;
  if (a == NULL) return 1;
  if (b == NULL) return -1;
  return (a->key > b->key) - (a->key < b->key);
}

static int cmp_int(const void *p, const void *q)
{
  int a = *(const int *)p / 4, b = *(const int *)q / 4;   /* ties */
  return (a > b) - (a < b);
}

static int failures;
static void expect(int ok, const char *what, size_t n, int keys)
{
  if (!ok) {
    failures++;
    printf("FAIL %s (n=%zu, keys=%d)\n", what, n, keys);
  }
}

static void one(size_t n, int keys, int nulls)
{
  item *items = malloc(n * sizeof *items + 1);
  item **a = malloc(n * sizeof *a + 1), **b = malloc(n * sizeof *b + 1);
  size_t i;
  for (i = 0; i < n; i++) {
    items[i].key = rand() % keys;
    items[i].id = (int)i;
    a[i] = nulls && rand() % 4 == 0 ? NULL : &items[i];
  }
  memcpy(b, a, n * sizeof *a);
  sorting = a;
  sorting_n = n;
  outside = 0;
  ariadne_qsort(a, n, sizeof *a, cmp_ptr);
  sorting = NULL;
  expect(outside == 0, "comparator given pointers into the array", n, keys);
  qsort(b, n, sizeof *b, cmp_ptr);
  expect(memcmp(a, b, n * sizeof *a) == 0, "same order as glibc", n, keys);
  for (i = 1; i < n; i++) {
    int c = cmp_ptr(&a[i - 1], &a[i]);
    if (c > 0 || (c == 0 && a[i] && a[i - 1]->id > a[i]->id)) {
      expect(0, "sorted and stable", n, keys);
      break;
    }
  }
  free(items);
  free(a);
  free(b);
}

static void ints(size_t n)
{
  int *a = malloc(n * sizeof *a + 1), *b = malloc(n * sizeof *b + 1);
  size_t i;
  for (i = 0; i < n; i++)
    a[i] = rand() % 64;
  memcpy(b, a, n * sizeof *a);
  ariadne_qsort(a, n, sizeof *a, cmp_int);
  qsort(b, n, sizeof *b, cmp_int);
  expect(memcmp(a, b, n * sizeof *a) == 0, "ints (qsort_bytes) as glibc", n, 0);
  free(a);
  free(b);
}

int main(void)
{
  static const size_t sizes[] = {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17,
                                 31, 32, 33, 100, 255, 256, 257, 1000, 4097};
  size_t s;
  int r, keys;
  srand(1);
  for (fail_malloc = 0; fail_malloc < 2; fail_malloc++)
    for (s = 0; s < sizeof sizes / sizeof sizes[0]; s++)
      for (keys = 1; keys <= 1000; keys *= 10)
        for (r = 0; r < 5; r++) {
          one(sizes[s], keys, 0);
          one(sizes[s], keys, 1);
          if (keys == 1) ints(sizes[s]);
        }
  fail_malloc = 0;
  for (r = 0; r < 200; r++)
    one((size_t)(rand() % 3000), 1 + rand() % 50, r % 2);
  printf("%s: %d failures\n", failures ? "FAIL" : "PASS", failures);
  return failures != 0;
}
