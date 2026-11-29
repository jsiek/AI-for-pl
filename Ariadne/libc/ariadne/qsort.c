/* Ariadne's qsort (owner's decisions 2026-11-28, ../README.md).

   For an array of pointers (width == sizeof(void *)), the case VST can
   verify: a stable bottom-up merge sort through a buffer of n pointers,
   or a stable insertion sort if the buffer cannot be allocated.  Stable:
   of two elements that compare equal, the earlier stays first.  Any
   other width takes qsort_bytes, a stable insertion sort on bytes, which
   the verified spec excludes (VST cannot read a pointer back from its
   bytes).

   The comparator gets pointers to copies of the two elements (locals),
   not into the array; C11 7.22.5.2 asks only that it be given pointers
   to the objects being compared. */
#include <stddef.h>
#include <stdlib.h>

typedef int (*qsort_cmp)(const void *, const void *);

/* Stable insertion sort of a[0..n). */
static void qsort_insertion(void **a, size_t n, qsort_cmp cmp)
{
  size_t i, j;
  void *x, *y;
  for (i = 1; i < n; i++) {
    x = a[i];
    j = i;
    while (j > 0) {
      y = a[j - 1];
      if (cmp(&y, &x) <= 0)
        break;
      a[j] = y;
      j--;
    }
    a[j] = x;
  }
}

/* Merge the sorted runs a[lo..mid) and a[mid..hi) into tmp[lo..hi), then
   copy back.  A right element goes first only if it is strictly smaller. */
static void qsort_merge(void **a, void **tmp, size_t lo, size_t mid,
                        size_t hi, qsort_cmp cmp)
{
  size_t i = lo, j = mid, k = lo;
  void *x, *y;
  while (i < mid && j < hi) {
    x = a[i];
    y = a[j];
    if (cmp(&x, &y) > 0) {
      tmp[k] = y;
      j++;
    } else {
      tmp[k] = x;
      i++;
    }
    k++;
  }
  while (i < mid) {
    tmp[k] = a[i];
    i++;
    k++;
  }
  while (j < hi) {
    tmp[k] = a[j];
    j++;
    k++;
  }
  for (k = lo; k < hi; k++)
    a[k] = tmp[k];
}

/* Runs of width w = 1, 2, 4, ... merged pairwise; 2 <= n. */
static void qsort_merge_sort(void **a, void **tmp, size_t n, qsort_cmp cmp)
{
  size_t w, lo, mid, hi;
  for (w = 1; w < n; w = 2 * w) {
    lo = 0;
    while (lo < n - w) {
      mid = lo + w;
      if (n - mid <= w)
        hi = n;
      else
        hi = mid + w;
      qsort_merge(a, tmp, lo, mid, hi, cmp);
      lo = hi;
    }
  }
}

/* Any width: stable insertion sort by adjacent byte swaps (not verified). */
static void qsort_bytes(void *base, size_t n, size_t width, qsort_cmp cmp)
{
  unsigned char *b = base, *p, *q, t;
  size_t i, j, k;
  for (i = 1; i < n; i++)
    for (j = i; j > 0; j--) {
      p = b + (j - 1) * width;
      q = p + width;
      if (cmp(p, q) <= 0)
        break;
      for (k = 0; k < width; k++) {
        t = p[k];
        p[k] = q[k];
        q[k] = t;
      }
    }
}

void qsort(void *base, size_t n, size_t width, qsort_cmp cmp)
{
  void **a, **tmp;
  if (width != sizeof(void *)) {
    qsort_bytes(base, n, width, cmp);
    return;
  }
  if (n < 2)
    return;
  a = base;
  if (n > (size_t)-1 / sizeof(void *)) {
    qsort_insertion(a, n, cmp);
    return;
  }
  tmp = malloc(n * sizeof(void *));
  if (tmp == NULL) {
    qsort_insertion(a, n, cmp);
    return;
  }
  qsort_merge_sort(a, tmp, n, cmp);
  free(tmp);
}
