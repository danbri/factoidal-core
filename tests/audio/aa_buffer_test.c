/* The AAudio buffer rule of formal/lean4/ffi/audio_ring.h (l4_aa_next_buffer; issue
 * https://github.com/danbri/factoidal-core/issues/1528), checked on any host: a stream that starts
 * at two bursts grows by one burst at each rise of the under-run count, never above its capacity,
 * and does not change when the count does not rise. */
#include <stdio.h>
#include "audio_ring.h"

static int pass = 0, fail = 0;
static void check(int ok, const char *what) {
  printf("%s %s\n", ok ? "PASS" : "FAIL", what);
  if (ok) pass++; else fail++;
}

int main(void) {
  const int32_t burst = 192, capacity = 1920;
  check(l4_aa_next_buffer(384, burst, capacity, 0, 0) == 384, "no under-run: the size stays");
  check(l4_aa_next_buffer(384, burst, capacity, 0, 1) == 576, "one under-run: one burst more");
  check(l4_aa_next_buffer(384, burst, capacity, 3, 7) == 576, "several under-runs in one look: one burst more");
  check(l4_aa_next_buffer(1824, burst, capacity, 0, 1) == 1920, "never above the capacity");
  check(l4_aa_next_buffer(1920, burst, capacity, 1, 2) == 1920, "at the capacity it stays");
  check(l4_aa_next_buffer(384, 0, capacity, 0, 5) == 384, "no burst: the size stays");
  check(l4_aa_next_buffer(384, burst, 100, 0, 5) == 384, "a capacity below one burst: the size stays");
  check(l4_aa_next_buffer(576, burst, capacity, 4, 2) == 576, "a lower count (a new stream) changes nothing");
  /* A run of looks: the count rises 5 times over 100 looks; the size ends at 2 + 5 bursts. */
  int32_t size = 2 * burst, seen = 0;
  for (int32_t look = 0, xruns = 0; look < 100; look++) {
    if (look % 20 == 10) xruns++;
    size = l4_aa_next_buffer(size, burst, capacity, seen, xruns);
    seen = xruns;
  }
  check(size == 7 * burst, "five rises over 100 looks: seven bursts");
  printf("%d pass, %d fail (out of %d)\n", pass, fail, pass + fail);
  return fail == 0 ? 0 : 1;
}
