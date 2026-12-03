/* Standalone device test, no Lean runtime. Use an ALSA default PCM with
 * a raw file sink over null and pass the configured file as argv[1].
 * Pass --unavailable with a configuration with no default PCM. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "audio_ring.h"

enum { CHANNELS = 2, FRAMES = 1024 };

static void sleep_ms(long ms) {
  struct timespec t = { .tv_sec = ms / 1000, .tv_nsec = (ms % 1000) * 1000000L };
  while (nanosleep(&t, &t) < 0 && errno == EINTR) {}
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char error[128] = "";
  l4_sink *sink = l4_sink_open("alsa", 48000.0, CHANNELS, 8192, error, sizeof error);
  if (strcmp(argv[1], "--unavailable") == 0) {
    assert(sink == NULL && strstr(error, "ALSA") != NULL);
    puts("unavailable PCM refused");
    return 0;
  }
  if (sink == NULL) fprintf(stderr, "%s\n", error);
  assert(sink != NULL);

  double frames[FRAMES * CHANNELS];
  for (int i = 0; i < FRAMES; i++) {
    frames[i * CHANNELS] = (double)((i % 127) + 1) / 128.0;
    frames[i * CHANNELS + 1] = -frames[i * CHANNELS];
  }

  double counters[L4_SINK_COUNTERS];
  sleep_ms(20);
  l4_sink_counters(sink, counters);
  assert(counters[0] == 0 && counters[1] == 0 && counters[2] == 0);

  l4_sink_pause(sink, 1);
  assert(l4_sink_write_f64(sink, frames, FRAMES * CHANNELS) == FRAMES);
  sleep_ms(20);
  l4_sink_counters(sink, counters);
  assert(counters[0] == FRAMES && counters[1] == 0 && counters[2] == 0);
  l4_sink_pause(sink, 0);

  for (int i = 0; i < 200; i++) {
    l4_sink_counters(sink, counters);
    if (counters[1] >= FRAMES) break;
    sleep_ms(5);
  }
  assert(counters[1] >= FRAMES);
  sleep_ms(20);
  l4_sink_close(sink);
  l4_sink_close(sink);
  assert(l4_sink_write_f64(sink, frames, FRAMES * CHANNELS) == 0);
  l4_sink_free(sink);

  FILE *pcm = fopen(argv[1], "rb");
  assert(pcm != NULL);
  float captured[FRAMES * CHANNELS];
  assert(fread(captured, sizeof captured[0], FRAMES * CHANNELS, pcm) == FRAMES * CHANNELS);
  fclose(pcm);
  for (int i = 0; i < FRAMES * CHANNELS; i++)
    assert(captured[i] == (float)frames[i]);
  printf("%d stereo frames arrived bit-exact, pause and close checked\n", FRAMES);
  return 0;
}
