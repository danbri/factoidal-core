#ifndef NATIVE_COORDINATES_H
#define NATIVE_COORDINATES_H

#include <math.h>
#include <stdint.h>

typedef struct { double x, y; } NGPoint;

// NGView is flipped: its local +Y already points down, like the framebuffer.
// Use the backing rectangle's dimensions, not its coordinate-system origin or
// orientation. In our layer-hosting view convertPointToBacking negates local Y.
// Keep out-of-bounds coordinates signed so a drag can leave the view; abs/clamp
// here would turn an outside pointer into a false hit inside the scene.
static inline NGPoint ng_framebuffer_point(NGPoint local, NGPoint boundsOrigin,
                                           NGPoint boundsSize, NGPoint backingSize) {
  if (boundsSize.x <= 0 || boundsSize.y <= 0) return (NGPoint){-1, -1};
  return (NGPoint){
    (local.x - boundsOrigin.x) * backingSize.x / boundsSize.x,
    (local.y - boundsOrigin.y) * backingSize.y / boundsSize.y
  };
}

// Preserve slow trackpad motion across events while keeping the pixel event ABI.
static inline int32_t ng_scroll_pixels(double delta, double *remainder) {
  if (!isfinite(delta)) return 0;
  double total = *remainder + delta;
  if (total >= INT32_MAX || total <= INT32_MIN) {
    *remainder = 0;
    return total > 0 ? INT32_MAX : INT32_MIN;
  }
  int32_t pixels = (int32_t)total;
  *remainder = total - pixels;
  return pixels;
}

// A reversal can move away from an end stop after the prior step clamps.
static inline int ng_merge_wheel(int32_t *prior, int32_t next) {
  if ((*prior < 0 && next > 0) || (*prior > 0 && next < 0)) return 0;
  int64_t sum = (int64_t)*prior + next;
  if (sum < INT32_MIN || sum > INT32_MAX) return 0;
  *prior = (int32_t)sum;
  return 1;
}

static inline uint32_t ng_browser_extent(double available, uint32_t preferred, uint32_t step) {
  if (!(available > 0 && available < preferred)) return preferred;
  uint32_t points = (uint32_t)available;
  if (points >= step) return points / step * step;
  return points > 0 ? points : 1;
}

#endif
