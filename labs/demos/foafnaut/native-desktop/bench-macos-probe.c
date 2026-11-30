// Capture fixture pixels and deliver test clicks to the front Mac test window.
#include <CoreGraphics/CoreGraphics.h>
#include <dlfcn.h>
#include <string.h>
#include <unistd.h>

static int window_for_pid(pid_t pid, CGWindowID *id, CGRect *bounds) {
  CFArrayRef windows = CGWindowListCopyWindowInfo(kCGWindowListOptionOnScreenOnly, kCGNullWindowID);
  if (!windows) return 0;
  int found = 0;
  for (CFIndex i = 0; i < CFArrayGetCount(windows); ++i) {
    CFDictionaryRef window = CFArrayGetValueAtIndex(windows, i);
    int owner = 0;
    int layer = -1;
    if (!CFNumberGetValue(CFDictionaryGetValue(window, kCGWindowOwnerPID), kCFNumberIntType, &owner) ||
        owner != pid ||
        !CFNumberGetValue(CFDictionaryGetValue(window, kCGWindowLayer), kCFNumberIntType, &layer) ||
        layer != 0 ||
        !CGRectMakeWithDictionaryRepresentation(CFDictionaryGetValue(window, kCGWindowBounds), bounds) ||
        bounds->size.width < 300 || bounds->size.height < 200) continue;
    found = CFNumberGetValue(CFDictionaryGetValue(window, kCGWindowNumber), kCFNumberSInt32Type, id);
    break;
  }
  CFRelease(windows);
  return found;
}

static CGImageRef capture_window(CGWindowID id, CGRect bounds, CGWindowImageOption resolution) {
  // Resolve the capture at runtime because recent SDKs deprecate it.
  typedef CGImageRef (*Capture)(CGRect, CGWindowListOption, CGWindowID, CGWindowImageOption);
  Capture capture = (Capture)dlsym(RTLD_DEFAULT, "CGWindowListCreateImage");
  if (!capture) return NULL;
  return capture(bounds, kCGWindowListOptionIncludingWindow, id,
                 kCGWindowImageBoundsIgnoreFraming | resolution);
}

static int capture_swatch(CGWindowID id, CGRect bounds, double y, unsigned char rgb[3]) {
  CGRect spot = CGRectMake(bounds.origin.x + 15, bounds.origin.y + y, 1, 1);
  CGImageRef image = capture_window(id, spot, kCGWindowImageNominalResolution);
  if (!image) return 0;
  unsigned char colour[4] = {0};
  CGColorSpaceRef space = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
  CGContextRef context = CGBitmapContextCreate(colour, 1, 1, 8, sizeof(colour), space,
                                              kCGImageAlphaPremultipliedLast | kCGBitmapByteOrder32Big);
  CGColorSpaceRelease(space);
  if (context) {
    CGContextDrawImage(context, CGRectMake(0, 0, 1, 1), image);
    CGContextRelease(context);
  }
  CGImageRelease(image);
  memcpy(rgb, colour, 3);
  return context != NULL;
}

static int visible_at(CGWindowID expected, CGPoint point) {
  CFArrayRef windows = CGWindowListCopyWindowInfo(
      kCGWindowListOptionOnScreenOnly | kCGWindowListExcludeDesktopElements, kCGNullWindowID);
  if (!windows) return 0;
  int matched = 0;
  for (CFIndex i = 0; i < CFArrayGetCount(windows); ++i) {
    CFDictionaryRef window = CFArrayGetValueAtIndex(windows, i);
    CGRect bounds;
    CGWindowID id = 0;
    int layer = -1;
    if (!CFNumberGetValue(CFDictionaryGetValue(window, kCGWindowLayer), kCFNumberIntType, &layer) ||
        layer != 0) continue;
    if (!CGRectMakeWithDictionaryRepresentation(CFDictionaryGetValue(window, kCGWindowBounds), &bounds)
        || !CGRectContainsPoint(bounds, point)) continue;
    CFNumberGetValue(CFDictionaryGetValue(window, kCGWindowNumber), kCFNumberSInt32Type, &id);
    matched = id == expected;
    break;
  }
  CFRelease(windows);
  return matched;
}

static int click_button(CGWindowID id, CGRect bounds, double x, double y) {
  CGPoint point = CGPointMake(bounds.origin.x + x, bounds.origin.y + y);
  if (!CGRectContainsPoint(bounds, point) || !visible_at(id, point)) return 0;
  CGEventRef move = CGEventCreateMouseEvent(NULL, kCGEventMouseMoved, point, kCGMouseButtonLeft);
  CGEventRef down = CGEventCreateMouseEvent(NULL, kCGEventLeftMouseDown, point, kCGMouseButtonLeft);
  CGEventRef up = CGEventCreateMouseEvent(NULL, kCGEventLeftMouseUp, point, kCGMouseButtonLeft);
  int injected = 0;
  if (move && down && up) {
    CGEventPost(kCGHIDEventTap, move);
    usleep(10000);
    if (visible_at(id, point)) {
      CGEventSetIntegerValueField(down, kCGMouseEventClickState, 1);
      CGEventSetIntegerValueField(up, kCGMouseEventClickState, 1);
      CGEventPost(kCGHIDEventTap, down);
      CGEventPost(kCGHIDEventTap, up);
      injected = 1;
    }
  }
  if (move) CFRelease(move);
  if (down) CFRelease(down);
  if (up) CFRelease(up);
  return injected;
}

int probe_swatch(pid_t pid, double y, unsigned char rgb[3]) {
  CGWindowID id;
  CGRect bounds;
  return window_for_pid(pid, &id, &bounds) && capture_swatch(id, bounds, y, rgb);
}

int probe_click(pid_t pid, double y) {
  CGWindowID id;
  CGRect bounds;
  return window_for_pid(pid, &id, &bounds) && click_button(id, bounds, 15, y);
}

int probe_permissions(void) {
  return CGPreflightScreenCaptureAccess() && CGPreflightPostEventAccess();
}

double probe_window_width_points(pid_t pid) {
  CGWindowID id;
  CGRect bounds;
  return window_for_pid(pid, &id, &bounds) ? bounds.size.width : 0;
}

int probe_frame(pid_t pid, unsigned char *rgba, size_t capacity, size_t *width, size_t *height) {
  CGWindowID id;
  CGRect bounds;
  if (!window_for_pid(pid, &id, &bounds)) return 0;
  CGPoint centre = CGPointMake(CGRectGetMidX(bounds), CGRectGetMidY(bounds));
  if (!visible_at(id, centre)) return 0;
  CGImageRef image = capture_window(id, bounds, kCGWindowImageBestResolution);
  if (!image) return 0;

  *width = CGImageGetWidth(image);
  *height = CGImageGetHeight(image);
  CGContextRef context = NULL;
  if (*width > 0 && *height > 0 && *width <= capacity / 4 / *height) {
    CGColorSpaceRef space = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    if (space) {
      context = CGBitmapContextCreate(rgba, *width, *height, 8, *width * 4, space,
                                      kCGImageAlphaPremultipliedLast | kCGBitmapByteOrder32Big);
      CGColorSpaceRelease(space);
    }
    if (context) {
      CGContextSetBlendMode(context, kCGBlendModeCopy);
      CGContextDrawImage(context, CGRectMake(0, 0, *width, *height), image);
      CGContextRelease(context);
    }
  }
  CGImageRelease(image);
  return context != NULL;
}

int probe_click_pixel(pid_t pid, size_t width, size_t height, size_t x, size_t y) {
  CGWindowID id;
  CGRect bounds;
  if (x >= width || y >= height || !window_for_pid(pid, &id, &bounds)) return 0;
  return click_button(id, bounds, (x + 0.5) * bounds.size.width / width,
                      (y + 0.5) * bounds.size.height / height);
}
