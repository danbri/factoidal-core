// Capture one fixture pixel and deliver test clicks to the front Mac benchmark window.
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

static int capture_swatch(CGWindowID id, CGRect bounds, double y, unsigned char rgb[3]) {
  // Resolve the legacy 1-pixel capture at runtime because recent SDKs deprecate it.
  typedef CGImageRef (*Capture)(CGRect, CGWindowListOption, CGWindowID, CGWindowImageOption);
  Capture capture = (Capture)dlsym(RTLD_DEFAULT, "CGWindowListCreateImage");
  if (!capture) return 0;
  CGRect spot = CGRectMake(bounds.origin.x + 15, bounds.origin.y + y, 1, 1);
  CGImageRef image = capture(spot, kCGWindowListOptionIncludingWindow, id,
                            kCGWindowImageBoundsIgnoreFraming | kCGWindowImageNominalResolution);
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

static int click_button(CGWindowID id, CGRect bounds, double y) {
  CGPoint point = CGPointMake(bounds.origin.x + 15, bounds.origin.y + y);
  if (!visible_at(id, point)) return 0;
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
  return window_for_pid(pid, &id, &bounds) && click_button(id, bounds, y);
}
