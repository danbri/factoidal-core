// BubblePopTextIndex.h: index conversion between UIKit's text positions (UTF-16 code units) and
// the engine's address field (cursor and anchor in Unicode scalar values, Lean `String.length`),
// for UITextInput in BubblePopView (issue 1473). The engine decides every edit; this only converts
// an index. Pure C with no Apple header, so that tools/ios/test_start_request.py compiles and runs
// it on Linux.
#ifndef BUBBLEPOP_TEXT_INDEX_H
#define BUBBLEPOP_TEXT_INDEX_H

#include <stddef.h>
#include <stdint.h>

static inline int BubblePopIsHighSurrogate(uint16_t u) { return u >= 0xD800 && u <= 0xDBFF; }
static inline int BubblePopIsLowSurrogate(uint16_t u) { return u >= 0xDC00 && u <= 0xDFFF; }

/// The code units of the scalar value that starts at units[i]: 2 for a surrogate pair, else 1.
static inline size_t BubblePopScalarUnits(const uint16_t *units, size_t count, size_t i) {
    return BubblePopIsHighSurrogate(units[i]) && i + 1 < count && BubblePopIsLowSurrogate(units[i + 1]) ? 2 : 1;
}

/// The UTF-16 offset of scalar index `scalars` (clamped to the end of the text).
static inline size_t BubblePopUTF16Offset(const uint16_t *units, size_t count, size_t scalars) {
    size_t i = 0;
    while (scalars > 0 && i < count) {
        i += BubblePopScalarUnits(units, count, i);
        scalars--;
    }
    return i;
}

/// The scalar index of UTF-16 offset `offset` (clamped). An offset inside a surrogate pair gives
/// the index of that pair: the engine never splits a scalar value.
static inline size_t BubblePopScalarIndex(const uint16_t *units, size_t count, size_t offset) {
    size_t i = 0, scalars = 0;
    if (offset > count) offset = count;
    while (i < offset) {
        size_t step = BubblePopScalarUnits(units, count, i);
        if (i + step > offset) break;
        i += step;
        scalars++;
    }
    return scalars;
}

#endif
