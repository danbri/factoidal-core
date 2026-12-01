#ifndef FOAFNAUT_GUEST_LEAN_CALLBACKS_H
#define FOAFNAUT_GUEST_LEAN_CALLBACKS_H

/* Shared argument transport for the native Guest fixture and package. */
#include "guest_host.h"
#include <lean/lean.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

static inline lean_obj_res guest_fail(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static inline struct foafnaut_guest_span guest_string_span(b_lean_obj_arg string) {
    return (struct foafnaut_guest_span) {
        (const uint8_t *)lean_string_cstr(string), lean_string_size(string) - 1
    };
}

static inline lean_obj_res guest_read_from(void *context, foafnaut_guest_read read,
                                           b_lean_obj_arg path, b_lean_obj_arg limit) {
    if (!context || !read || !lean_is_scalar(limit)) return guest_fail("invalid Guest read");
    size_t capacity = lean_unbox(limit);
    if (capacity > 64 * 1024 * 1024) return guest_fail("Guest read exceeds the file cap");
    uint8_t *output = capacity ? malloc(capacity) : NULL;
    if (capacity && !output) return guest_fail("Guest read allocation failed");
    size_t written = 0;
    int32_t result = read(context, guest_string_span(path), output, capacity, &written);
    lean_object *answer;
    if (result == FOAFNAUT_GUEST_ABSENT) {
        answer = lean_io_result_mk_ok(lean_box(0));
    } else if (result == FOAFNAUT_GUEST_OK && written <= capacity) {
        lean_object *bytes = lean_alloc_sarray(1, written, written);
        if (written) memcpy(lean_sarray_cptr(bytes), output, written);
        lean_object *some = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(some, 0, bytes);
        answer = lean_io_result_mk_ok(some);
    } else {
        answer = guest_fail("Guest file read failed");
    }
    free(output);
    return answer;
}

static inline lean_obj_res guest_read(const struct foafnaut_guest_host *host,
                                      b_lean_obj_arg path, b_lean_obj_arg limit) {
    if (!host) return guest_fail("Guest capability is closed");
    return guest_read_from(host->context, host->read, path, limit);
}

/* Row is a closed Lean product of two Strings and three boxed Nats. */
static inline bool guest_effect(b_lean_obj_arg row, struct foafnaut_guest_effect *out) {
    b_lean_obj_arg rest = lean_ctor_get(row, 1);
    b_lean_obj_arg more = lean_ctor_get(rest, 1);
    b_lean_obj_arg range = lean_ctor_get(more, 1);
    b_lean_obj_arg kind = lean_ctor_get(more, 0);
    b_lean_obj_arg offset = lean_ctor_get(range, 0);
    b_lean_obj_arg length = lean_ctor_get(range, 1);
    if (!lean_is_scalar(kind) || lean_unbox(kind) > UINT32_MAX ||
        !lean_is_scalar(offset) || !lean_is_scalar(length)) return false;
    *out = (struct foafnaut_guest_effect) {
        (uint32_t)lean_unbox(kind), guest_string_span(lean_ctor_get(row, 0)),
        guest_string_span(lean_ctor_get(rest, 0)), lean_unbox(offset), lean_unbox(length)
    };
    return true;
}

static inline lean_obj_res guest_apply(const struct foafnaut_guest_host *host,
                                       b_lean_obj_arg rows, b_lean_obj_arg bytes) {
    if (!host) return guest_fail("Guest capability is closed");
    size_t count = lean_array_size(rows);
    if (count > 4096) return guest_fail("Guest file plan exceeds the effect cap");
    struct foafnaut_guest_effect *effects = count ? calloc(count, sizeof *effects) : NULL;
    if (count && !effects) return guest_fail("Guest plan allocation failed");
    bool valid = true;
    for (size_t i = 0; i < count; ++i) {
        if (!guest_effect(lean_array_get_core(rows, i), &effects[i])) {
            valid = false;
            break;
        }
    }
    struct foafnaut_guest_span region = {lean_sarray_cptr(bytes), lean_sarray_size(bytes)};
    int32_t status = valid ? host->apply(host->context, effects, count, region) : FOAFNAUT_GUEST_INVALID;
    free(effects);
    if (status != FOAFNAUT_GUEST_OK) return guest_fail("Guest file plan failed");
    return lean_io_result_mk_ok(lean_box(0));
}

static inline lean_obj_res guest_entropy(const struct foafnaut_guest_host *host,
                                         b_lean_obj_arg length) {
    if (!host || !lean_is_scalar(length)) return guest_fail("invalid Guest entropy");
    size_t count = lean_unbox(length);
    if (count > 112) return guest_fail("Guest entropy exceeds the client effect");
    lean_object *bytes = lean_alloc_sarray(1, count, count);
    if (host->entropy(host->context, lean_sarray_cptr(bytes), count) != FOAFNAUT_GUEST_OK) {
        lean_dec(bytes);
        return guest_fail("Guest entropy failed");
    }
    return lean_io_result_mk_ok(bytes);
}

#endif
