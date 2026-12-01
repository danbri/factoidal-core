#include "guest_host.h"
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

struct guest_lease;
extern struct guest_lease *guest_fixture_acquire(const char *path);
extern const struct foafnaut_guest_host *guest_fixture_table(const struct guest_lease *lease);
extern bool guest_fixture_take_seeds(struct guest_lease *lease, uint8_t *output);
extern void guest_fixture_release(struct guest_lease *lease);

/* The fixture drives one capability at a time on the interpreter thread. */
struct capability { struct guest_lease *lease; };
static lean_external_class *capability_class;

static void finalise(void *raw) {
    struct capability *owner = raw;
    if (owner->lease) guest_fixture_release(owner->lease);
    free(owner);
}

static void visit(void *raw, b_lean_obj_arg f) {
    (void)raw;
    (void)f;
}

static struct capability *capability(b_lean_obj_arg value) {
    if (lean_is_scalar(value) || !lean_is_external(value) ||
        lean_get_external_class(value) != capability_class) return NULL;
    return lean_get_external_data(value);
}

static const struct foafnaut_guest_host *table(b_lean_obj_arg value) {
    struct capability *owner = capability(value);
    return owner && owner->lease ? guest_fixture_table(owner->lease) : NULL;
}

static lean_obj_res fail(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

lean_obj_res guest_fixture_open(lean_obj_arg path) {
    struct capability *owner = calloc(1, sizeof *owner);
    if (!owner) {
        lean_dec(path);
        return fail("Guest capability allocation failed");
    }
    const char *name = lean_string_cstr(path);
    if (!memchr(name, 0, lean_string_size(path) - 1))
        owner->lease = guest_fixture_acquire(name);
    lean_dec(path);
    if (!owner->lease ||
        guest_fixture_table(owner->lease)->abi != FOAFNAUT_GUEST_HOST_ABI) {
        finalise(owner);
        return fail("Guest fixture could not acquire the file lease");
    }
    if (!capability_class) capability_class = lean_register_external_class(finalise, visit);
    return lean_io_result_mk_ok(lean_alloc_external(capability_class, owner));
}

lean_obj_res guest_fixture_close(b_lean_obj_arg value) {
    struct capability *owner = capability(value);
    if (!owner || !owner->lease) return fail("Guest fixture capability is closed");
    guest_fixture_release(owner->lease);
    owner->lease = NULL;
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res guest_fixture_seeds(b_lean_obj_arg value) {
    struct capability *owner = capability(value);
    if (!owner || !owner->lease) return fail("Guest fixture capability is closed");
    lean_object *bytes = lean_alloc_sarray(1, 160, 160);
    if (!guest_fixture_take_seeds(owner->lease, lean_sarray_cptr(bytes))) {
        lean_dec(bytes);
        return fail("Guest fixture seeds were already supplied");
    }
    return lean_io_result_mk_ok(bytes);
}

static struct foafnaut_guest_span string_span(b_lean_obj_arg string) {
    return (struct foafnaut_guest_span) {
        (const uint8_t *)lean_string_cstr(string), lean_string_size(string) - 1
    };
}

lean_obj_res guest_fixture_read(b_lean_obj_arg value, b_lean_obj_arg path, b_lean_obj_arg limit) {
    const struct foafnaut_guest_host *host = table(value);
    if (!host || !lean_is_scalar(limit)) return fail("invalid Guest fixture read");
    size_t capacity = lean_unbox(limit);
    if (capacity > 64 * 1024 * 1024) return fail("Guest fixture read exceeds the file cap");
    uint8_t *output = capacity ? malloc(capacity) : NULL;
    if (capacity && !output) return fail("Guest fixture read allocation failed");
    size_t written = 0;
    int32_t result = host->read(host->context, string_span(path), output, capacity, &written);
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
        answer = fail("Guest fixture file read failed");
    }
    free(output);
    return answer;
}

/* Row is a closed Lean product of two Strings and three boxed Nats. */
static bool effect(b_lean_obj_arg row, struct foafnaut_guest_effect *out) {
    b_lean_obj_arg rest = lean_ctor_get(row, 1);
    b_lean_obj_arg more = lean_ctor_get(rest, 1);
    b_lean_obj_arg range = lean_ctor_get(more, 1);
    b_lean_obj_arg kind = lean_ctor_get(more, 0);
    b_lean_obj_arg offset = lean_ctor_get(range, 0);
    b_lean_obj_arg length = lean_ctor_get(range, 1);
    if (!lean_is_scalar(kind) || lean_unbox(kind) > UINT32_MAX ||
        !lean_is_scalar(offset) || !lean_is_scalar(length)) return false;
    *out = (struct foafnaut_guest_effect) {
        (uint32_t)lean_unbox(kind), string_span(lean_ctor_get(row, 0)),
        string_span(lean_ctor_get(rest, 0)), lean_unbox(offset), lean_unbox(length)
    };
    return true;
}

lean_obj_res guest_fixture_apply(b_lean_obj_arg value, b_lean_obj_arg rows, b_lean_obj_arg bytes) {
    const struct foafnaut_guest_host *host = table(value);
    if (!host) return fail("Guest fixture capability is closed");
    size_t count = lean_array_size(rows);
    struct foafnaut_guest_effect *effects = count ? calloc(count, sizeof *effects) : NULL;
    if (count && !effects) return fail("Guest fixture plan allocation failed");
    bool valid = true;
    for (size_t i = 0; i < count; ++i) {
        if (!effect(lean_array_get_core(rows, i), &effects[i])) {
            valid = false;
            break;
        }
    }
    struct foafnaut_guest_span region = {lean_sarray_cptr(bytes), lean_sarray_size(bytes)};
    int32_t status = valid ? host->apply(host->context, effects, count, region) : FOAFNAUT_GUEST_INVALID;
    free(effects);
    if (status != FOAFNAUT_GUEST_OK) return fail("Guest fixture file plan failed");
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res guest_fixture_entropy(b_lean_obj_arg value, b_lean_obj_arg length) {
    const struct foafnaut_guest_host *host = table(value);
    if (!host || !lean_is_scalar(length)) return fail("invalid Guest fixture entropy");
    size_t count = lean_unbox(length);
    if (count > 112) return fail("Guest fixture entropy exceeds the client effect");
    lean_object *bytes = lean_alloc_sarray(1, count, count);
    if (host->entropy(host->context, lean_sarray_cptr(bytes), count) != FOAFNAUT_GUEST_OK) {
        lean_dec(bytes);
        return fail("Guest fixture entropy failed");
    }
    return lean_io_result_mk_ok(bytes);
}
