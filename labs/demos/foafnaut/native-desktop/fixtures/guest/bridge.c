#include "guest_lean_callbacks.h"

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

lean_obj_res guest_fixture_open(lean_obj_arg path) {
    struct capability *owner = calloc(1, sizeof *owner);
    if (!owner) {
        lean_dec(path);
        return guest_fail("Guest capability allocation failed");
    }
    const char *name = lean_string_cstr(path);
    if (!memchr(name, 0, lean_string_size(path) - 1))
        owner->lease = guest_fixture_acquire(name);
    lean_dec(path);
    if (!owner->lease ||
        guest_fixture_table(owner->lease)->abi != FOAFNAUT_GUEST_HOST_ABI) {
        finalise(owner);
        return guest_fail("Guest fixture could not acquire the file lease");
    }
    if (!capability_class) capability_class = lean_register_external_class(finalise, visit);
    return lean_io_result_mk_ok(lean_alloc_external(capability_class, owner));
}

lean_obj_res guest_fixture_close(b_lean_obj_arg value) {
    struct capability *owner = capability(value);
    if (!owner || !owner->lease) return guest_fail("Guest fixture capability is closed");
    guest_fixture_release(owner->lease);
    owner->lease = NULL;
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res guest_fixture_seeds(b_lean_obj_arg value) {
    struct capability *owner = capability(value);
    if (!owner || !owner->lease) return guest_fail("Guest fixture capability is closed");
    lean_object *bytes = lean_alloc_sarray(1, 160, 160);
    if (!guest_fixture_take_seeds(owner->lease, lean_sarray_cptr(bytes))) {
        lean_dec(bytes);
        return guest_fail("Guest fixture seeds were already supplied");
    }
    return lean_io_result_mk_ok(bytes);
}

lean_obj_res guest_fixture_read(b_lean_obj_arg value, b_lean_obj_arg path, b_lean_obj_arg limit) {
    return guest_read(table(value), path, limit);
}

lean_obj_res guest_fixture_apply(b_lean_obj_arg value, b_lean_obj_arg rows, b_lean_obj_arg bytes) {
    return guest_apply(table(value), rows, bytes);
}

lean_obj_res guest_fixture_entropy(b_lean_obj_arg value, b_lean_obj_arg length) {
    return guest_entropy(table(value), length);
}
