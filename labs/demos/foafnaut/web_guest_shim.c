/* Only the native library builds this privileged capability entry. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "web_guest_shim.h"
#include "native-desktop/guest_lean_callbacks.h"

#include <pthread.h>

extern int web_http1_runtime_ready(void);
extern lean_obj_res initialize_WebGuestState(uint8_t builtin);
extern lean_obj_res web_guest_state_open_lean(lean_obj_arg read, lean_obj_arg apply,
    lean_obj_arg entropy, lean_obj_arg seeds, uint64_t seconds);
extern lean_obj_res web_guest_state_call_lean(lean_obj_arg profile, lean_obj_arg request,
    uint64_t seconds, uint64_t milliseconds);
extern lean_obj_res web_guest_state_import_lean(lean_obj_arg profile, lean_obj_arg snapshot,
    uint64_t seconds);
extern lean_obj_res web_guest_state_close_lean(lean_obj_arg profile);

struct web_guest_state {
    lean_object *profile;
    struct foafnaut_guest_host host;
};

static pthread_once_t guest_once = PTHREAD_ONCE_INIT;
static bool guest_started;

static void start_guest(void) {
    lean_object *result = initialize_WebGuestState(1);
    guest_started = lean_io_result_is_ok(result);
    lean_dec(result);
}

static const struct foafnaut_guest_host *table(b_lean_obj_arg packed) {
    return (const struct foafnaut_guest_host *)(uintptr_t)lean_unbox_usize(packed);
}

/* The boxed IO closures receive the final world token, unlike the direct
 * exported Lean functions. The shared marshaller only borrows the arguments. */
static lean_obj_res read_file(lean_obj_arg host, lean_obj_arg path, lean_obj_arg limit,
                              lean_obj_arg world) {
    (void)world;
    lean_object *answer = guest_read(table(host), path, limit);
    lean_dec(host);
    lean_dec(path);
    lean_dec(limit);
    return answer;
}

static lean_obj_res apply_plan(lean_obj_arg host, lean_obj_arg rows, lean_obj_arg bytes,
                               lean_obj_arg world) {
    (void)world;
    lean_object *answer = guest_apply(table(host), rows, bytes);
    lean_dec(host);
    lean_dec(rows);
    lean_dec(bytes);
    return answer;
}

static lean_obj_res entropy(lean_obj_arg host, lean_obj_arg length, lean_obj_arg world) {
    (void)world;
    lean_object *answer = guest_entropy(table(host), length);
    lean_dec(host);
    lean_dec(length);
    return answer;
}

static lean_obj_res callback(void *function, unsigned arity,
                             const struct foafnaut_guest_host *host) {
    lean_object *value = lean_alloc_closure(function, arity, 1);
    lean_closure_set(value, 0, lean_box_usize((size_t)(uintptr_t)host));
    return value;
}

struct web_guest_state *web_guest_state_open(const struct foafnaut_guest_host *host,
                                              const uint8_t *seeds, size_t seed_length,
                                              uint64_t seconds) {
    if (!host || host->abi != FOAFNAUT_GUEST_HOST_ABI || !host->context ||
        !host->read || !host->apply || !host->entropy || !seeds || seed_length != 160)
        return NULL;
    if (!web_http1_runtime_ready() || pthread_once(&guest_once, start_guest) != 0 || !guest_started)
        return NULL;
    struct web_guest_state *state = malloc(sizeof *state);
    if (!state) return NULL;

    lean_object *key_bytes = lean_alloc_sarray(1, seed_length, seed_length);
    memcpy(lean_sarray_cptr(key_bytes), seeds, seed_length);
    state->host = *host;
    lean_object *result = web_guest_state_open_lean(callback((void *)read_file, 4, &state->host),
        callback((void *)apply_plan, 4, &state->host), callback((void *)entropy, 3, &state->host),
        key_bytes, seconds);
    if (!lean_io_result_is_ok(result)) {
        lean_dec(result);
        free(state);
        return NULL;
    }
    state->profile = lean_io_result_get_value(result);
    lean_inc(state->profile);
    lean_dec(result);
    return state;
}

char *web_guest_state_call(struct web_guest_state *state, const char *request,
                          uint64_t seconds, uint64_t milliseconds) {
    const size_t maximum_input = 16 * 1024 * 1024;
    // A bounded profile snapshot can require another layer of JSON quoting.
    const size_t maximum_output = 33 * 1024 * 1024;
    if (!state || !request || strnlen(request, maximum_input + 1) > maximum_input) return NULL;
    lean_inc(state->profile);
    lean_object *result = web_guest_state_call_lean(state->profile, lean_mk_string(request),
                                                    seconds, milliseconds);
    char *copy = NULL;
    if (lean_io_result_is_ok(result)) {
        lean_object *answer = lean_io_result_get_value(result);
        if (lean_string_size(answer) - 1 <= maximum_output) copy = strdup(lean_string_cstr(answer));
    }
    lean_dec(result);
    return copy;
}

int32_t web_guest_state_import(struct web_guest_state *state, const char *snapshot,
                               uint64_t seconds) {
    const size_t maximum = 16 * 1024 * 1024;
    if (!state || !snapshot || strnlen(snapshot, maximum + 1) > maximum) return 0;
    lean_inc(state->profile);
    lean_object *result = web_guest_state_import_lean(state->profile, lean_mk_string(snapshot), seconds);
    int32_t ok = lean_io_result_is_ok(result);
    lean_dec(result);
    return ok;
}

void web_guest_state_close(struct web_guest_state *state) {
    if (state) {
        lean_dec(web_guest_state_close_lean(state->profile));
        free(state);
    }
}
