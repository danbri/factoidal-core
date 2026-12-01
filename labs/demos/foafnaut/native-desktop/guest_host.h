#ifndef FOAFNAUT_GUEST_HOST_H
#define FOAFNAUT_GUEST_HOST_H

#include <stddef.h>
#include <stdint.h>

/*
 * Private native Guest file capability, version 1.
 *
 * The privileged host supplies the table for a live, exclusively leased Guest
 * directory. The caller uses it synchronously, one call at a time, and does
 * not keep the table, its context or buffers beyond the owning handle.
 * Every nonempty span must remain live for the call. Output regions must be
 * writable and must not overlap any input, other output or the context.
 * Zero-length spans may have null pointers. Paths are UTF-8 byte spans.
 * Consume outputs only when the callback returns OK.
 */
#define FOAFNAUT_GUEST_HOST_ABI 1u

enum foafnaut_guest_result {
    FOAFNAUT_GUEST_OK = 0,
    FOAFNAUT_GUEST_ABSENT = 1,
    FOAFNAUT_GUEST_IO_ERROR = 2,
    FOAFNAUT_GUEST_INVALID = 3
};

enum foafnaut_guest_effect_kind {
    FOAFNAUT_GUEST_WRITE = 1,
    FOAFNAUT_GUEST_APPEND = 2,
    FOAFNAUT_GUEST_REMOVE = 3,
    FOAFNAUT_GUEST_RENAME = 4
};

struct foafnaut_guest_span {
    const uint8_t *data;
    size_t length;
};

/*
 * WRITE: path, sibling temporary path and byte region.
 * APPEND: path and byte region.
 * REMOVE: path.
 * RENAME: source path and destination path.
 * Omitted fields must be empty or zero.
 */
struct foafnaut_guest_effect {
    uint32_t kind;
    struct foafnaut_guest_span path;
    struct foafnaut_guest_span other;
    size_t offset;
    size_t length;
};

typedef int32_t (*foafnaut_guest_read)(void *context, struct foafnaut_guest_span path,
    uint8_t *output, size_t capacity, size_t *written);

struct foafnaut_guest_host {
    uint32_t abi;
    void *context;
    foafnaut_guest_read read;
    int32_t (*apply)(void *context, const struct foafnaut_guest_effect *effects,
                     size_t effect_count, struct foafnaut_guest_span bytes);
    int32_t (*entropy)(void *context, uint8_t *output, size_t length);
};

/* The selected closed source is borrowed only for one explicit import.
 * The only possible source write is acquiring its legacy writer marker. */
struct foafnaut_legacy_source {
    uint32_t abi;
    void *context;
    int32_t (*take_lease)(void *context, struct foafnaut_guest_span name,
                         struct foafnaut_guest_span contents);
    foafnaut_guest_read read;
    int32_t (*verify)(void *context);
};

#endif
