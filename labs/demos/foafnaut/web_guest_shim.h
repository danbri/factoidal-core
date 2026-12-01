#ifndef FOAFNAUT_WEB_GUEST_SHIM_H
#define FOAFNAUT_WEB_GUEST_SHIM_H

#include "native-desktop/guest_host.h"

/* Native-only. The handle copies the table and borrows its exclusive file
 * lease. Calls are synchronous and serial. Close it before releasing the
 * context. Seeds are copied; they are never returned. */
struct web_guest_state;
struct web_guest_state *web_guest_state_open(const struct foafnaut_guest_host *host,
                                              const uint8_t *seeds, size_t seed_length,
                                              uint64_t seconds);
/* A successful reply is freed with web_render_free. NULL signals failure. */
char *web_guest_state_call(struct web_guest_state *state, const char *request,
                          uint64_t seconds, uint64_t milliseconds);
int32_t web_guest_state_import(struct web_guest_state *state, const char *snapshot,
                               uint64_t seconds);
void web_guest_state_close(struct web_guest_state *state);

#endif
