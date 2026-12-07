/* Reference counts and raw buffers for the native HTTP/1.1 and HTTP/2 engine entries. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "web_http1.h"

#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

extern int web_http1_runtime_ready(void);
extern lean_object *initialize_l4factoidal_L4Factoidal_HTTP_ClientH1Wire(uint8_t builtin);
extern lean_object *web_http1_lean_start(lean_object *wire, uint32_t body_limit);
extern lean_object *web_http1_lean_receive(lean_object *state, lean_object *bytes, uint8_t eof);
extern lean_object *web_http1_lean_stream_start(lean_object *wire, uint32_t body_limit);
extern lean_object *web_http1_lean_stream_step(lean_object *state, lean_object *bytes, uint32_t action);
extern lean_object *initialize_l4factoidal_L4Factoidal_HTTP_ClientH2Wire(uint8_t builtin);
extern lean_object *web_http2_lean_start(lean_object *wire, uint32_t body_limit);
extern lean_object *web_http2_lean_receive(lean_object *state, lean_object *bytes, uint8_t eof);
extern uint32_t web_http_lean_codec(lean_object *alpn);

/* The exchange kinds of one handle. */
enum { HTTP1_COMPLETE = 0, HTTP1_STREAM = 1, HTTP2_COMPLETE = 2 };

struct web_http1 {
  lean_object *state;
  uint32_t read_limit;
  uint8_t streaming;
};

static pthread_once_t http1_once = PTHREAD_ONCE_INIT;
static int http1_started;

static void http1_start_once(void) {
  lean_object *result = initialize_l4factoidal_L4Factoidal_HTTP_ClientH1Wire(1);
  http1_started = lean_io_result_is_ok(result);
  lean_dec(result);
  if (!http1_started) return;
  result = initialize_l4factoidal_L4Factoidal_HTTP_ClientH2Wire(1);
  http1_started = lean_io_result_is_ok(result);
  lean_dec(result);
}

/* Consume the Lean Reply and return its independently-owned C outputs.
   The field order here is ClientH1Wire.Reply's field order. */
static char *copy_reply(lean_object *reply, lean_object **state, uint32_t *read_limit,
                        uint8_t **bytes, uint32_t *len) {
  lean_object *next = lean_ctor_get(reply, 0);
  lean_object *metadata = lean_ctor_get(reply, 1);
  lean_object *data = lean_ctor_get(reply, 2);
  lean_object *limit = lean_ctor_get(reply, 3);
  size_t size = lean_sarray_size(data);
  char *text = NULL;
  uint8_t *copy = NULL;
  if (size <= UINT32_MAX && lean_is_scalar(limit) && lean_unbox(limit) <= UINT32_MAX) {
    text = strdup(lean_string_cstr(metadata));
    if (text && size) {
      copy = malloc(size);
      if (copy) memcpy(copy, lean_sarray_cptr(data), size);
      else { free(text); text = NULL; }
    }
    if (text) {
      if (!lean_is_scalar(next)) {
        *state = lean_ctor_get(next, 0);
        lean_inc(*state);
      }
      *read_limit = (uint32_t)lean_unbox(limit);
      *bytes = copy;
      *len = (uint32_t)size;
    }
  }
  lean_dec(reply);
  return text;
}

static char *start_exchange(const char *wire_json, uint32_t body_limit, uint8_t streaming,
                            web_http1 **exchange, uint8_t **request, uint32_t *request_len) {
  if (!exchange || !request || !request_len) return NULL;
  *exchange = NULL;
  *request = NULL;
  *request_len = 0;
  if (!wire_json || !web_http1_runtime_ready()) return NULL;
  if (pthread_once(&http1_once, http1_start_once) != 0 || !http1_started) return NULL;

  lean_object *state = NULL;
  uint32_t read_limit = 0;
  lean_object *wire = lean_mk_string(wire_json);
  lean_object *reply = streaming == HTTP1_STREAM ? web_http1_lean_stream_start(wire, body_limit)
                    : streaming == HTTP2_COMPLETE ? web_http2_lean_start(wire, body_limit)
                    : web_http1_lean_start(wire, body_limit);
  char *meta = copy_reply(reply, &state, &read_limit, request, request_len);
  if (!meta || !state) return meta;

  web_http1 *handle = malloc(sizeof *handle);
  if (!handle) {
    lean_dec(state);
    free(meta);
    free(*request);
    *request = NULL;
    *request_len = 0;
    return NULL;
  }
  handle->state = state;
  handle->read_limit = read_limit;
  handle->streaming = streaming;
  *exchange = handle;
  return meta;
}

char *web_http1_start(const char *wire_json, uint32_t body_limit,
                     web_http1 **exchange, uint8_t **request, uint32_t *request_len) {
  return start_exchange(wire_json, body_limit, HTTP1_COMPLETE, exchange, request, request_len);
}

char *web_http1_stream_start(const char *wire_json, uint32_t body_limit,
                            web_http1 **exchange, uint8_t **request, uint32_t *request_len) {
  return start_exchange(wire_json, body_limit, HTTP1_STREAM, exchange, request, request_len);
}

char *web_http2_start(const char *wire_json, uint32_t body_limit,
                     web_http1 **exchange, uint8_t **request, uint32_t *request_len) {
  return start_exchange(wire_json, body_limit, HTTP2_COMPLETE, exchange, request, request_len);
}

uint32_t web_http_codec(const char *alpn) {
  if (!alpn || !web_http1_runtime_ready()) return 0;
  if (pthread_once(&http1_once, http1_start_once) != 0 || !http1_started) return 0;
  return web_http_lean_codec(lean_mk_string(alpn));
}

static char *step_exchange(web_http1 *exchange, const uint8_t *bytes, uint32_t len,
                           uint32_t action, uint8_t streaming, uint8_t **body, uint32_t *body_len) {
  if (!body || !body_len) return NULL;
  *body = NULL;
  *body_len = 0;
  if (!exchange || !exchange->state) return strdup("{\"error\":\"HTTP exchange is closed\"}");

  lean_object *state = exchange->state;
  exchange->state = NULL;
  if (exchange->streaming != streaming || action > (streaming == HTTP1_STREAM ? 2u : 1u) ||
      (len && (!bytes || action != 0)) || len > exchange->read_limit) {
    lean_dec(state);
    return strdup("{\"error\":\"HTTP input exceeds the advertised read limit or is invalid\"}");
  }
  lean_object *input = lean_alloc_sarray(1, len, len);
  if (len) memcpy(lean_sarray_cptr(input), bytes, len);
  lean_object *reply = streaming == HTTP1_STREAM ? web_http1_lean_stream_step(state, input, action)
                    : streaming == HTTP2_COMPLETE ? web_http2_lean_receive(state, input, (uint8_t)action)
                    : web_http1_lean_receive(state, input, (uint8_t)action);
  return copy_reply(reply, &exchange->state, &exchange->read_limit, body, body_len);
}

char *web_http1_receive(web_http1 *exchange, const uint8_t *bytes,
                       uint32_t len, uint32_t eof, uint8_t **body, uint32_t *body_len) {
  return step_exchange(exchange, bytes, len, eof, HTTP1_COMPLETE, body, body_len);
}

char *web_http1_stream_step(web_http1 *exchange, const uint8_t *bytes,
                           uint32_t len, uint32_t action, uint8_t **body, uint32_t *body_len) {
  return step_exchange(exchange, bytes, len, action, HTTP1_STREAM, body, body_len);
}

char *web_http2_receive(web_http1 *exchange, const uint8_t *bytes,
                       uint32_t len, uint32_t eof, uint8_t **body, uint32_t *body_len) {
  return step_exchange(exchange, bytes, len, eof, HTTP2_COMPLETE, body, body_len);
}

void web_http1_free(web_http1 *exchange) {
  if (!exchange) return;
  if (exchange->state) lean_dec(exchange->state);
  free(exchange);
}
