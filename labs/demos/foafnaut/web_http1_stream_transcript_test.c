/* Independent test for the opt-in streaming ABI with a focused Lean link. */
#include "web_http1.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef FOAFNAUT_HTTP1_STANDALONE
void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);

int web_http1_runtime_ready(void) {
  static int started;
  if (!started) {
    lean_initialize_runtime_module();
    lean_io_mark_end_initialization();
    started = 1;
  }
  return 1;
}

void web_render_free(char *value) { free(value); }
#else
extern void web_render_free(char *value);
#endif

static const char wire[] =
  "{\"id\":12,\"method\":\"POST\",\"url\":\"https://fixture.example:8443/fixture?ok=1#omit\","
  "\"headers\":[],\"bodyBase64\":\"AP8=\",\"address\":\"93.184.216.34\",\"port\":8443}";

static web_http1 *stream_begin(uint32_t body_limit) {
  web_http1 *exchange = NULL;
  uint8_t *request = NULL;
  uint32_t length = 0;
  char *meta = web_http1_stream_start(wire, body_limit, &exchange, &request, &length);
  assert(meta && strstr(meta, "\"state\":\"send\"") && exchange && request && length);
  web_render_free(meta);
  assert(length >= 2);
  char *head = malloc(length - 1);
  assert(head);
  memcpy(head, request, length - 2);
  head[length - 2] = '\0';
  assert(strstr(head, "\r\nUser-Agent: Foafnaut (https://github.com/danbri/factoidal)\r\n"));
  free(head);
  web_render_free((char *)request);
  return exchange;
}

static void stream_test(void) {
  static const uint8_t first[] = "HTTP/1.1 103 Early Hints\r\n\r\n"
    "HTTP/1.1 200 OK\r\nContent-Disposition: attachment; filename=out.bin\r\n"
    "Content-Length: 4\r\n\r\n\0\377";
  static const uint8_t last[] = {42, 0};
  uint8_t *body = NULL;
  uint32_t length = 0;
  web_http1 *stream = stream_begin(4);
  char *meta = web_http1_stream_step(stream, first, sizeof first - 1,
                                    WEB_HTTP1_STREAM_RECEIVE, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"headers\"") && strstr(meta, "\"status\":200"));
  assert(strstr(meta, "attachment; filename=out.bin") && !body && length == 0);
  web_render_free(meta);
  web_http1 *cancelled = stream_begin(4);
  meta = web_http1_stream_step(cancelled, first, sizeof first - 1,
                              WEB_HTTP1_STREAM_RECEIVE, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"headers\"") && !body && length == 0);
  web_render_free(meta);
  web_http1_free(cancelled);

  meta = web_http1_stream_step(stream, NULL, 0, WEB_HTTP1_STREAM_DRAIN, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"body\"") && length == 2 && body);
  assert(body[0] == 0 && body[1] == 255);
  web_render_free(meta);
  web_render_free((char *)body);
  meta = web_http1_stream_step(stream, NULL, 0, WEB_HTTP1_STREAM_DRAIN, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"needBytes\"") && !body && length == 0);
  web_render_free(meta);
  meta = web_http1_stream_step(stream, last, sizeof last, WEB_HTTP1_STREAM_RECEIVE, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"body\"") && length == 2 && body);
  assert(memcmp(body, last, length) == 0);
  web_render_free(meta);
  web_render_free((char *)body);
  meta = web_http1_stream_step(stream, NULL, 0, WEB_HTTP1_STREAM_DRAIN, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"complete\"") && !body && length == 0);
  web_render_free(meta);
  web_http1_free(stream);

  web_http1 *invalid = stream_begin(4);
  meta = web_http1_stream_step(invalid, NULL, 0, WEB_HTTP1_STREAM_DRAIN, &body, &length);
  assert(meta && strstr(meta, "out of order") && !body && length == 0);
  web_render_free(meta);
  meta = web_http1_stream_step(invalid, first, sizeof first - 1,
                              WEB_HTTP1_STREAM_RECEIVE, &body, &length);
  assert(meta && strstr(meta, "closed") && !body && length == 0);
  web_render_free(meta);
  web_http1_free(invalid);

  web_http1 *oversize = stream_begin(1);
  meta = web_http1_stream_step(oversize, first, sizeof first - 1,
                              WEB_HTTP1_STREAM_RECEIVE, &body, &length);
  assert(meta && strstr(meta, "\"state\":\"headers\"") && !body && length == 0);
  web_render_free(meta);
  meta = web_http1_stream_step(oversize, NULL, 0, WEB_HTTP1_STREAM_DRAIN, &body, &length);
  assert(meta && strstr(meta, "bodyLimit") && !body && length == 0);
  web_render_free(meta);
  web_http1_free(oversize);
}

int main(void) {
  stream_test();
  puts("PASS: streaming HTTP ABI transcript and exchange lifetime");
  return 0;
}
