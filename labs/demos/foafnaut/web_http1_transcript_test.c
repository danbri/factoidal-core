/* The same byte transcript can use the native engine or a focused Lean link. */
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
  "\"headers\":[[\"User-Agent\",\"fixture\"]],\"bodyBase64\":\"AP8=\",\"address\":\"93.184.216.34\",\"port\":8443}";

static web_http1 *begin(uint32_t body_limit) {
  web_http1 *exchange = NULL;
  uint8_t *request = NULL;
  uint32_t length = 0;
  char *meta = web_http1_start(wire, body_limit, &exchange, &request, &length);
  assert(meta && strstr(meta, "\"state\":\"send\"") && strstr(meta, "\"id\":12"));
  assert(strstr(meta, "\"address\":\"93.184.216.34\"") && strstr(meta, "\"port\":8443"));
  assert(strstr(meta, "\"scheme\":\"https\"") && strstr(meta, "\"tlsName\":\"fixture.example\""));
  assert(strstr(meta, "\"readLimit\":65536") && exchange && request);

  const char expected[] = "POST /fixture?ok=1 HTTP/1.1\r\n";
  assert(length > sizeof expected && memcmp(request, expected, sizeof expected - 1) == 0);
  assert(request[length - 2] == 0 && request[length - 1] == 255);
  char *head = malloc(length - 1);
  assert(head);
  memcpy(head, request, length - 2);
  head[length - 2] = '\0';
  assert(strstr(head, "\r\nHost: fixture.example:8443\r\n"));
  assert(strstr(head, "\r\nUser-Agent: fixture\r\n"));
  assert(!strstr(head, "Foafnaut ("));
  assert(strstr(head, "\r\nContent-Length: 2\r\n"));
  assert(strstr(head, "\r\nConnection: close\r\n"));
  free(head);
  web_render_free((char *)request);
  web_render_free(meta);
  return exchange;
}

int main(void) {
  web_http1 *exchange = NULL;
  uint8_t *bytes = NULL;
  uint32_t length = 0;
  char *meta = web_http1_start(
    "{\"id\":4,\"method\":\"GET\",\"url\":\"https://fixture.example/\",\"resolve\":true,\"headers\":[]}",
    4096, &exchange, &bytes, &length);
  assert(meta && strstr(meta, "\"state\":\"resolve\"") && strstr(meta, "\"id\":4"));
  assert(strstr(meta, "\"host\":\"fixture.example\"") && strstr(meta, "\"port\":443"));
  assert(!exchange && !bytes && length == 0);
  web_render_free(meta);

  meta = web_http1_start(
    "{\"id\":4,\"method\":\"GET\",\"url\":\"https://fixture.example/\","
    "\"address\":\"93.184.216.34\",\"port\":80,\"headers\":[]}",
    4096, &exchange, &bytes, &length);
  assert(meta && strstr(meta, "\"error\":") && !exchange && !bytes && length == 0);
  web_render_free(meta);

  web_http1 *completed = begin(2);
  web_http1 *truncated = begin(4096);
  static const char head[] = "HTTP/1.1 200 OK\r\nSet-Cookie: a=1\r\nX-Middle: x\r\n"
                            "Set-Cookie: b=2\r\nContent-Length: 2\r\n\r\n";
  meta = web_http1_receive(completed, (const uint8_t *)head, sizeof head - 1, 0, &bytes, &length);
  assert(meta && strstr(meta, "\"state\":\"needBytes\"") && !bytes && length == 0);
  web_render_free(meta);

  meta = web_http1_receive(truncated, (const uint8_t *)head, sizeof head - 1, 0, &bytes, &length);
  assert(meta && strstr(meta, "\"state\":\"needBytes\"") && !bytes && length == 0);
  web_render_free(meta);
  meta = web_http1_receive(truncated, NULL, 0, 1, &bytes, &length);
  assert(meta && strstr(meta, "\"error\":") && strstr(meta, "truncated") && !bytes && length == 0);
  web_render_free(meta);
  web_http1_free(truncated);

  const uint8_t binary[] = {0, 255};
  meta = web_http1_receive(completed, binary, sizeof binary, 0, &bytes, &length);
  assert(meta && strstr(meta, "\"state\":\"complete\"") && strstr(meta, "\"status\":200"));
  assert(strstr(meta, "[\"set-cookie\",\"a=1\"],[\"x-middle\",\"x\"],[\"set-cookie\",\"b=2\"]"));
  assert(length == sizeof binary && bytes && memcmp(bytes, binary, length) == 0);
  web_render_free(meta);
  web_render_free((char *)bytes);

  meta = web_http1_receive(completed, NULL, 0, 0, &bytes, &length);
  assert(meta && strstr(meta, "\"error\":") && !bytes && length == 0);
  web_render_free(meta);
  web_http1_free(completed);

  web_http1 *oversize = begin(4096);
  const uint32_t oversized_len = 65537;
  uint8_t *oversized = calloc(oversized_len, 1);
  assert(oversized);
  meta = web_http1_receive(oversize, oversized, oversized_len, 0, &bytes, &length);
  assert(meta && strstr(meta, "\"error\":") && !bytes && length == 0);
  free(oversized);
  web_render_free(meta);
  web_http1_free(oversize);

  web_http1_free(begin(4096));
  puts("PASS: native HTTP wire ABI transcript and exchange lifetime");
  return 0;
}
