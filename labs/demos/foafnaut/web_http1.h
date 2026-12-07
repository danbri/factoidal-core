#ifndef FOAFNAUT_WEB_HTTP1_H
#define FOAFNAUT_WEB_HTTP1_H

#include <stdint.h>

typedef struct web_http1 web_http1;

/* Use on the calling thread of an initialised native engine session, one
   call at a time. Keep that thread and the loaded engine alive until free.

   Return an owned JSON string or NULL on allocation/runtime failure.
   Free the string and every non-NULL byte output with web_render_free.
   Empty byte outputs are NULL with length zero. All output pointers
   are required. A live exchange appears only with the "send" reply. */
char *web_http1_start(const char *wire_json, uint32_t body_limit,
                     web_http1 **exchange, uint8_t **request, uint32_t *request_len);

/* Set eof to 1 only when the transport reaches EOF. EOF takes no input
   bytes. Receipt of an in-band or allocator error is terminal. */
char *web_http1_receive(web_http1 *exchange, const uint8_t *bytes,
                       uint32_t len, uint32_t eof, uint8_t **body, uint32_t *body_len);

enum web_http1_stream_action {
  WEB_HTTP1_STREAM_RECEIVE = 0,
  WEB_HTTP1_STREAM_EOF = 1,
  WEB_HTTP1_STREAM_DRAIN = 2
};

/* Opt in to the streaming effects. The start contract is identical.
   Use action 0 to supply bytes, 1 for EOF, or 2 to drain an effect.
   Only "send"/"needBytes" admit input or EOF. "headers"/"body" admit
   drain or cancellation by web_http1_free. "headers" is a final HTTP
   head with no byte output. Only "body" returns nonempty bytes (64 KiB
   maximum). "complete" has no byte output and closes the exchange. */
char *web_http1_stream_start(const char *wire_json, uint32_t body_limit,
                            web_http1 **exchange, uint8_t **request, uint32_t *request_len);
char *web_http1_stream_step(web_http1 *exchange, const uint8_t *bytes,
                           uint32_t len, uint32_t action, uint8_t **body, uint32_t *body_len);

/* HTTP/2 (RFC 9113) after TLS ALPN. web_http_codec gives Lean's codec for the
   protocol that TLS agreed ("" for none): 1 HTTP/1.1, 2 HTTP/2, 0 refuse.
   For 2, web_http2_start takes the same wire JSON as web_http1_start (with the
   address already chosen) and returns the octets to write first. web_http2_receive
   takes reads as web_http1_receive does; a "needBytes" reply may carry octets
   that the caller writes before its next read. "complete" carries the body.
   web_http1_free frees an HTTP/2 exchange too. */
uint32_t web_http_codec(const char *alpn);
char *web_http2_start(const char *wire_json, uint32_t body_limit,
                     web_http1 **exchange, uint8_t **request, uint32_t *request_len);
char *web_http2_receive(web_http1 *exchange, const uint8_t *bytes,
                       uint32_t len, uint32_t eof, uint8_t **body, uint32_t *body_len);

/* Free an aborted, failed or completed exchange on its calling thread. */
void web_http1_free(web_http1 *exchange);

#endif
