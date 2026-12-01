/* Test-only relay for the signed host's --check-file command. Calls and ownership
 * pass through unchanged. The private pipe carries only the fixture's data. */
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct web_session web_session;

enum Event { SESSION_OPEN, DOCUMENT, FONT, DECODE, SESSION_CLOSE };

static void fail(const char *reason) {
    fprintf(stderr, "host-contract relay: %s\n", reason);
    exit(125);
}

static void *symbol(const char *name) {
    static void *engine;
    if (!engine) {
        const char *path = getenv("FOAFNAUT_TRACE_ENGINE");
        if (!path) fail("missing fixture engine");
        engine = dlopen(path, RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE);
        if (!engine) fail(dlerror());
    }
    void *address = dlsym(engine, name);
    if (!address) fail(dlerror());
    return address;
}

static void write_all(int fd, const void *data, size_t size) {
    const unsigned char *next = data;
    while (size > 0) {
        ssize_t written = write(fd, next, size);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) fail("cannot write fixture receipt");
        next += written;
        size -= (size_t)written;
    }
}

static void emit(enum Event kind, uint32_t width, uint32_t height, uint32_t mode,
                 const void *data, size_t length, const char *first,
                 const char *second, const char *third, const char *answer) {
    const char *raw = getenv("FOAFNAUT_TRACE_FD");
    if (!raw) fail("missing fixture receipt descriptor");
    char *end;
    long fd = strtol(raw, &end, 10);
    if (end == raw || *end || fd < 3 || fd > INT32_MAX) fail("invalid fixture receipt descriptor");
    const void *parts[] = {data, first, second, third, answer};
    size_t sizes[] = {length, strlen(first), strlen(second), strlen(third), strlen(answer)};
    uint32_t header[] = {kind, width, height, mode, 0, 0, 0, 0, 0};
    for (size_t i = 0; i < 5; ++i) {
        if (sizes[i] > 16 * 1024 * 1024) fail("fixture field exceeds the byte limit");
        header[4 + i] = (uint32_t)sizes[i];
    }
    write_all((int)fd, header, sizeof(header));
    for (size_t i = 0; i < 5; ++i) write_all((int)fd, parts[i], sizes[i]);
}

web_session *web_session_new(void) {
    web_session *(*call)(void) = symbol(__func__);
    web_session *session = call();
    if (session) emit(SESSION_OPEN, 0, 0, 0, "", 0, "", "", "", "");
    return session;
}

void web_session_free(web_session *session) {
    void (*call)(web_session *) = symbol(__func__);
    call(session);
    emit(SESSION_CLOSE, 0, 0, 0, "", 0, "", "", "", "");
}

void web_render_free(char *answer) {
    void (*call)(char *) = symbol(__func__);
    call(answer);
}

char *web_session_call(web_session *session, const char *html, const char *request,
                       uint32_t width, uint32_t height) {
    char *(*call)(web_session *, const char *, const char *, uint32_t, uint32_t) = symbol(__func__);
    char *answer = call(session, html, request, width, height);
    emit(DOCUMENT, width, height, 0, html, strlen(html), request, "", "", answer ? answer : "");
    return answer;
}

char *web_session_font_call_bin(web_session *session, const uint8_t *bytes, uint32_t length,
                                const char *family, const char *hash, uint32_t mode) {
    char *(*call)(web_session *, const uint8_t *, uint32_t, const char *, const char *, uint32_t)
        = symbol(__func__);
    char *answer = call(session, bytes, length, family, hash, mode);
    emit(FONT, 0, 0, mode, bytes, length, family, hash, "", answer ? answer : "");
    return answer;
}

char *web_document_decode2_call_bin(const uint8_t *bytes, uint32_t length, const char *type,
                                   const char *fallback, const char *locale) {
    char *(*call)(const uint8_t *, uint32_t, const char *, const char *, const char *) = symbol(__func__);
    char *answer = call(bytes, length, type, fallback, locale);
    emit(DECODE, 0, 0, 0, bytes, length, type, fallback, locale, answer ? answer : "");
    return answer;
}
