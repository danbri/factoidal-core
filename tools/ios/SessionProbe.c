#include <stdint.h>
#include <stdio.h>

typedef struct web_session web_session;
extern web_session *web_session_new(void);
extern char *web_session_call(web_session *, const char *, const char *, uint32_t, uint32_t);
extern void web_session_free(web_session *);
extern void web_render_free(char *);

int main(void) {
    web_session *session = web_session_new();
    if (!session) {
        fputs("Could not create a BubblePopKit session\n", stderr);
        return 1;
    }

    char *reply = web_session_call(session, "<p>Foafnaut</p>", "{}", 200, 100);
    int status = reply ? 0 : 1;
    if (reply) {
        puts(reply);
        web_render_free(reply);
    } else {
        fputs("BubblePopKit returned no reply\n", stderr);
    }
    web_session_free(session);
    return status;
}
