// Differential test of leanrt_cstr_fast.cpp: lean_cstr_to_nat (fast path) against
// lean_cstr_to_nat_big (the runtime's original function), with the runtime's own equality.
// Built and run by build-leanrt-no-gmp.sh; exit 0 when every text agrees.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <string>
#include <lean/lean.h>

extern "C" lean_object * lean_cstr_to_nat_big(char const * n);
extern "C" void lean_initialize_runtime_module(void);

static int checked = 0, failed = 0;

static void check(const char * text) {
    lean_object * fast = lean_cstr_to_nat(text);
    lean_object * big = lean_cstr_to_nat_big(text);
    checked++;
    if (!lean_nat_eq(fast, big)) { failed++; fprintf(stderr, "MISMATCH for \"%s\"\n", text); }
    lean_dec(fast);
    lean_dec(big);
}

int main(void) {
    lean_initialize_runtime_module();
    const char * table[] = {
        "0", "1", "9", "10", "007", "2147483647", "2147483648", "4294967295", "4294967296",
        "9007199254740992", "9223372036854775807", "999999999999999999", "1000000000000000000",
        "18446744073709551616", "000000000000000000", "0000000000000000000", "99999999999999999",
        "123456789012345678", "1234567890123456789", "18446744073709551615", "100000000000000000000000000"
    };
    for (const char * t : table) check(t);
    uint64_t s = 0x9E3779B97F4A7C15ull;   // xorshift64, fixed seed
    for (int k = 0; k < 1000; k++) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        unsigned len = 1 + (unsigned)(s % 25);
        std::string t;
        for (unsigned j = 0; j < len; j++) {
            s ^= s << 13; s ^= s >> 7; s ^= s << 17;
            t.push_back((char)('0' + (s >> 32) % 10));
        }
        check(t.c_str());
    }
    printf("cstr_to_nat differential: %d texts, %d mismatches\n", checked, failed);
    return failed == 0 ? 0 : 1;
}
