// Mac check of BubblePopThreads.h (run by tools/ios/test_thread_cpu.py when clang with Foundation
// is there): a named thread that spins for about 300 ms shows in "named" and in "top", the main
// thread's spin shows in "main", and the sum is not more than the process time plus 5 ms.
#import "BubblePopThreads.h"
#include <stdio.h>
#include <sys/resource.h>

static double processMs(void) {
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    return (double)(u.ru_utime.tv_sec + u.ru_stime.tv_sec) * 1000.0 +
        (double)(u.ru_utime.tv_usec + u.ru_stime.tv_usec) / 1000.0;
}

static void spin(double ms) {
    uint64_t end = clock_gettime_nsec_np(CLOCK_UPTIME_RAW) + (uint64_t)(ms * 1e6);
    volatile uint64_t x = 0;
    while (clock_gettime_nsec_np(CLOCK_UPTIME_RAW) < end) x++;
}

static void *busy(void *arg) {
    (void)arg;
    pthread_setname_np("bubblepop.test.busy");
    spin(300);
    sleep(2);
    return NULL;
}

int main(void) {
    @autoreleasepool {
        int fail = 0;
        NSMutableDictionary<NSNumber *, NSNumber *> *last = [NSMutableDictionary dictionary];
        BubblePopThreadCpu(last, 0);
        double p0 = processMs();
        pthread_t t;
        pthread_create(&t, NULL, busy, NULL);
        spin(200);
        usleep(400000);
        NSDictionary *r = BubblePopThreadCpu(last, processMs() - p0);
        printf("%s\n", r.description.UTF8String);
        if (!r) { printf("FAIL no record\n"); return 1; }
        if ([r[@"named"] doubleValue] < 250) { printf("FAIL named %.1f < 250\n", [r[@"named"] doubleValue]); fail = 1; }
        if ([r[@"main"] doubleValue] < 150) { printf("FAIL main %.1f < 150\n", [r[@"main"] doubleValue]); fail = 1; }
        NSArray *top = r[@"top"];
        if (top.count < 1 || ![top[0][@"name"] isEqualToString:@"bubblepop.test.busy"]) {
            printf("FAIL top[0] is not the busy thread\n"); fail = 1;
        }
        if ([r[@"sum"] doubleValue] > [r[@"process"] doubleValue] + 5) {
            printf("FAIL sum %.1f > process %.1f + 5\n", [r[@"sum"] doubleValue], [r[@"process"] doubleValue]);
            fail = 1;
        }
        if ([r[@"threadsNew"] intValue] < 1) { printf("FAIL threadsNew < 1\n"); fail = 1; }
        pthread_join(t, NULL);
        printf(fail ? "FAIL\n" : "PASS\n");
        return fail;
    }
}
