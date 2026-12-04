// Test of BubblePopMemory.h (memory of the process by owner). Needs Foundation and Mach only;
// runs on a Mac:
//   clang -fobjc-arc -framework Foundation tools/ios/test_memory_owners.m -o OUT && OUT
// It does not call BubblePopTagMimallocMemory (no mimalloc here). It maps 64 MB with the tag of
// mimalloc and writes it, and checks that the walk puts it in leanHeap; it mallocs 64 MB and writes
// it, and checks that malloc grows. Prints one line per check and "N pass, M fail (out of T)";
// exit 1 when a check fails.
#import <Foundation/Foundation.h>
#import <sys/mman.h>
#import <string.h>
#import <stdlib.h>
#import "BubblePopMemory.h"

static int passed, failed;

static void check(const char *what, BOOL ok) {
    printf("%s %s\n", ok ? "PASS" : "FAIL", what);
    if (ok) passed++; else failed++;
}

int main(void) {
    @autoreleasepool {
        check("the mimalloc tag is in mimalloc's range 100 to 255",
              kBubblePopMimallocTag >= 100 && kBubblePopMimallocTag <= 255);
        check("tag 240 is leanHeap", [BubblePopMemoryGroup(kBubblePopMimallocTag) isEqual:@"leanHeap"]);
        check("malloc tags are malloc", [BubblePopMemoryGroup(VM_MEMORY_MALLOC_SMALL) isEqual:@"malloc"] &&
              [BubblePopMemoryGroup(VM_MEMORY_MALLOC_NANO) isEqual:@"malloc"]);
#ifdef VM_MEMORY_IOACCELERATOR
        check("IOAccelerator is gpuMapped (and is tag 100, mimalloc's default)",
              [BubblePopMemoryGroup(VM_MEMORY_IOACCELERATOR) isEqual:@"gpuMapped"] && VM_MEMORY_IOACCELERATOR == 100);
#endif
        check("an unknown tag is other", [BubblePopMemoryGroup(239) isEqual:@"other"]);

        NSDictionary<NSString *, NSNumber *> *before = BubblePopMemoryOwners();
        check("the walk answers", before != nil && before[@"regions"].unsignedIntValue > 0);
        size_t bytes = 64u << 20;
        void *tagged = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON,
                            VM_MAKE_TAG(kBubblePopMimallocTag), 0);
        check("a tagged map", tagged != MAP_FAILED);
        if (tagged != MAP_FAILED) memset(tagged, 1, bytes);
        char *heap = malloc(bytes);
        if (heap) memset(heap, 1, bytes);
        NSDictionary<NSString *, NSNumber *> *after = BubblePopMemoryOwners();
        double lean = after[@"leanHeap"].doubleValue - before[@"leanHeap"].doubleValue;
        double sys = after[@"malloc"].doubleValue - before[@"malloc"].doubleValue;
        printf("leanHeap +%.1f MB, malloc +%.1f MB, walk %.2f ms, %u regions\n", lean, sys,
               after[@"walkMs"].doubleValue, after[@"regions"].unsignedIntValue);
        check("64 MB with the mimalloc tag is in leanHeap (60 to 68 MB)", lean >= 60 && lean <= 68);
        check("64 MB of malloc is in malloc (60 to 68 MB)", sys >= 60 && sys <= 68);
        check("mappedMb is the sum of the groups", ({
            double sum = 0;
            for (NSString *k in after)
                if (![k isEqual:@"mappedMb"] && ![k isEqual:@"regions"] && ![k isEqual:@"walkMs"])
                    sum += after[k].doubleValue;
            fabs(sum - after[@"mappedMb"].doubleValue) < 1.0; }));
        check("the walk takes under 50 ms", after[@"walkMs"].doubleValue < 50);
        if (tagged != MAP_FAILED) munmap(tagged, bytes);
        free(heap);
    }
    printf("%d pass, %d fail (out of %d)\n", passed, failed, passed + failed);
    return failed == 0 ? 0 : 1;
}
