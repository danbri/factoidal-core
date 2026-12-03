// Memory of the process by owner, for the records of BubblePopView (tools/ios/BubblePopView.m).
// Foundation and Mach only, so that tools/ios/test_memory_owners.m can check it on a Mac with no
// UIKit and no engine. Tracking: https://github.com/danbri/factoidal-core/issues/1381 (frame path),
// item "memory by owner".
//
// Method. The walk reads every VM region of the task (vm_region_recurse_64, submap info; mach_vm.h is not in the iOS SDK) and
// adds the resident dirty pages and the compressed (swapped out) pages of each private region to
// the group of its user tag. That sum is near the part of phys_footprint that is mapped into the
// process. The rest of phys_footprint (field "unmappedMb") is memory that the kernel charges to
// the process without a mapping: on iOS mostly GPU memory of Metal (IOAccelerator) that is not
// mapped for the CPU. The walk cannot split that rest.
//
// Groups (by user tag):
//   leanHeap    mimalloc (Lean runtime and engine objects): the tag kBubblePopMimallocTag, which
//               BubblePopTagMimallocMemory sets before the engine starts. mimalloc's own default
//               tag is 100, the same value as VM_MEMORY_IOACCELERATOR, so without the call the two
//               cannot be told apart.
//   malloc      the system malloc zones (Rust host, wgpu, Objective-C, sound decoders).
//   gpuMapped   IOAccelerator, IOSurface and IOKit regions mapped into the process.
//   coreAnimation, audio, stacks, imageData, other: as named; "other" includes __DATA of the
//               libraries and regions with no tag.
#import <Foundation/Foundation.h>
#import <mach/mach.h>
#import <mach/vm_statistics.h>

/// The tag of mimalloc's regions after BubblePopTagMimallocMemory: the first tag that macOS and
/// iOS leave to applications. mimalloc accepts 100 to 255.
static const int kBubblePopMimallocTag = VM_MEMORY_APPLICATION_SPECIFIC_1;
/// mi_option_os_tag of mimalloc v2.2.7 (the version of tools/ios/build_device_lib.py, MIMALLOC_TAG).
/// test_memory_owners.py compiles mimalloc.h and checks this value.
enum { kBubblePopMiOptionOsTag = 18 };

/// mimalloc's option setter (exported by the engine library, which links mimalloc's static.c).
extern void mi_option_set(int option, long value);

/// Tags the regions that mimalloc maps from now on with kBubblePopMimallocTag. Call it in main,
/// before the engine starts: regions mapped before the call keep tag 100 (counted as gpuMapped).
static inline void BubblePopTagMimallocMemory(void) {
    mi_option_set(kBubblePopMiOptionOsTag, kBubblePopMimallocTag);
}

/// The group of a user tag (see the list at the top of this file).
static inline NSString *BubblePopMemoryGroup(unsigned tag) {
    if ((int)tag == kBubblePopMimallocTag) return @"leanHeap";
    switch (tag) {
        case VM_MEMORY_MALLOC: case VM_MEMORY_MALLOC_SMALL: case VM_MEMORY_MALLOC_LARGE:
        case VM_MEMORY_MALLOC_HUGE: case VM_MEMORY_REALLOC: case VM_MEMORY_MALLOC_TINY:
        case VM_MEMORY_MALLOC_LARGE_REUSABLE: case VM_MEMORY_MALLOC_LARGE_REUSED:
        case VM_MEMORY_MALLOC_NANO:
#ifdef VM_MEMORY_MALLOC_MEDIUM
        case VM_MEMORY_MALLOC_MEDIUM:
#endif
            return @"malloc";
        case VM_MEMORY_IOKIT:
#ifdef VM_MEMORY_IOSURFACE
        case VM_MEMORY_IOSURFACE:
#endif
#ifdef VM_MEMORY_IOACCELERATOR
        case VM_MEMORY_IOACCELERATOR:
#endif
            return @"gpuMapped";
#ifdef VM_MEMORY_LAYERKIT
        case VM_MEMORY_LAYERKIT: return @"coreAnimation";
#endif
#ifdef VM_MEMORY_AUDIO
        case VM_MEMORY_AUDIO: return @"audio";
#endif
        case VM_MEMORY_STACK: return @"stacks";
        case VM_MEMORY_CGIMAGE: case VM_MEMORY_IMAGEIO: return @"imageData";
        default: return @"other";
    }
}

/// The groups in MB (one decimal), with "mappedMb" (their sum), "regions" (the count walked) and
/// "walkMs" (the time of the walk). nil when the first region cannot be read.
static inline NSDictionary<NSString *, NSNumber *> *BubblePopMemoryOwners(void) {
    CFAbsoluteTime start = CFAbsoluteTimeGetCurrent();
    NSMutableDictionary<NSString *, NSNumber *> *pages = [NSMutableDictionary dictionary];
    vm_address_t address = 0;
    natural_t depth = 0;
    unsigned regions = 0;
    unsigned long long total = 0;
    for (;;) {
        vm_size_t size = 0;
        vm_region_submap_info_data_64_t info;
        mach_msg_type_number_t count = VM_REGION_SUBMAP_INFO_COUNT_64;
        kern_return_t kr = vm_region_recurse_64(mach_task_self(), &address, &size, &depth,
                                                (vm_region_recurse_info_64_t)&info, &count);
        if (kr != KERN_SUCCESS) break;
        if (info.is_submap) { depth++; continue; }
        regions++;
        if (info.share_mode == SM_PRIVATE || info.share_mode == SM_COW ||
            info.share_mode == SM_PRIVATE_ALIASED
#ifdef SM_LARGE_PAGE
            || info.share_mode == SM_LARGE_PAGE
#endif
            ) {
            unsigned long long n = (unsigned long long)info.pages_dirtied + info.pages_swapped_out;
            if (n) {
                NSString *group = BubblePopMemoryGroup(info.user_tag);
                pages[group] = @(pages[group].unsignedLongLongValue + n);
                total += n;
            }
        }
        address += size;
    }
    if (regions == 0) return nil;
    double mb = (double)vm_kernel_page_size / 1048576.0;
    NSMutableDictionary<NSString *, NSNumber *> *out = [NSMutableDictionary dictionary];
    for (NSString *group in pages) out[group] = @(round(pages[group].doubleValue * mb * 10.0) / 10.0);
    out[@"mappedMb"] = @(round((double)total * mb * 10.0) / 10.0);
    out[@"regions"] = @(regions);
    out[@"walkMs"] = @(round((CFAbsoluteTimeGetCurrent() - start) * 100000.0) / 100.0);
    return out;
}
