// CPU time of the process by thread group, for the one-second records of BubblePopView
// (tools/ios/BubblePopView.m, launch argument -BubblePopThreadCpu 1). Foundation and Mach only, so
// that tools/ios/test_thread_cpu.m can check it on a Mac with no UIKit and no engine.
// Tracking: https://github.com/danbri/factoidal-core/issues/1381 (frame path): the CPU time outside
// the frame path (740 to 880 ms of process CPU each second on the phone, build 10, of which the
// engine calls were about 132 ms).
//
// Method. task_threads lists the threads of the task. For each thread, thread_info gives
// THREAD_IDENTIFIER_INFO (the thread id, stable for the life of the thread) and
// THREAD_EXTENDED_INFO (user and system time in ns, and the pthread name). The state keeps the
// last total of each thread id; a record gets the increase since the previous call. A thread that
// started in the period counts from its start. A thread that ended in the period is not in the
// list, so its time in the period is lost: `sum` can be lower than `process` (getrusage of the
// process for the same period). Every thread port and the list are given back (mach_port_deallocate,
// vm_deallocate) on each call.
//
// Groups (each thread is in one group; the first rule that matches decides):
//   main     the main thread (its id is read with pthread_main_np at the first call on it).
//   sound    a name that contains "AURemoteIO", "AudioIO" or "audio" (Core Audio's render thread,
//            the sink of formal/lean4/ffi/audio_sink.c).
//   gpu      a name that contains "Metal", "wgpu", "CoreAnimation", "com.apple.coreanimation",
//            "gpu" or "IOAccel".
//   unnamed  a thread with no name. The Lean runtime's task threads have no name, so the Lean
//            engine's work off the main thread is here, with other threads that have no name.
//   named    every other thread with a name; `top` lists the three named threads that used the
//            most CPU in the period, by name.
// The group rules use names only. A name is set by the code that made the thread, so the groups are
// a reading of names, not a proof of what each thread runs.
#import <Foundation/Foundation.h>
#import <mach/mach.h>
#import <pthread.h>
#include <string.h>

/// The group of a thread, from its id and name (rules above).
static inline NSString *BubblePopThreadGroup(uint64_t tid, uint64_t mainTid, const char *name) {
    if (tid == mainTid) return @"main";
    if (!name || !name[0]) return @"unnamed";
    if (strstr(name, "AURemoteIO") || strstr(name, "AudioIO") || strstr(name, "audio"))
        return @"sound";
    if (strstr(name, "Metal") || strstr(name, "wgpu") || strstr(name, "CoreAnimation") ||
        strstr(name, "com.apple.coreanimation") || strstr(name, "gpu") || strstr(name, "IOAccel"))
        return @"gpu";
    return @"named";
}

/// One walk of the threads. `last` maps a thread id to its CPU total (ms) at the previous call and
/// is updated (ids of ended threads are removed). `processMs` is the process CPU time of the same
/// period (the record's cpuMs). Gives {"main","sound","gpu","unnamed","named","sum","process"}
/// (ms, one decimal), "threads" (count), "threadsNew" (ids not in `last`), "walkUs" (time of the
/// walk) and "top" (up to three {"name","ms"} of the group "named"), or nil when task_threads fails.
static NSDictionary *BubblePopThreadCpu(NSMutableDictionary<NSNumber *, NSNumber *> *last,
                                        double processMs) {
    uint64_t start = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
    // The id of the main thread is read the first time that this function runs on the main thread
    // (pthread_main_np, public API; pthread_main_thread_np is not in the public iOS SDK). Before
    // that call no thread is in the group "main". BubblePopView.m calls this function on the main
    // thread only (readTraceOptions and the one-second record), so the first walk sets it.
    static uint64_t mainTid = 0;
    if (mainTid == 0 && pthread_main_np() != 0) pthread_threadid_np(NULL, &mainTid);
    thread_act_array_t list = NULL;
    mach_msg_type_number_t count = 0;
    if (task_threads(mach_task_self(), &list, &count) != KERN_SUCCESS) return nil;
    NSMutableDictionary<NSString *, NSNumber *> *groups = [@{@"main": @0, @"sound": @0, @"gpu": @0,
        @"unnamed": @0, @"named": @0} mutableCopy];
    NSMutableDictionary<NSNumber *, NSNumber *> *now = [NSMutableDictionary dictionary];
    NSMutableArray<NSDictionary *> *named = [NSMutableArray array];
    int fresh = 0;
    double sum = 0;
    for (mach_msg_type_number_t i = 0; i < count; i++) {
        thread_identifier_info_data_t ident;
        mach_msg_type_number_t identCount = THREAD_IDENTIFIER_INFO_COUNT;
        thread_extended_info_data_t ext;
        mach_msg_type_number_t extCount = THREAD_EXTENDED_INFO_COUNT;
        if (thread_info(list[i], THREAD_IDENTIFIER_INFO, (thread_info_t)&ident, &identCount) == KERN_SUCCESS &&
            thread_info(list[i], THREAD_EXTENDED_INFO, (thread_info_t)&ext, &extCount) == KERN_SUCCESS) {
            double total = (double)(ext.pth_user_time + ext.pth_system_time) / 1e6;
            NSNumber *key = @(ident.thread_id);
            NSNumber *before = last[key];
            if (!before) fresh++;
            double delta = total - (before ? before.doubleValue : 0);
            if (delta < 0) delta = 0;
            now[key] = @(total);
            char name[sizeof ext.pth_name + 1];
            memcpy(name, ext.pth_name, sizeof ext.pth_name);
            name[sizeof ext.pth_name] = 0;
            NSString *group = BubblePopThreadGroup(ident.thread_id, mainTid, name);
            groups[group] = @(groups[group].doubleValue + delta);
            sum += delta;
            if ([group isEqualToString:@"named"] && delta > 0)
                [named addObject:@{@"name": @(name), @"ms": @(round(delta * 10.0) / 10.0)}];
        }
        mach_port_deallocate(mach_task_self(), list[i]);
    }
    vm_deallocate(mach_task_self(), (vm_address_t)list, sizeof(thread_t) * count);
    [last removeAllObjects];
    [last addEntriesFromDictionary:now];
    [named sortUsingComparator:^NSComparisonResult(NSDictionary *a, NSDictionary *b) {
        return [b[@"ms"] compare:a[@"ms"]];
    }];
    NSMutableDictionary *out = [NSMutableDictionary dictionary];
    for (NSString *group in groups) out[group] = @(round(groups[group].doubleValue * 10.0) / 10.0);
    out[@"sum"] = @(round(sum * 10.0) / 10.0);
    out[@"process"] = @(round(processMs * 10.0) / 10.0);
    out[@"threads"] = @(count);
    out[@"threadsNew"] = @(fresh);
    out[@"walkUs"] = @((clock_gettime_nsec_np(CLOCK_UPTIME_RAW) - start) / 1000);
    out[@"top"] = [named subarrayWithRange:NSMakeRange(0, MIN((NSUInteger)3, named.count))];
    return out;
}
