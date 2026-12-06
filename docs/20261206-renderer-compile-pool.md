# Refill the renderer's C compile pool

The Linux native build of `8dd60bea473c31dcd65dd02120bc60e809ebed62`
showed an idle slot while an earlier, longer compile ran. With two slots,
`Generated.o` finished about 60 seconds before `Style.o`. The build log
records enqueue time, so object completion times identify the idle slot.
Build caching remains tracked in [issue 1390](https://github.com/danbri/factoidal-core/issues/1390).

The renderer now checks Bash's running and stopped jobs together when the
compile pool is full. Only registered compiler PIDs are reaped. Bash `wait`
collects their exit status in the parent shell. The first pause is 20 ms for
short jobs, followed by 100 ms pauses for longer waits. Once all compiles
are queued, blocking waits drain the remaining jobs. The build still refuses
any failed compile. Compiler flags, cache wrappers, the quoted command log
and object link order follow the existing paths.

Three Bash 5.2 synthetic runs used two slots and the actual old and new
functions. These timings measure shell scheduling, with no compiler invoked.

| Work | FIFO median | Refill median |
| --- | ---: | ---: |
| Twenty 10 ms sleeps | 165 ms | 265 ms |
| One 500 ms sleep followed by twenty 10 ms sleeps | 668 ms | 518 ms |

The regression holds the first child until the third starts. It times out
with FIFO and finishes with refill. Other controls cover a nonzero child,
both worker limits, preservation of an unrelated child's exit status and a
stopped child retaining its slot. The lightweight workflow runs the suite on
Linux and system Bash on macOS. The measured native build used the previous
scheduler. Native build speed with refill remains unmeasured.

On macOS, Apple Bash 3.2 replaced the refill fixture's asynchronous worker
with `sleep` when it ran `command sleep`, so the worker exited successfully
without writing its completion marker. Apple's `command` source reproduced
that failure when built into GNU Bash 3.2.57. The fixture now resolves the
`sleep` executable once and calls it directly.
[Apple Bash `command` implementation](https://github.com/apple-oss-distributions/bash/blob/main/bash-3.2/builtins/command.def#L148-L165)

Apple Bash also asks `waitpid` for stopped child statuses only in interactive
shells. The stopped-worker fixture now checks the OS process state with
`ps` before exercising the scheduler. A GNU Bash 3.2.57 build with Apple's
`jobs.c` reproduced the earlier setup timeout and passed the revised test.
Both compatibility fixes affect the fixture alone.
[Apple Bash child status handling](https://github.com/apple-oss-distributions/bash/blob/main/bash-3.2/jobs.c#L3005-L3014)
