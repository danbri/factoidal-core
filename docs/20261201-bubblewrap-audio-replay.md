# BubbleWrap native audio device checkpoint

The 0.38.1 Deno host passed permission and session effects to the engine.
Lean already owns activation, context operations, graph rendering, sample clock
and the thread lifecycle. BubbleWrap's native session API uses the same engine,
and freeing a session ends its audio runs. The current Rust audio check can
drive the activation and close path, but only the Mac engine had an audible
native device. Linux has used the paced null sink. [Audio design and engine boundary](https://github.com/danbri/factoidal-core/blob/fbe365f741c3e718c24a13227f087668f47e0d07/docs/designissues/2026-11-26-foafnaut-audio-plan.md).

The Linux C sink now accepts `FOAFNAUT_AUDIO_SINK=alsa` and opens the OS-selected
default PCM through libasound at runtime. The C consumer forwards interleaved
binary32 samples from the existing ring. It keeps the unwritten portion after
a short write, backs off when the device has no space, and stops retrying when
the engine pauses or closes the sink. Persistent transport failure stops
consumption and refuses further writes. A pause drops any samples queued at
the device and the device is prepared again before resume. There is no new
ordinary page work, no default change and no dynamic library lookup when ALSA
is unselected. The compile-time device-disabled and Wasm paths do not open it.
[ALSA PCM interface](https://www.alsa-project.org/alsa-doc/alsa-lib/group___p_c_m.html).

The standalone C fixture in `formal/lean4/ffi/audio_alsa_test.c` used the
actual arm64 Linux system libasound with an ALSA file PCM over null. It checked
no reads before submission and while paused, 1,024 bit-exact stereo frames at
the OS interface, repeated close, and refusal with no default PCM. Compile it
with `cc -std=c11 -Wall -Wextra -Werror -DL4_AUDIO_NO_LEAN -pthread
audio_sink.c audio_alsa_test.c -ldl -o alsa_pcm_test`. Set
`ALSA_CONFIG_PATH` to a configuration whose `pcm.!default` is a `type file`
PCM with `slave.pcm { type null }`, a scratch `file`, and `format "raw"`.
Run `alsa_pcm_test` with that file path. The unavailable test uses an
isolated configuration without the default PCM and argument `--unavailable`.

The installed-package check is `FOAFNAUT_AUDIO_SINK=alsa foafnaut-native-desktop
LIBWEB_RENDER --check-audio` on a matched Linux package. The fixture must confirm
activation, advancing ring reads, and close. Real speaker playback, the physical
device's latency, an x86-64 package and the matched browser replay remain
pending. The current proof boundary is Lean's existing ring and activation model.
The ALSA sink and output device are outside that model and were tested as above.
Automatic output selection, the legacy trusted autoplay CLI/Settings switch,
and the full prior WAV graph comparison remain separate parity work.
