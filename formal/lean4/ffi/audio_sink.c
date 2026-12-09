/* audio_sink.c — the audio output of the web engine: a ring of binary32 frames and one consumer.
 *
 * Realises the `@[extern "l4_audio_*"]` opaques of formal/lean4/L4Factoidal/WebAudio/Sink.lean.
 * Design record: docs/designissues/2026-11-26-foafnaut-audio-plan.md, section 13 (issue
 * https://github.com/danbri/factoidal-core/issues/1169). The ring is audio_ring.h and follows
 * the state machine of formal/lean4/L4Factoidal/WebAudio/Ring.lean (theorems there: invariant,
 * frames read in order and once, silence and under-run count, no overwrite).
 *
 * The rule of this file: the C decides nothing about the audio. It copies frames, counts them and
 * keeps time. Every sample value comes from Lean (the rendering task); the C converts binary64 to
 * binary32 and nothing else.
 *
 * Consumers, chosen by a spec string:
 *   null       a thread of the sink takes 256 frames per period, at the sample rate, and drops
 *              them. The period deadlines are absolute (CLOCK_MONOTONIC), so the pace does not drift.
 *   wav:PATH   as `null`, and the taken frames, silence included, go to PATH as a WAVE_FORMAT_IEEE_FLOAT
 *              32-bit WAV file; the sizes in the header are patched when the sink closes. For tests.
 *   coreaudio  macOS: the default output unit; iOS and iPadOS: the RemoteIO unit (section "The
 *              coreaudio consumer" below). Built only on Apple systems without L4_AUDIO_NO_DEVICE;
 *              elsewhere it answers "no CoreAudio consumer in this build".
 *   alsa       Linux, explicitly selected: interleaved binary32 PCM to the ALSA default device.
 *              libasound is opened only when this sink is requested.
 *   aaudio     Android: an AAudio output stream (section "The aaudio consumer" below; issue
 *              https://github.com/danbri/factoidal-core/issues/1528). libaaudio is opened only
 *              when this sink is requested, so the library links nothing new. The Android host
 *              selects it with FOAFNAUT_AUDIO_SINK=aaudio. Built only on Android without
 *              L4_AUDIO_NO_DEVICE; elsewhere it answers "no AAudio consumer in this build".
 * A paused consumer takes nothing and counts no under-run. Neither does a consumer before the
 * first write: it waits (sleeping) until frames written > 0 and starts its period clock then, so
 * the time between open and the first render quantum is not an under-run. (The CoreAudio consumer
 * does the same: it starts the output unit at the first write.) Ring.lean has no time and is
 * unchanged by this rule.
 *
 * The Wasm build has no audio output: every open fails ("no audio output in the Wasm build") and
 * no thread symbol is used.
 *
 * Named assumption of the macOS consumer, for every path that uses it: "CoreAudio plays the
 * frames it is given, in order, at the device rate".
 * With ALSA, subsequent playback and any device conversion are likewise properties of the
 * selected default PCM. Named assumption of the Android consumer: "AAudio plays the frames it is
 * given, in order, at the stream rate".
 */
#if !defined(__APPLE__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "audio_ring.h"

#ifndef L4_AUDIO_NO_LEAN
#include <lean/lean.h>
#endif

#ifndef __EMSCRIPTEN__
#include <pthread.h>
#include <time.h>
#endif
#if defined(__APPLE__) && !defined(__EMSCRIPTEN__)
#include <pthread/qos.h>
#endif

#if defined(__APPLE__) && !defined(L4_AUDIO_NO_DEVICE) && !defined(__EMSCRIPTEN__)
#include <TargetConditionals.h>
#include <AudioToolbox/AudioToolbox.h>
#if TARGET_OS_IPHONE
/* iOS has no AudioObject device API: the embedder (BubblePopView) reads its AVAudioSession and
   gives the rate and the output latency in FOAFNAUT_AUDIO_RATE and FOAFNAUT_AUDIO_LATENCY. */
#define L4_COREAUDIO_IOS 1
#else
#include <CoreAudio/CoreAudio.h>
#endif
#define L4_HAVE_COREAUDIO 1
#endif

#if defined(__linux__) && !defined(__ANDROID__) && !defined(L4_AUDIO_NO_DEVICE) && !defined(__EMSCRIPTEN__)
#include <dlfcn.h>
#include <errno.h>
#define L4_HAVE_ALSA 1
#endif

#if defined(__ANDROID__) && !defined(L4_AUDIO_NO_DEVICE) && !defined(__EMSCRIPTEN__)
#include <dlfcn.h>
#include <aaudio/AAudio.h>
#define L4_HAVE_AAUDIO 1
#endif

#define L4_PERIOD_FRAMES 256u

enum { SINK_NULL = 0, SINK_WAV = 1, SINK_COREAUDIO = 2, SINK_ALSA = 3, SINK_AAUDIO = 4 };

#ifdef L4_HAVE_AAUDIO
/* libaaudio, loaded at the first aaudio open (NDK API 26 and later; the app's minimum is 29). */
struct aaudio_api {
  void *library;
  __typeof__(&AAudio_createStreamBuilder) create_builder;
  __typeof__(&AAudioStreamBuilder_setFormat) set_format;
  __typeof__(&AAudioStreamBuilder_setChannelCount) set_channels;
  __typeof__(&AAudioStreamBuilder_setSampleRate) set_rate;
  __typeof__(&AAudioStreamBuilder_setPerformanceMode) set_performance;
  __typeof__(&AAudioStreamBuilder_setSharingMode) set_sharing;
  __typeof__(&AAudioStreamBuilder_setDataCallback) set_data_callback;
  __typeof__(&AAudioStreamBuilder_setErrorCallback) set_error_callback;
  __typeof__(&AAudioStreamBuilder_openStream) open_stream;
  __typeof__(&AAudioStreamBuilder_delete) delete_builder;
  __typeof__(&AAudioStream_requestStart) start;
  __typeof__(&AAudioStream_requestPause) pause;
  __typeof__(&AAudioStream_requestStop) stop;
  __typeof__(&AAudioStream_close) close;
  __typeof__(&AAudioStream_getSampleRate) get_rate;
  __typeof__(&AAudioStream_getChannelCount) get_channels;
  __typeof__(&AAudioStream_getFramesPerBurst) get_burst;
  __typeof__(&AAudioStream_setBufferSizeInFrames) set_buffer;
  __typeof__(&AAudioStream_getBufferSizeInFrames) get_buffer;
  __typeof__(&AAudioStream_getBufferCapacityInFrames) get_capacity;
  __typeof__(&AAudioStream_getXRunCount) get_xruns;
};
#endif

#ifdef L4_HAVE_ALSA
typedef struct _snd_pcm alsa_pcm;
struct alsa_output {
  void *library;
  alsa_pcm *pcm;
  int (*open)(alsa_pcm **, const char *, int, int);
  int (*close)(alsa_pcm *);
  int (*set_params)(alsa_pcm *, int, int, unsigned int, unsigned int, int, unsigned int);
  int (*format_value)(const char *);
  long (*writei)(alsa_pcm *, const void *, unsigned long);
  int (*prepare)(alsa_pcm *);
  int (*drop)(alsa_pcm *);
  int prepared;
  _Atomic int failed;
};
#endif

struct l4_sink {
  l4_ring ring;
  double rate;
  int kind;
  _Atomic int paused;
  _Atomic int stop;
  _Atomic int closed;
  int thread_started;
  _Atomic int writer_qos;         /* qos_class_self() of the writer at its last write (Apple), else 0 */
#ifdef L4_HAVE_ALSA
  struct alsa_output alsa;
#endif
#ifdef L4_HAVE_AAUDIO
  AAudioStream *aa_stream;        /* NULL for the other kinds */
  int aa_running;                 /* touched by the writer thread only (write, pause, close) */
  _Atomic int aa_lost;            /* the error callback ran: the device went away (reopened at a write) */
  double aa_latency_frames;       /* the stream's buffer, in frames */
  uint32_t aa_reopens;
  /* Written on AAudio's callback thread, read by l4_sink_counters (issue 1528). */
  _Atomic int32_t aa_buffer;      /* the buffer size now (frames) */
  _Atomic int32_t aa_burst;
  int32_t aa_capacity;            /* set at open, before the stream starts */
  int32_t aa_xruns_seen;          /* callback thread only: the stream's count at the last look */
  _Atomic uint64_t aa_xruns;      /* under-runs of the closed streams plus those of this stream */
  uint64_t aa_xruns_closed;       /* writer thread only: the count of the streams closed before */
  _Atomic uint64_t aa_late;
  _Atomic uint64_t aa_callbacks;
  uint64_t aa_last_ns;            /* callback thread only */
#endif
  FILE *wav;
  uint64_t wav_frames;
  float *scratch;                 /* L4_PERIOD_FRAMES * channels */
#ifndef __EMSCRIPTEN__
  pthread_t thread;
#endif
#ifdef L4_HAVE_COREAUDIO
  AudioComponentInstance unit;    /* the default output unit; NULL for the other kinds */
  int unit_running;               /* touched by the writer thread only (write, pause, close) */
  double latency_frames;          /* device latency, safety offset and buffer, at the sink's rate */
#endif
};

static void set_err(char *err, size_t errlen, const char *msg) {
  if (err != NULL && errlen > 0) snprintf(err, errlen, "%s", msg);
}

/* ---- The `coreaudio` consumer (macOS): the default output unit. ----
 *
 * Apple's C API only (AudioToolbox and CoreAudio frameworks): AudioComponentFindNext and
 * AudioComponentInstanceNew make the default output unit (kAudioUnitSubType_DefaultOutput, which
 * follows the person's chosen output device); its input takes interleaved binary32 frames at the
 * sink's rate (the unit converts to the device's rate and layout); its render callback
 * (AURenderCallback) runs on CoreAudio's real-time thread and copies frames from the ring with
 * l4_ring_read, which gives silence for what is missing and counts an under-run. The callback takes
 * no lock, allocates nothing and does not call Lean.
 *
 * The unit starts at the first write (no under-run is counted before the rendering task has
 * written), stops when the sink is paused, and is disposed of when the sink closes.
 * AudioOutputUnitStop returns when the device has stopped calling the callback, so the ring is
 * freed after it.
 *
 * Named assumption, for every path that uses this consumer: "CoreAudio plays the frames it is
 * given, in order, at the device rate".
 */
#ifdef L4_HAVE_COREAUDIO

static OSStatus ca_render(void *refcon, AudioUnitRenderActionFlags *flags, const AudioTimeStamp *stamp,
                          UInt32 bus, UInt32 frames, AudioBufferList *io) {
  (void)stamp;
  (void)bus;
  l4_sink *s = (l4_sink *)refcon;
  if (io == NULL || io->mNumberBuffers < 1 || io->mBuffers[0].mData == NULL) return noErr;
  float *out = (float *)io->mBuffers[0].mData;
  UInt32 bytes = io->mBuffers[0].mDataByteSize;
  UInt32 room = bytes / (UInt32)(sizeof(float) * s->ring.channels);
  UInt32 n = frames < room ? frames : room;
  if (atomic_load_explicit(&s->paused, memory_order_acquire)) {
    memset(out, 0, bytes);
    *flags |= kAudioUnitRenderAction_OutputIsSilence;
    return noErr;
  }
  l4_ring_read(&s->ring, out, n);
  return noErr;
}

#ifdef L4_COREAUDIO_IOS
/* The rate is FOAFNAUT_AUDIO_RATE (l4_audio_device_info_c reads it), so 0 here. */
static double ca_device_rate(void) { return 0; }

/* FOAFNAUT_AUDIO_LATENCY (seconds: AVAudioSession outputLatency plus IOBufferDuration, set by
   the embedder), else the unit's own latency property, in frames at `rate`. */
static double ca_latency_frames_of(AudioComponentInstance u, double rate) {
  const char *env = getenv("FOAFNAUT_AUDIO_LATENCY");
  if (env != NULL) {
    double v = strtod(env, NULL);
    if (v >= 0 && v < 2.0) return v * rate;
  }
  Float64 lat = 0;
  UInt32 n = (UInt32)sizeof lat;
  if (u == NULL || AudioUnitGetProperty(u, kAudioUnitProperty_Latency, kAudioUnitScope_Global, 0, &lat, &n) != noErr) return 0;
  return lat > 0 && lat < 2.0 ? lat * rate : 0;
}
#else
static OSStatus ca_get(AudioObjectID obj, AudioObjectPropertySelector sel, AudioObjectPropertyScope scope,
                       void *out, UInt32 size) {
  /* Element 0 is kAudioObjectPropertyElementMain (macOS 12; ElementMaster before it). */
  AudioObjectPropertyAddress a = { sel, scope, 0 };
  UInt32 n = size;
  return AudioObjectGetPropertyData(obj, &a, 0, NULL, &n, out);
}

static AudioObjectID ca_default_device(void) {
  AudioObjectID dev = kAudioObjectUnknown;
  if (ca_get(kAudioObjectSystemObject, kAudioHardwarePropertyDefaultOutputDevice,
             kAudioObjectPropertyScopeGlobal, &dev, (UInt32)sizeof dev) != noErr)
    return kAudioObjectUnknown;
  return dev;
}

/* The default output device's nominal sample rate; 0 when it can not be read. */
static double ca_device_rate(void) {
  AudioObjectID dev = ca_default_device();
  Float64 r = 0;
  if (dev == kAudioObjectUnknown ||
      ca_get(dev, kAudioDevicePropertyNominalSampleRate, kAudioObjectPropertyScopeGlobal, &r, (UInt32)sizeof r) != noErr)
    return 0;
  return (double)r;
}

/* The device's latency, safety offset and buffer size, in frames at `rate`. */
static double ca_latency_frames(double rate) {
  AudioObjectID dev = ca_default_device();
  if (dev == kAudioObjectUnknown) return 0;
  UInt32 lat = 0, safety = 0, buf = 0;
  if (ca_get(dev, kAudioDevicePropertyLatency, kAudioObjectPropertyScopeOutput, &lat, (UInt32)sizeof lat) != noErr) lat = 0;
  if (ca_get(dev, kAudioDevicePropertySafetyOffset, kAudioObjectPropertyScopeOutput, &safety, (UInt32)sizeof safety) != noErr) safety = 0;
  if (ca_get(dev, kAudioDevicePropertyBufferFrameSize, kAudioObjectPropertyScopeGlobal, &buf, (UInt32)sizeof buf) != noErr) buf = 0;
  double frames = (double)lat + (double)safety + (double)buf;
  double dev_rate = ca_device_rate();
  return dev_rate > 0 ? frames * rate / dev_rate : frames;
}

static double ca_latency_frames_of(AudioComponentInstance u, double rate) {
  (void)u;
  return ca_latency_frames(rate);
}
#endif

static void ca_fail(char *err, size_t errlen, const char *what, OSStatus st) {
  char msg[160];
  snprintf(msg, sizeof msg, "CoreAudio: %s failed (OSStatus %d)", what, (int)st);
  set_err(err, errlen, msg);
}

/* Makes and initialises the unit; it starts at the first write. 0, or -1 with the reason. */
static int ca_open(l4_sink *s, char *err, size_t errlen) {
  AudioComponentDescription d;
  memset(&d, 0, sizeof d);
  d.componentType = kAudioUnitType_Output;
#ifdef L4_COREAUDIO_IOS
  d.componentSubType = kAudioUnitSubType_RemoteIO;
#else
  d.componentSubType = kAudioUnitSubType_DefaultOutput;
#endif
  d.componentManufacturer = kAudioUnitManufacturer_Apple;
  AudioComponent comp = AudioComponentFindNext(NULL, &d);
  if (comp == NULL) { set_err(err, errlen, "CoreAudio: no default output unit"); return -1; }
  AudioComponentInstance u = NULL;
  OSStatus st = AudioComponentInstanceNew(comp, &u);
  if (st != noErr || u == NULL) { ca_fail(err, errlen, "AudioComponentInstanceNew", st); return -1; }
  AudioStreamBasicDescription f;
  memset(&f, 0, sizeof f);
  f.mSampleRate = s->rate;
  f.mFormatID = kAudioFormatLinearPCM;
  f.mFormatFlags = kAudioFormatFlagIsFloat | kAudioFormatFlagIsPacked;
  f.mFramesPerPacket = 1;
  f.mChannelsPerFrame = s->ring.channels;
  f.mBitsPerChannel = 32;
  f.mBytesPerFrame = (UInt32)(sizeof(float) * s->ring.channels);
  f.mBytesPerPacket = f.mBytesPerFrame;
  const char *what = "AudioUnitSetProperty(StreamFormat)";
  st = AudioUnitSetProperty(u, kAudioUnitProperty_StreamFormat, kAudioUnitScope_Input, 0, &f, (UInt32)sizeof f);
  if (st == noErr) {
    AURenderCallbackStruct cb;
    cb.inputProc = ca_render;
    cb.inputProcRefCon = s;
    what = "AudioUnitSetProperty(SetRenderCallback)";
    st = AudioUnitSetProperty(u, kAudioUnitProperty_SetRenderCallback, kAudioUnitScope_Input, 0, &cb, (UInt32)sizeof cb);
  }
  if (st == noErr) { what = "AudioUnitInitialize"; st = AudioUnitInitialize(u); }
  if (st != noErr) { ca_fail(err, errlen, what, st); AudioComponentInstanceDispose(u); return -1; }
  s->unit = u;
  s->latency_frames = ca_latency_frames_of(u, s->rate);
  return 0;
}

/* Starts the unit when it is not running, not paused and the ring has frames. Writer thread only. */
static void ca_start_if_ready(l4_sink *s) {
  if (s->unit == NULL || s->unit_running || atomic_load_explicit(&s->paused, memory_order_acquire)) return;
  if (atomic_load_explicit(&s->ring.written, memory_order_relaxed) == 0) return;
  if (AudioOutputUnitStart(s->unit) == noErr) s->unit_running = 1;
}

static void ca_stop(l4_sink *s) {
  if (s->unit != NULL && s->unit_running) { AudioOutputUnitStop(s->unit); s->unit_running = 0; }
}

static void ca_close(l4_sink *s) {
  if (s->unit == NULL) return;
  ca_stop(s);
  AudioUnitUninitialize(s->unit);
  AudioComponentInstanceDispose(s->unit);
  s->unit = NULL;
}

#endif /* L4_HAVE_COREAUDIO */

/* ---- The `aaudio` consumer (Android): an AAudio output stream. ----
 *
 * The NDK's C API (aaudio/AAudio.h), loaded from libaaudio.so with dlopen at the first use. The
 * stream takes interleaved binary32 frames (AAUDIO_FORMAT_PCM_FLOAT) at the sink's rate, with the
 * low-latency performance mode and shared sharing mode; its data callback runs on AAudio's
 * real-time thread and copies frames from the ring with l4_ring_read, which gives silence for
 * what is missing and counts an under-run. The callback takes no lock, allocates nothing and does
 * not call Lean. The buffer is set to two bursts (the size that the NDK's low-latency guide gives).
 *
 * The stream starts at the first write (no under-run is counted before the rendering task has
 * written), pauses when the sink is paused, and is closed when the sink closes. When the device
 * goes away (headphones out: the error callback), the next write closes the stream and opens a new
 * one on the same ring. An open fails, with the reason, when AAudio gives a rate or a channel count
 * other than the sink's: no conversion is made here.
 *
 * Named assumption, for every path that uses this consumer: "AAudio plays the frames it is given,
 * in order, at the stream rate".
 */
#ifdef L4_HAVE_AAUDIO

static struct aaudio_api g_aa;
static pthread_once_t g_aa_once = PTHREAD_ONCE_INIT;

static void aa_load(void) {
  void *lib = dlopen("libaaudio.so", RTLD_NOW | RTLD_LOCAL);
  if (lib == NULL) return;
  struct aaudio_api a;
  memset(&a, 0, sizeof a);
#define AA_SYMBOL(field, name) do { \
  void *symbol = dlsym(lib, #name); \
  if (symbol == NULL) { dlclose(lib); return; } \
  _Static_assert(sizeof a.field == sizeof symbol, "POSIX function pointer size"); \
  memcpy(&a.field, &symbol, sizeof symbol); \
} while (0)
  AA_SYMBOL(create_builder, AAudio_createStreamBuilder);
  AA_SYMBOL(set_format, AAudioStreamBuilder_setFormat);
  AA_SYMBOL(set_channels, AAudioStreamBuilder_setChannelCount);
  AA_SYMBOL(set_rate, AAudioStreamBuilder_setSampleRate);
  AA_SYMBOL(set_performance, AAudioStreamBuilder_setPerformanceMode);
  AA_SYMBOL(set_sharing, AAudioStreamBuilder_setSharingMode);
  AA_SYMBOL(set_data_callback, AAudioStreamBuilder_setDataCallback);
  AA_SYMBOL(set_error_callback, AAudioStreamBuilder_setErrorCallback);
  AA_SYMBOL(open_stream, AAudioStreamBuilder_openStream);
  AA_SYMBOL(delete_builder, AAudioStreamBuilder_delete);
  AA_SYMBOL(start, AAudioStream_requestStart);
  AA_SYMBOL(pause, AAudioStream_requestPause);
  AA_SYMBOL(stop, AAudioStream_requestStop);
  AA_SYMBOL(close, AAudioStream_close);
  AA_SYMBOL(get_rate, AAudioStream_getSampleRate);
  AA_SYMBOL(get_channels, AAudioStream_getChannelCount);
  AA_SYMBOL(get_burst, AAudioStream_getFramesPerBurst);
  AA_SYMBOL(set_buffer, AAudioStream_setBufferSizeInFrames);
  AA_SYMBOL(get_buffer, AAudioStream_getBufferSizeInFrames);
  AA_SYMBOL(get_capacity, AAudioStream_getBufferCapacityInFrames);
  AA_SYMBOL(get_xruns, AAudioStream_getXRunCount);
#undef AA_SYMBOL
  a.library = lib;
  g_aa = a;
}

static int aa_loaded(void) {
  pthread_once(&g_aa_once, aa_load);
  return g_aa.library != NULL;
}

static uint64_t aa_now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

/* Counts the callback, a late one, and the device's under-runs; grows the buffer by one burst when
 * the under-run count rose (l4_aa_next_buffer). Oboe's latency tuner makes the same calls on the
 * callback thread. */
static void aa_look(l4_sink *s, AAudioStream *st) {
  uint64_t now = aa_now_ns();
  int32_t burst = atomic_load_explicit(&s->aa_burst, memory_order_relaxed);
  atomic_fetch_add_explicit(&s->aa_callbacks, 1, memory_order_relaxed);
  if (s->aa_last_ns != 0 && burst > 0 && s->rate > 0) {
    double burst_ns = (double)burst * 1e9 / s->rate;
    if ((double)(now - s->aa_last_ns) > 2.0 * burst_ns)
      atomic_fetch_add_explicit(&s->aa_late, 1, memory_order_relaxed);
  }
  s->aa_last_ns = now;
  int32_t xruns = g_aa.get_xruns(st);
  if (xruns < 0) return;
  atomic_store_explicit(&s->aa_xruns, s->aa_xruns_closed + (uint64_t)xruns, memory_order_relaxed);
  int32_t size = atomic_load_explicit(&s->aa_buffer, memory_order_relaxed);
  int32_t next = l4_aa_next_buffer(size, burst, s->aa_capacity, s->aa_xruns_seen, xruns);
  s->aa_xruns_seen = xruns;
  if (next != size) {
    int32_t got = g_aa.set_buffer(st, next);
    if (got > 0) atomic_store_explicit(&s->aa_buffer, got, memory_order_relaxed);
  }
}

static aaudio_data_callback_result_t aa_render(AAudioStream *st, void *user, void *data, int32_t frames) {
  l4_sink *s = (l4_sink *)user;
  float *out = (float *)data;
  if (frames <= 0 || out == NULL) return AAUDIO_CALLBACK_RESULT_CONTINUE;
  aa_look(s, st);
  if (atomic_load_explicit(&s->paused, memory_order_acquire)) {
    memset(out, 0, (size_t)frames * s->ring.channels * sizeof(float));
    return AAUDIO_CALLBACK_RESULT_CONTINUE;
  }
  l4_ring_read(&s->ring, out, (uint32_t)frames);
  return AAUDIO_CALLBACK_RESULT_CONTINUE;
}

/* The device went away. The stream may not be closed on this thread (AAudio's rule): mark it. */
static void aa_error(AAudioStream *st, void *user, aaudio_result_t error) {
  (void)st;
  (void)error;
  atomic_store_explicit(&((l4_sink *)user)->aa_lost, 1, memory_order_release);
}

/* A builder with the sink's format; `rate` 0 leaves the rate to AAudio. NULL on failure. */
static AAudioStreamBuilder *aa_builder(uint32_t channels, int32_t rate) {
  AAudioStreamBuilder *b = NULL;
  if (g_aa.create_builder(&b) != AAUDIO_OK || b == NULL) return NULL;
  g_aa.set_format(b, AAUDIO_FORMAT_PCM_FLOAT);
  g_aa.set_channels(b, (int32_t)channels);
  if (rate > 0) g_aa.set_rate(b, rate);
  g_aa.set_performance(b, AAUDIO_PERFORMANCE_MODE_LOW_LATENCY);
  g_aa.set_sharing(b, AAUDIO_SHARING_MODE_SHARED);
  return b;
}

/* The rate that AAudio gives a float stereo stream with no rate asked for; 0 when none. */
static double aa_device_rate(void) {
  if (!aa_loaded()) return 0;
  AAudioStreamBuilder *b = aa_builder(2, 0);
  if (b == NULL) return 0;
  AAudioStream *st = NULL;
  aaudio_result_t r = g_aa.open_stream(b, &st);
  g_aa.delete_builder(b);
  if (r != AAUDIO_OK || st == NULL) return 0;
  double rate = (double)g_aa.get_rate(st);
  g_aa.close(st);
  return rate;
}

static void aa_fail(char *err, size_t errlen, const char *what, int value) {
  char msg[160];
  snprintf(msg, sizeof msg, "AAudio: %s (%d)", what, value);
  set_err(err, errlen, msg);
}

/* Opens the stream; it starts at the first write. 0, or -1 with the reason. */
static int aa_open(l4_sink *s, char *err, size_t errlen) {
  if (!aa_loaded()) { set_err(err, errlen, "AAudio: libaaudio.so is unavailable"); return -1; }
  int32_t rate = (int32_t)(s->rate + 0.5);
  AAudioStreamBuilder *b = aa_builder(s->ring.channels, rate);
  if (b == NULL) { set_err(err, errlen, "AAudio: no stream builder"); return -1; }
  g_aa.set_data_callback(b, aa_render, s);
  g_aa.set_error_callback(b, aa_error, s);
  AAudioStream *st = NULL;
  aaudio_result_t r = g_aa.open_stream(b, &st);
  g_aa.delete_builder(b);
  if (r != AAUDIO_OK || st == NULL) { aa_fail(err, errlen, "openStream failed", (int)r); return -1; }
  int32_t got_rate = g_aa.get_rate(st), got_channels = g_aa.get_channels(st);
  if (got_rate != rate || got_channels != (int32_t)s->ring.channels) {
    g_aa.close(st);
    char msg[160];
    snprintf(msg, sizeof msg, "AAudio: the stream has %d Hz and %d channels, not %d Hz and %u",
             (int)got_rate, (int)got_channels, (int)rate, (unsigned)s->ring.channels);
    set_err(err, errlen, msg);
    return -1;
  }
  int32_t burst = g_aa.get_burst(st);
  if (burst > 0) (void)g_aa.set_buffer(st, 2 * burst);
  int32_t buffer = g_aa.get_buffer(st);
  s->aa_latency_frames = buffer > 0 ? (double)buffer : 0;
  atomic_store_explicit(&s->aa_buffer, buffer > 0 ? buffer : 0, memory_order_relaxed);
  atomic_store_explicit(&s->aa_burst, burst > 0 ? burst : 0, memory_order_relaxed);
  s->aa_capacity = g_aa.get_capacity(st);
  s->aa_xruns_seen = 0;
  s->aa_last_ns = 0;
  s->aa_stream = st;
  s->aa_running = 0;
  atomic_store_explicit(&s->aa_lost, 0, memory_order_release);
  return 0;
}

static void aa_stop(l4_sink *s) {
  if (s->aa_stream != NULL && s->aa_running) { g_aa.pause(s->aa_stream); s->aa_running = 0; }
}

static void aa_close(l4_sink *s) {
  if (s->aa_stream == NULL) return;
  g_aa.stop(s->aa_stream);                     /* the callback has stopped when close returns */
  int32_t xruns = g_aa.get_xruns(s->aa_stream);
  if (xruns > 0) s->aa_xruns_closed += (uint64_t)xruns;
  atomic_store_explicit(&s->aa_xruns, s->aa_xruns_closed, memory_order_relaxed);
  g_aa.close(s->aa_stream);
  s->aa_stream = NULL;
  s->aa_running = 0;
}

/* Starts the stream when it is not running, not paused and the ring has frames; first opens a new
 * stream when the device went away. Writer thread only. */
static void aa_start_if_ready(l4_sink *s) {
  if (atomic_load_explicit(&s->aa_lost, memory_order_acquire)) {
    aa_close(s);
    char err[160];
    if (aa_open(s, err, sizeof err) != 0) return;
    s->aa_reopens++;
  }
  if (s->aa_stream == NULL || s->aa_running || atomic_load_explicit(&s->paused, memory_order_acquire)) return;
  if (atomic_load_explicit(&s->ring.written, memory_order_relaxed) == 0) return;
  if (g_aa.start(s->aa_stream) == AAUDIO_OK) s->aa_running = 1;
}

#endif /* L4_HAVE_AAUDIO */

void l4_audio_device_info_c(const char *spec, double out[2]) {
  double rate = 48000.0;
#ifdef L4_HAVE_COREAUDIO
  if (spec != NULL && strcmp(spec, "coreaudio") == 0) {
    double r = ca_device_rate();
    if (r >= 3000.0 && r <= 768000.0) rate = r;
  }
#endif
#ifdef L4_HAVE_AAUDIO
  if (spec != NULL && strcmp(spec, "aaudio") == 0) {
    double r = aa_device_rate();
    if (r >= 3000.0 && r <= 768000.0) rate = r;
  }
#endif
#if !defined(L4_HAVE_COREAUDIO) && !defined(L4_HAVE_AAUDIO)
  (void)spec;
#endif
  const char *env = getenv("FOAFNAUT_AUDIO_RATE");
  if (env != NULL && *env != '\0') {
    char *end = NULL;
    double v = strtod(env, &end);
    if (end != env && *end == '\0' && v >= 3000.0 && v <= 768000.0) rate = v;
  }
  out[0] = rate;
  out[1] = 2.0;
}

#ifdef __EMSCRIPTEN__

l4_sink *l4_sink_open(const char *spec, double rate, uint32_t channels, uint32_t capacity,
                      char *err, size_t errlen) {
  (void)spec; (void)rate; (void)channels; (void)capacity;
  set_err(err, errlen, "no audio output in the Wasm build");
  return NULL;
}
uint32_t l4_sink_write_f64(l4_sink *s, const double *interleaved, size_t n_values) {
  (void)s; (void)interleaved; (void)n_values;
  return 0;
}
void l4_sink_counters(l4_sink *s, double out[L4_SINK_COUNTERS]) {
  (void)s;
  memset(out, 0, L4_SINK_COUNTERS * sizeof(double));
}
void l4_sink_pause(l4_sink *s, int paused) { (void)s; (void)paused; }
void l4_sink_close(l4_sink *s) { (void)s; }
void l4_sink_free(l4_sink *s) { (void)s; }

#else /* POSIX */

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

/* Sleeps for `ns` nanoseconds; an interrupted sleep returns early and the caller's loop checks the
 * clock again. (nanosleep, not clock_nanosleep: macOS has no clock_nanosleep.) */
static void sleep_ns(uint64_t ns) {
  struct timespec rel;
  rel.tv_sec = (time_t)(ns / 1000000000ull);
  rel.tv_nsec = (long)(ns % 1000000000ull);
  nanosleep(&rel, NULL);
}

/* ---- WAV file: RIFF, fmt (18 bytes, format 3, IEEE float), fact, data. 58 bytes of header. ---- */

static void put_u16(unsigned char *p, uint32_t v) { p[0] = (unsigned char)v; p[1] = (unsigned char)(v >> 8); }
static void put_u32(unsigned char *p, uint32_t v) {
  p[0] = (unsigned char)v; p[1] = (unsigned char)(v >> 8);
  p[2] = (unsigned char)(v >> 16); p[3] = (unsigned char)(v >> 24);
}

static void wav_header(unsigned char h[58], uint32_t rate, uint32_t channels, uint64_t frames) {
  uint64_t data = frames * channels * 4u;
  if (data > 0xFFFFFFFFull - 50u) data = (0xFFFFFFFFull - 50u) & ~3ull;
  memcpy(h, "RIFF", 4); put_u32(h + 4, (uint32_t)(50u + data));
  memcpy(h + 8, "WAVE", 4);
  memcpy(h + 12, "fmt ", 4); put_u32(h + 16, 18);
  put_u16(h + 20, 3);                          /* WAVE_FORMAT_IEEE_FLOAT */
  put_u16(h + 22, channels);
  put_u32(h + 24, rate);
  put_u32(h + 28, rate * channels * 4u);
  put_u16(h + 32, channels * 4u);
  put_u16(h + 34, 32);
  put_u16(h + 36, 0);                          /* cbSize */
  memcpy(h + 38, "fact", 4); put_u32(h + 42, 4); put_u32(h + 46, (uint32_t)frames);
  memcpy(h + 50, "data", 4); put_u32(h + 54, (uint32_t)data);
}

static int wav_write_frames(FILE *f, const float *v, size_t n_values) {
  unsigned char chunk[4096];
  size_t i = 0;
  while (i < n_values) {
    size_t m = n_values - i;
    if (m > sizeof(chunk) / 4) m = sizeof(chunk) / 4;
    for (size_t j = 0; j < m; j++) {
      uint32_t bits;
      memcpy(&bits, &v[i + j], 4);
      put_u32(chunk + 4 * j, bits);            /* little-endian whatever the host */
    }
    if (fwrite(chunk, 4, m, f) != m) return -1;
    i += m;
  }
  return 0;
}

#ifdef L4_HAVE_ALSA
/* The Linux device API, loaded lazily. These enum values are from ALSA's
 * public PCM ABI. snd_pcm_format_value selects the host's binary32 byte order. */
enum { ALSA_PLAYBACK = 0, ALSA_NONBLOCK = 1, ALSA_RW_INTERLEAVED = 3 };

static void alsa_close(struct alsa_output *out) {
  if (out->pcm != NULL) {
    out->drop(out->pcm);
    out->close(out->pcm);
    out->pcm = NULL;
  }
  if (out->library != NULL) {
    dlclose(out->library);
    out->library = NULL;
  }
}

static int alsa_open(l4_sink *s, char *err, size_t errlen) {
  struct alsa_output *out = &s->alsa;
  atomic_init(&out->failed, 0);
  out->library = dlopen("libasound.so.2", RTLD_NOW | RTLD_LOCAL);
  if (out->library == NULL) {
    set_err(err, errlen, "ALSA library is unavailable");
    return -1;
  }
#define ALSA_SYMBOL(field) do { \
  void *symbol = dlsym(out->library, "snd_pcm_" #field); \
  if (symbol == NULL) goto missing; \
  _Static_assert(sizeof out->field == sizeof symbol, "POSIX function pointer size"); \
  memcpy(&out->field, &symbol, sizeof symbol); \
} while (0)
  ALSA_SYMBOL(open);
  ALSA_SYMBOL(close);
  ALSA_SYMBOL(set_params);
  ALSA_SYMBOL(format_value);
  ALSA_SYMBOL(writei);
  ALSA_SYMBOL(prepare);
  ALSA_SYMBOL(drop);
#undef ALSA_SYMBOL
  if (out->open(&out->pcm, "default", ALSA_PLAYBACK, ALSA_NONBLOCK) < 0) {
    set_err(err, errlen, "ALSA default output could not be opened");
    goto fail;
  }
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
  const int format = out->format_value("FLOAT_BE");
#else
  const int format = out->format_value("FLOAT_LE");
#endif
  if (format < 0 || out->set_params(out->pcm, format, ALSA_RW_INTERLEAVED, s->ring.channels,
                                     (unsigned int)(s->rate + 0.5), 1, 40000) < 0) {
    set_err(err, errlen, "ALSA default output refused the PCM parameters");
    goto fail;
  }
  out->prepared = 1;
  return 0;
missing:
  set_err(err, errlen, "ALSA library is missing PCM entry points");
fail:
  alsa_close(out);
  return -1;
}

static void alsa_pause(struct alsa_output *out) {
  if (out->pcm != NULL && out->prepared) {
    out->drop(out->pcm);
    out->prepared = 0;
  }
}

/* Hold the remainder of a short write until ALSA accepts it. No replacement
 * samples or channel decisions are made here. Stop and pause interrupt the
 * retry loop. A failing device stops consuming rather than changing sinks. */
static int alsa_write(l4_sink *s) {
  struct alsa_output *out = &s->alsa;
  unsigned long left = L4_PERIOD_FRAMES;
  const float *at = s->scratch;
  if (!out->prepared) {
    if (out->prepare(out->pcm) < 0) return -1;
    out->prepared = 1;
  }
  const uint64_t initial = now_ns();
  while (left > 0 && !atomic_load_explicit(&s->stop, memory_order_acquire) &&
         !atomic_load_explicit(&s->paused, memory_order_acquire)) {
    if (now_ns() - initial >= 250000000ull) return -1;
    long sent = out->writei(out->pcm, at, left);
    if (sent > 0 && (unsigned long)sent <= left) {
      left -= (unsigned long)sent;
      at += (size_t)sent * s->ring.channels;
    } else if (sent == -EPIPE || sent == -ESTRPIPE) {
      if (out->prepare(out->pcm) < 0) return -1;
      sleep_ns(1000000ull);
    } else if (sent == 0 || sent == -EAGAIN || sent == -EINTR) {
      sleep_ns(1000000ull);
    } else {
      return -1;
    }
  }
  return 0;
}
#endif

/* ---- The paced consumer thread, shared by null, WAV and ALSA. ---- */

static void *consumer_main(void *arg) {
  l4_sink *s = (l4_sink *)arg;
  const double period_ns = (double)L4_PERIOD_FRAMES * 1e9 / s->rate;
  uint64_t periods = 0;
  int wav_ok = 1;
  /* Nothing is taken and no under-run is counted before the first write: wait (sleeping, as when
   * paused) until `written > 0`, and start the period clock then. */
  while (!atomic_load_explicit(&s->stop, memory_order_acquire) &&
         atomic_load_explicit(&s->ring.written, memory_order_acquire) == 0)
    sleep_ns(500000ull);
  uint64_t base = now_ns();
  while (!atomic_load_explicit(&s->stop, memory_order_acquire)) {
    if (atomic_load_explicit(&s->paused, memory_order_acquire)) {
#ifdef L4_HAVE_ALSA
      alsa_pause(&s->alsa);
#endif
      sleep_ns(1000000ull);
      base = now_ns();                         /* no catch-up burst after a pause */
      periods = 0;
      continue;
    }
    uint64_t due = base + (uint64_t)((double)periods * period_ns);
    uint64_t t = now_ns();
    if (t < due) { sleep_ns(due - t); continue; }
    if (t - due > 1000000000ull) { base = t; periods = 0; }   /* a stall over 1 s: restart the clock */
    l4_ring_read(&s->ring, s->scratch, L4_PERIOD_FRAMES);
#ifdef L4_HAVE_ALSA
    if (s->alsa.pcm != NULL && alsa_write(s) != 0) {
      atomic_store_explicit(&s->alsa.failed, 1, memory_order_release);
      break;
    }
#endif
    if (s->wav != NULL && wav_ok) {
      if (wav_write_frames(s->wav, s->scratch, (size_t)L4_PERIOD_FRAMES * s->ring.channels) != 0) wav_ok = 0;
      else s->wav_frames += L4_PERIOD_FRAMES;
    }
    periods++;
  }
  return NULL;
}

/* ---- Open, write, counters, pause, close. ---- */

l4_sink *l4_sink_open(const char *spec, double rate, uint32_t channels, uint32_t capacity,
                      char *err, size_t errlen) {
  int kind;
  const char *path = NULL;
  if (spec == NULL) { set_err(err, errlen, "bad audio sink spec (null pointer)"); return NULL; }
  if (strcmp(spec, "null") == 0) kind = SINK_NULL;
  else if (strncmp(spec, "wav:", 4) == 0 && spec[4] != '\0') { kind = SINK_WAV; path = spec + 4; }
  else if (strcmp(spec, "coreaudio") == 0) kind = SINK_COREAUDIO;
  else if (strcmp(spec, "alsa") == 0) kind = SINK_ALSA;
  else if (strcmp(spec, "aaudio") == 0) kind = SINK_AAUDIO;
  else {
    char msg[300];
    snprintf(msg, sizeof msg, "bad audio sink spec '%.200s' (expected null, wav:PATH, coreaudio, alsa or aaudio)", spec);
    set_err(err, errlen, msg);
    return NULL;
  }
  if (!(rate >= 3000.0 && rate <= 768000.0)) { set_err(err, errlen, "sample rate outside 3000 to 768000 Hz"); return NULL; }
  if (channels < 1 || channels > 32) { set_err(err, errlen, "channels outside 1 to 32"); return NULL; }
  if (capacity < 256 || capacity > 1048576) { set_err(err, errlen, "ring capacity outside 256 to 1048576 frames"); return NULL; }
#ifndef L4_HAVE_COREAUDIO
  if (kind == SINK_COREAUDIO) { set_err(err, errlen, "no CoreAudio consumer in this build"); return NULL; }
#endif

#ifndef L4_HAVE_ALSA
  if (kind == SINK_ALSA) { set_err(err, errlen, "no ALSA consumer in this build"); return NULL; }
#endif
#ifndef L4_HAVE_AAUDIO
  if (kind == SINK_AAUDIO) { set_err(err, errlen, "no AAudio consumer in this build"); return NULL; }
#endif
  l4_sink *s = (l4_sink *)calloc(1, sizeof *s);
  if (s == NULL) { set_err(err, errlen, "out of memory"); return NULL; }
  s->rate = rate;
  s->kind = kind;
  atomic_init(&s->paused, 0);
  atomic_init(&s->stop, 0);
  atomic_init(&s->closed, 0);
  atomic_init(&s->writer_qos, 0);
#ifdef L4_HAVE_AAUDIO
  atomic_init(&s->aa_lost, 0);
  atomic_init(&s->aa_buffer, 0);
  atomic_init(&s->aa_burst, 0);
  atomic_init(&s->aa_xruns, 0);
  atomic_init(&s->aa_late, 0);
  atomic_init(&s->aa_callbacks, 0);
#endif
  s->scratch = (float *)malloc((size_t)L4_PERIOD_FRAMES * channels * sizeof(float));
  if (l4_ring_init(&s->ring, capacity, channels) != 0 || s->scratch == NULL) {
    set_err(err, errlen, "out of memory");
    l4_ring_destroy(&s->ring); free(s->scratch); free(s);
    return NULL;
  }
  if (kind == SINK_WAV) {
    s->wav = fopen(path, "wb");
    unsigned char h[58];
    wav_header(h, (uint32_t)rate, channels, 0);
    if (s->wav == NULL || fwrite(h, 1, sizeof h, s->wav) != sizeof h) {
      char msg[300];
      snprintf(msg, sizeof msg, "file not writable: %.200s", path);
      set_err(err, errlen, msg);
      if (s->wav != NULL) fclose(s->wav);
      l4_ring_destroy(&s->ring); free(s->scratch); free(s);
      return NULL;
    }
  }
#ifdef L4_HAVE_COREAUDIO
  if (kind == SINK_COREAUDIO) {
    if (ca_open(s, err, errlen) != 0) { l4_ring_destroy(&s->ring); free(s->scratch); free(s); return NULL; }
    return s;
  }
#endif
#ifdef L4_HAVE_AAUDIO
  if (kind == SINK_AAUDIO) {
    if (aa_open(s, err, errlen) != 0) { l4_ring_destroy(&s->ring); free(s->scratch); free(s); return NULL; }
    return s;
  }
#endif
#ifdef L4_HAVE_ALSA
  if (kind == SINK_ALSA && alsa_open(s, err, errlen) != 0) {
    l4_ring_destroy(&s->ring); free(s->scratch); free(s); return NULL;
  }
#endif
  if (pthread_create(&s->thread, NULL, consumer_main, s) != 0) {
    set_err(err, errlen, "audio consumer thread not started");
#ifdef L4_HAVE_ALSA
    alsa_close(&s->alsa);
#endif
    if (s->wav != NULL) fclose(s->wav);
    l4_ring_destroy(&s->ring); free(s->scratch); free(s);
    return NULL;
  }
  s->thread_started = 1;
  return s;
}

uint32_t l4_sink_write_f64(l4_sink *s, const double *interleaved, size_t n_values) {
  if (atomic_load_explicit(&s->closed, memory_order_acquire)) return 0;
#ifdef L4_HAVE_ALSA
  if (s->kind == SINK_ALSA && atomic_load_explicit(&s->alsa.failed, memory_order_acquire)) return 0;
#endif
  uint32_t ch = s->ring.channels;
  if (n_values == 0 || n_values % ch != 0) return 0;
  size_t k = n_values / ch;
  if (k > s->ring.capacity) return 0;
#if defined(__APPLE__) && !defined(__EMSCRIPTEN__)
  /* The writer is the render task (a dedicated Lean task, one thread for each run). On the
   * iPhone it ran in the default class (writer_qos 21, phone build 7, 2026-12-03), where the
   * scheduler may put it on an efficiency core: quantum median 1.84 to 2.27 ms at scale 3, 85%
   * of real time. A device sink raises the writer to the user-interactive class at its first
   * write; the thread ends with the run. The null and file sinks keep the class they have. */
  if (s->kind == SINK_COREAUDIO && qos_class_self() != QOS_CLASS_USER_INTERACTIVE)
    (void)pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  uint32_t taken = l4_ring_write_f64(&s->ring, interleaved, (uint32_t)k);
#if defined(__APPLE__) && !defined(__EMSCRIPTEN__)
  atomic_store_explicit(&s->writer_qos, (int)qos_class_self(), memory_order_relaxed);
#endif
#ifdef L4_HAVE_COREAUDIO
  if (taken > 0 && s->kind == SINK_COREAUDIO) ca_start_if_ready(s);
#endif
#ifdef L4_HAVE_AAUDIO
  if (taken > 0 && s->kind == SINK_AAUDIO) aa_start_if_ready(s);
#endif
  return taken;
}

void l4_sink_counters(l4_sink *s, double out[L4_SINK_COUNTERS]) {
  out[0] = (double)atomic_load_explicit(&s->ring.written, memory_order_acquire);
  out[1] = (double)atomic_load_explicit(&s->ring.read, memory_order_acquire);
  out[2] = (double)atomic_load_explicit(&s->ring.underruns, memory_order_relaxed);
  out[3] = (double)atomic_load_explicit(&s->ring.silent, memory_order_relaxed);
  out[4] = 0.0;                                /* only CoreAudio and AAudio measure device latency */
#ifdef L4_HAVE_COREAUDIO
  if (s->kind == SINK_COREAUDIO) out[4] = s->latency_frames;
#endif
  out[10] = out[11] = out[12] = out[13] = out[14] = 0.0;
#ifdef L4_HAVE_AAUDIO
  if (s->kind == SINK_AAUDIO) {
    int32_t buffer = atomic_load_explicit(&s->aa_buffer, memory_order_relaxed);
    out[4] = buffer > 0 ? (double)buffer : s->aa_latency_frames;
    out[10] = (double)atomic_load_explicit(&s->aa_xruns, memory_order_relaxed);
    out[11] = (double)atomic_load_explicit(&s->aa_late, memory_order_relaxed);
    out[12] = (double)atomic_load_explicit(&s->aa_callbacks, memory_order_relaxed);
    out[13] = (double)buffer;
    out[14] = (double)atomic_load_explicit(&s->aa_burst, memory_order_relaxed);
  }
#endif
  out[5] = s->rate;
  out[6] = (double)s->ring.channels;
  out[7] = (double)s->ring.capacity;
  out[8] = (double)atomic_load_explicit(&s->ring.max_ask, memory_order_relaxed);
  out[9] = (double)atomic_load_explicit(&s->writer_qos, memory_order_relaxed);
}

void l4_sink_pause(l4_sink *s, int paused) {
  atomic_store_explicit(&s->paused, paused != 0, memory_order_release);
#ifdef L4_HAVE_COREAUDIO
  if (s->kind == SINK_COREAUDIO) { if (paused) ca_stop(s); else ca_start_if_ready(s); }
#endif
#ifdef L4_HAVE_AAUDIO
  if (s->kind == SINK_AAUDIO) { if (paused) aa_stop(s); else aa_start_if_ready(s); }
#endif
}

void l4_sink_close(l4_sink *s) {
  if (atomic_exchange_explicit(&s->closed, 1, memory_order_acq_rel)) return;
#ifdef L4_HAVE_COREAUDIO
  ca_close(s);                                 /* the callback has stopped when this returns */
#endif
#ifdef L4_HAVE_AAUDIO
  aa_close(s);
#endif
  atomic_store_explicit(&s->stop, 1, memory_order_release);
  if (s->thread_started) { pthread_join(s->thread, NULL); s->thread_started = 0; }
#ifdef L4_HAVE_ALSA
  alsa_close(&s->alsa);
#endif
  if (s->wav != NULL) {
    unsigned char h[58];
    wav_header(h, (uint32_t)s->rate, s->ring.channels, s->wav_frames);
    if (fseek(s->wav, 0, SEEK_SET) == 0) fwrite(h, 1, sizeof h, s->wav);
    fclose(s->wav);
    s->wav = NULL;
  }
}

void l4_sink_free(l4_sink *s) {
  if (s == NULL) return;
  l4_sink_close(s);
  l4_ring_destroy(&s->ring);
  free(s->scratch);
  free(s);
}

#endif /* __EMSCRIPTEN__ */

/* ---- The Lean externs. ---- */
#ifndef L4_AUDIO_NO_LEAN

static lean_external_class *g_sink_class = NULL;

static void sink_finalize(void *p) { l4_sink_free((l4_sink *)p); }
static void sink_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static void make_class(void) { g_sink_class = lean_register_external_class(sink_finalize, sink_foreach); }
#ifndef __EMSCRIPTEN__
static pthread_once_t g_class_once = PTHREAD_ONCE_INIT;
#endif

static lean_obj_res io_error(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res float_array(const double *v, size_t n) {
  lean_object *a = lean_alloc_sarray(sizeof(double), n, n);
  memcpy(lean_float_array_cptr(a), v, n * sizeof(double));
  return a;
}

/* The ABI of Lean 4.33: a function of type `IO a` takes no world argument and answers a
 * lean_io_result; a function of type `BaseIO a` takes no world argument and answers the value
 * itself (`UInt32` unboxed, `Unit` as lean_box(0)). The IR of Harness/AudioSinkTest.lean shows
 * the same for `lean_io_mono_ms_now`. */

LEAN_EXPORT lean_obj_res l4_audio_sink_open(b_lean_obj_arg spec, double rate, uint32_t channels,
                                            uint32_t capacity) {
  char err[320];
  err[0] = '\0';
  l4_sink *s = l4_sink_open(lean_string_cstr(spec), rate, channels, capacity, err, sizeof err);
  if (s == NULL) return io_error(err[0] != '\0' ? err : "audio sink not opened");
#ifndef __EMSCRIPTEN__
  pthread_once(&g_class_once, make_class);
#else
  if (g_sink_class == NULL) make_class();
#endif
  return lean_io_result_mk_ok(lean_alloc_external(g_sink_class, s));
}

static l4_sink *sink_of(b_lean_obj_arg o) { return (l4_sink *)lean_get_external_data(o); }

LEAN_EXPORT uint32_t l4_audio_sink_write(b_lean_obj_arg sink, b_lean_obj_arg frames) {
  return l4_sink_write_f64(sink_of(sink), lean_float_array_cptr(frames), lean_sarray_size(frames));
}

LEAN_EXPORT lean_obj_res l4_audio_sink_counters(b_lean_obj_arg sink) {
  double c[L4_SINK_COUNTERS];
  l4_sink_counters(sink_of(sink), c);
  return float_array(c, L4_SINK_COUNTERS);
}

LEAN_EXPORT lean_obj_res l4_audio_sink_pause(b_lean_obj_arg sink, uint8_t paused) {
  l4_sink_pause(sink_of(sink), paused);
  return lean_box(0);
}

LEAN_EXPORT lean_obj_res l4_audio_sink_close(b_lean_obj_arg sink) {
  l4_sink_close(sink_of(sink));
  return lean_box(0);
}

LEAN_EXPORT lean_obj_res l4_audio_device_info(b_lean_obj_arg spec) {
  double v[2];
  l4_audio_device_info_c(lean_string_cstr(spec), v);
  return float_array(v, 2);
}

#endif /* L4_AUDIO_NO_LEAN */
