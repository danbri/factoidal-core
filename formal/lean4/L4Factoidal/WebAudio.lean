/-
L4Factoidal.WebAudio: the W3C Web Audio API in Lean, for Foafnaut (issue
https://github.com/danbri/factoidal-core/issues/1169; plan:
docs/designissues/2026-11-26-foafnaut-audio-plan.md).

- `WebAudio.Mix`: `computedNumberOfChannels` and the up-mix and down-mix matrices of the
  specification's section 4 (channel up-mixing and down-mixing), as exact rationals, with their
  `Float` evaluation.
- `WebAudio.Automation`: the `AudioParam` automation event list (insertion, cancellation, the
  value at a time); stored times are exact values of binary64 numbers, sums and frame conversion
  are rounded to binary64.
- `WebAudio.Kernels`: block processing of Gain, ConstantSource, Delay, StereoPanner,
  ChannelSplitter and ChannelMerger as pure functions with explicit state; the start and stop
  rule of scheduled sources.
- `WebAudio.Graph`: nodes and connections, and the ordered list of nodes of "Rendering an audio
  graph" (`DelayNode`s in cycles split into a writer and a reader; cycles with no `DelayNode`
  muted). Proved: no step twice, topological order, every step of a node that is not muted is in
  the order (for graphs built by `connect`).
- `WebAudio.Render`: one render quantum of a context: mixed inputs, `AudioParam` values
  (automation plus connected signals, clamped), kernels in graph order, the destination's block.
- `WebAudio.Context`: an offline context: constructor checks, nodes, connections, automation,
  `startRendering` (whole quanta, then `length` frames rounded to binary32) and `renderChunk`
  (some quanta at a time, for `suspend`, `resume` and `startRendering(chunkSize)`).
- `WebAudio.Buffer`: `AudioBuffer` (channels of binary32 values; copy rules) and the
  `AudioBufferSourceNode` playback algorithm (rate, detune, loops, offset, duration, sub-sample
  start, sample-rate conversion). Called by `Render.runKernel`.
- `WebAudio.Oscillator`: `PeriodicWave` (normalization), the built-in waveforms, and the
  `OscillatorNode` kernel (band-limited Fourier sum). Called by `Render.runKernel`.
- `WebAudio.Filters`: `BiquadFilterNode` coefficients for the eight types, the kernel, and
  `getFrequencyResponse`. Called by `Render.runKernel`.
- `WebAudio.Decode`: `decodeAudioData`: format sniffing, WAV, Opus, Vorbis and MP3 decoding to floats,
  the windowed-sinc resampler to the context rate, and the `AudioBuffer`.
- `WebAudio.Api`: the page operations (`web_api` ops 173 to 196) and the contexts kept between
  script turns; the op table is in its header.
- `WebAudio.RenderSide`: the rendering side of a real-time context as pure functions: its own copy
  of the graph state, the control messages applied in order, the quanta it renders for the output
  (in order, `fill_frames`) and the reports. The engine's task that runs it is
  `labs/demos/foafnaut/WebAudioRun.lean`.
- `WebAudio.BufferTableTheorems`: the table of buffer contents sent once (`Context.BufferTable`,
  issue 1387): `trim` never removes the buffer just put, and `get?` after `put` gives it.
- `WebAudio.Ring`: the ring between the real-time rendering task and the audio consumer as a state
  machine (all-or-nothing write, read with silence and under-run count), with its theorems. The
  externs of the C sink are `WebAudio.Sink`, which this file does not import (it links C).
- `WebAudio.Idl`: the interface table generated from WPT's `interfaces/webaudio.idl` by
  `tools/webaudio-idl-table.py` (interfaces, attributes, operations, enums, dictionaries).
- `WebAudio.FFT`: a radix-2 FFT with a table of twiddle factors, for the `AnalyserNode` and the
  `ConvolverNode` (stage F); the sizes of its results are proved, its values tested against the
  DFT sum.
-/
import L4Factoidal.WebAudio.Mix
import L4Factoidal.WebAudio.Automation
import L4Factoidal.WebAudio.Kernels
import L4Factoidal.WebAudio.Graph
import L4Factoidal.WebAudio.Render
import L4Factoidal.WebAudio.Context
import L4Factoidal.WebAudio.BufferTableTheorems
import L4Factoidal.WebAudio.Buffer
import L4Factoidal.WebAudio.Oscillator
import L4Factoidal.WebAudio.Filters
import L4Factoidal.WebAudio.Idl
import L4Factoidal.WebAudio.Decode
import L4Factoidal.WebAudio.Ring
import L4Factoidal.WebAudio.Api
import L4Factoidal.WebAudio.RenderSide
import L4Factoidal.WebAudio.Sound
import L4Factoidal.WebAudio.FFT
import L4Factoidal.WebAudio.Convolver
