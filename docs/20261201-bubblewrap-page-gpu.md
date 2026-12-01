# Native page GPU buffer replay

The 0.38.1 Deno desktop opted into Lean's `gpuReplay` capability. Its
`native_html_session.ts` passed Lean's `gpu` effects to `page-gpu.mjs`. That
replayer scoped resources to a page, uploaded pixels, executed render and
compute passes and returned mapped bytes using `gpuRead`. The old compositor
used the engine's `canvases` rectangles, clipping and `canvasBlit` shader.
BubbleWrap's existing wgpu path renders the Lean scene and chrome plan. It
does not advertise a WebGPU adapter to ordinary pages or consume page canvas
effects. [Released Deno session](https://github.com/danbri/factoidal-core/blob/bd0d78dd12ff/labs/demos/foafnaut/native_html_session.ts),
[released page GPU replay](https://github.com/danbri/factoidal-core/blob/bd0d78dd12ff/docs/web/hub/foafnaut/page-gpu.mjs).

BubbleWrap now has two separate native checks against an installed renderer:

- `foafnaut-native-desktop LIBWEB_RENDER --check-webgl-readback` exercises the
  existing Lean WebGL framebuffer model. On the signed 0.39.0 Apple Silicon
  renderer, an uploaded two-pixel RGBA texture read back as
  `1,2,3,4,255,0,128,64`. The engine emitted a canvas declaration, which the
  probe did not replay. Default framebuffer draws and visible presentation
  still need the GPU effects lane.
- `foafnaut-native-desktop LIBWEB_RENDER --check-page-gpu` requests Lean's replay
  contract only for a fixed, headless WebGPU fixture, runs the buffer effects
  on wgpu and returns the raw mapped bytes with Lean's ticket. On Metal, using
  the same signed renderer, the script saw
  `0,0,0,0,0,255,128,42,13,37,0,249,0,0,0,0` and destroyed both buffers.
  The probe also rejects cross-page envelopes and identifiers and a canvas
  command outside its device subset.

The renderer was marked `79361b6b828c8c90ee7235ab7949bf66a88810de`, SHA-256
`3ed66f447f51b54871c51093d1dc1156a395a87c9053149754dc0a8269fad55a`.
Clippy passed. The Metal check required access to the headless GPU outside
the filesystem sandbox. The Lean proofs for resource ownership, clear-before
write, read and copy bounds are unchanged
(`step_safe`, `step_createBuffer_clears`, `copy_in_bounds` and
`readBuffer_owned`). Rust implements the device effects tested here.

The probe is reached only by its CLI flag. It adds no page work or adapter
initialisation to the ordinary browser. Vulkan verification, deferred
readback scheduling across page replacement, device-loss reporting, canvas
pixel upload and composition from Lean's placements, and the remaining
shader, draw and compute effects are still needed before offering the page
adapter in the normal window.
