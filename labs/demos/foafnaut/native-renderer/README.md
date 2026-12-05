# Shared native GPU executor

`bubblepop-native-renderer` is the existing native scene executor and compositor
shared by Foafnaut's desktop and UIKit hosts. The code moved from the desktop
`gpu.rs` and `layers.rs`; rendering algorithms, shader contracts, texture-cache
rules and GPU timing remain common. The UIKit crate no longer includes source
files from the desktop binary crate.

The platform creates a wgpu surface from its native view or window and supplies
the `RenderEngine` trait. That trait forwards one render-plan operation to the
Lean engine, with the mode, format, viewport, scene length and device limits.
The engine emits scenes and shaders and decides browser behaviour. This crate
checks the plan and executes its GPU commands. It does not load the engine,
create application windows or implement browser navigation.

Backend features are explicit:

| Feature | wgpu backend | Existing consumer |
| --- | --- | --- |
| `metal` | Metal | UIKit and macOS desktop |
| `vulkan` | Vulkan | Linux desktop; available to Android adapters |
| `gles` | OpenGL ES | Available to platform adapters |
| `dx12` | Direct3D 12 | Available to platform adapters |

No backend is enabled by default. A feature being available does not establish
that an application or a device has been tested on that platform.

## Checks

From this directory, on Linux:

```sh
cargo fmt --check
cargo clippy --locked --all-targets --features vulkan -- -D warnings
cargo test --locked --features vulkan
```

Use `--features metal` on macOS. Pure tests cover the shader variants, render-plan
contract, timestamp interpretation, texture cache and composite packet decoder.
Ten adapter tests remain explicitly ignored in the ordinary run; a machine with
a suitable GPU adapter can run them with `-- --ignored`. They exercise GPU
readback, raster placement, opacity, scissor, texture reuse and timestamps.

Tests that open a native engine library and drive whole pages remain in the
desktop crate's `gpu::layers_run` module. They use this same executor and its
checked offscreen plan functions. The shader fixtures moved here with their
tests; `tools/ios/make-shader-fixtures.py` writes them from engine replies.
