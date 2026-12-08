//! Link the Lean archives into libfoafnaut.so when BUBBLEPOP_ANDROID_LIBS names their directory
//! (tools/android/build-device.sh, step host). Without it (step check) nothing is linked.
use std::env;

fn main() {
    for v in ["BUBBLEPOP_ANDROID_LIBS", "BUBBLEPOP_LIBUV", "BUBBLEPOP_ANDROID_LINK_ARGS"] {
        println!("cargo:rerun-if-env-changed={v}");
    }
    let Ok(dir) = env::var("BUBBLEPOP_ANDROID_LIBS") else { return };
    let uv = env::var("BUBBLEPOP_LIBUV").unwrap_or_else(|_| format!("{dir}/libuv.a"));
    // The archives refer to each other (engine -> core -> runtime -> engine shims), so one group.
    println!("cargo:rustc-link-arg=-Wl,--start-group");
    for a in ["libweb_render.a", "liblean_time.a", "liblean_core.a", "libleanrt.a"] {
        println!("cargo:rustc-link-arg={dir}/{a}");
    }
    println!("cargo:rustc-link-arg={uv}");
    println!("cargo:rustc-link-arg=-Wl,--end-group");
    // A build id, so that simpleperf and llvm-symbolizer can match the kept unstripped library
    // with the stripped one in the APK (the first phone profile, 2026-12-07, had none).
    println!("cargo:rustc-link-arg=-Wl,--build-id=sha1");
    // The Lean runtime is C++: the NDK's static libc++.
    for l in ["-lc++_static", "-lc++abi", "-llog", "-landroid", "-ldl", "-lm"] {
        println!("cargo:rustc-link-arg={l}");
    }
    if let Ok(words) = env::var("BUBBLEPOP_ANDROID_LINK_ARGS") {
        for w in words.split_whitespace() {
            println!("cargo:rustc-link-arg={w}");
        }
    }
}
