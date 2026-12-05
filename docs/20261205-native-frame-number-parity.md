# Exact native scene number transport

The shared binary frame path must preserve the scene words produced by the
Lean engine. A strict binary-versus-JSON differential check found a real
rounding error in the previous Rust JSON path; widening the comparison to an
epsilon would have hidden it.

## Representation and the failing value

`labs/demos/foafnaut/SVG.lean` stores scene coordinates as binary64 values.
`NativeSVG.pushF32` converts each value with `toFloat32.toBits` and writes
those bits little-endian. `Scene.float32Bytes` and its proved fast writer
form the binary scene section. The decimal path uses `floatJSON` and
`floatJSONList`, which call `Tdb2.javaDoubleString x.toBits` (or the proved
equivalent `Rendering.FloatFormat.formatList`) before `Scene.jsonWith`
emits the `data` array. These paths describe the same source values; each
eventual GPU word is binary32.

For the mixed HTML/SVG fixture at 2× scale, the initial frame's word 9,111
was the decimal token `466.18080139160156`. Correctly parsed as binary64,
its bits are `0x407d22e490000000`; that value is exactly midway between
binary32 values `0x43e91724` and `0x43e91725`. Ties-to-even conversion selects
`0x43e91724`. The engine's binary output selected those bits.

With the previous default `serde_json` 1.0.154 parser, both `f64` and `Value`
parsing selected binary64 bits `0x407d22e490000001`: one binary64 ULP too
high. Converting that result to binary32 selected `0x43e91725`. Rust's
standard `str::parse::<f64>` and Python's decimal parser selected the
correct midpoint. The nearby decimal `466.1808013916016` legitimately
rounds to the higher binary64 and binary32 values, so it is included as
a distinguishable neighbour in the regression.

The exact engine capture used the base-main-matching released library
`foafnaut-linux-x86_64/libweb-render.so`, two independently initialised
sessions, the same mixed fixture/shell/scale request, and its bundled font
plan with checked font digests. The raw JSON token matched the value above.
Parsing all 116,888 scene words through Python binary64 and converting to
binary32 matched the binary packet word-for-word, with zero differences.
This isolates the observed mismatch to the previous Rust JSON parser,
rather than the engine's binary section or endianness decoder.

## Change and check

`labs/demos/foafnaut/native-core/Cargo.toml` enables `serde_json`'s
`float_roundtrip` feature. This affects decimal byte decoding; it adds no
browser policy and no dependency. Shared native consumers receive the same
feature through Cargo feature unification. The transport comparator remains
bit-exact.

The focused regression in `native-core/src/frame_packet.rs`,
`json_binary32_midpoints_match_the_engine_binary_words`, parses a literal
JSON payload containing the observed midpoint, its negative counterpart and
the neighbouring decimal. It checks the binary64 midpoint bits and compares
the converted JSON scene with independently specified binary packet words.
Thus it does not manufacture both expected and observed numbers through
the same decimal parser.

On 5 December 2026, from `labs/demos/foafnaut/native-core`:

```sh
PATH=/home/agent/.cargo/bin:$PATH cargo test --locked --offline \
  frame_packet::tests::json_binary32_midpoints_match_the_engine_binary_words
```

The focused regression passed after the feature change. This evidence
establishes the reproduced numeric case and the captured scene; it does not
replace the full real-engine differential sweep or visible GPU/pixel checks.
It makes no new claim about frame rate, shader evaluation, floating-point
behaviour on every GPU or installed Apple builds.
