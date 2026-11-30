# BubbleWrap TLS provider selection

Lean admits a TLS provider from an exact Settings identifier and a provider
availability report. The identifiers are `1a` for native Rustls, `1b` for
Wasm Rustls, `2` for platform TLS, `3a` for Lean TLS, and `3b` for LeanTLS.
A host integration must report which providers are built and permitted
for the current deployment. The model starts with every capability off.

An explicit selection returns that provider or a typed refusal. The two
experimental providers require the literal text `follyfollyfolly`. The
setting compares the text directly, with no trimming or case conversion.
The default asks for native Rustls and fails if it is unavailable.

`L4Factoidal.Net.TlsSetting.selectId_ok_iff` proves the exact identifier,
availability and confirmation conditions for success. The
`select_leanTls_iff` and `select_leanTlsLibrary_iff` specialisations state the
experimental conditions. `selectDefault_eq` proves the default outcome for
every capability report. The proofs rely on the availability supplied by the
integration. The guard cases cover missing capabilities, a missing default
when other providers are available, exact confirmations, case changes and
extra spaces. Pinned Lean 4.33.1 compiled the module and its generated C
passed Clang's syntax check. The hygiene audit accepted all seven axiom
reports. The parser round trip has no axiom dependency. The confirmation,
parser soundness and default theorems use `propext`; the three selection
equivalences use `propext`, `Classical.choice` and `Quot.sound`.

This module is part of the Lean library. Settings display, persistence,
provider activation and routing are later integration steps.

[Native desktop host](https://github.com/danbri/factoidal-core/issues/1233)
