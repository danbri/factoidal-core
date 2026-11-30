# Require the engine's page script plan

The Deno desktop now requires the engine's `scriptPlan` operation before it
installs the page script host. A failed call names the operation and keeps the
engine or transport error. The host asks the engine for the default and
supported choices. It loads the QuickJS guest only when a plan selects it.

The successful startup path still requests the same four plans. The
`--no-scripts` and `--check-engine` paths request none. There are no frame or
per-page calls added.

Three Deno tests check that the host forwards the request and returns the plan
unchanged, and that a missing operation and a worker error both name
`scriptPlan`. A command-line run with a fixture engine that returns
`unknown document operation` exited with status 1 and reported
`scriptPlan: Lean HTML: unknown document operation`. It made no guest
load request. The fixture did not measure browser timings.

[Host policy cleanup](https://github.com/danbri/factoidal-core/issues/1269)
