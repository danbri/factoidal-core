# Foafnaut TypeScript usability ports

This pass works through the runtime functions from Foafnaut 0.38.0.
Startup, ordinary navigation and responsive input take priority, followed
by frequently used controls. Broad desktop parity comparisons are deferred.
The [migration tracker](https://github.com/danbri/factoidal-core/issues/1233)
retains the earlier acceptance count.

| TypeScript case | Lean port and focused check |
| --- | --- |
| `run_html.ts` `zoomCommand` with no argument | `WebShell.nativeRouteAddress` opens Settings. Guards also preserve an explicit size argument. |
| `native_console.ts` `addEntries` and `noteDiagnostics` | `WebConsole.freshDiagnostics` groups repeated System entries by feature, location and message within the retained document history. Repeated page logs remain separate. The guard exercises duplicates within and across turns. The earlier native limit of 500 retained entries stays in force. |

The full Lean shell and Console modules passed with the repository's
Lean 4.33.1 toolchain. The Console check proves the empty-diagnostics
path yields no new diagnostics. These cases add no Rust changes.
