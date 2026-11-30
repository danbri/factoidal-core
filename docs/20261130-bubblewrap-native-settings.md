# Native Settings and the HTTPS provider

The gear and typed `:settings` open the same Lean-rendered document. Reload and history use the engine's built-in page classification. BubbleWrap passes its native rustls capability and displays the returned document without fetching it. WebRoute checks Settings-only link authority against the committed document URL.

Settings shows native rustls with Lean HTTP/1.1 selected. It displays the unavailable WebAssembly rustls, platform TLS, TLS in Lean and LeanTLS choices disabled. The last two have an exact opt-in in the existing Lean admission model. The native view includes the process-isolation note and shows Tor off. This checkpoint adds the view and its route. Settings commands, alternate transports and the Tor activation flow follow separately.

Lean kernel checks cover the gear's local route and the restriction on which control yields that route. The existing TlsSetting theorems cover provider availability and the exact experimental confirmation. A matching packaged-engine test exercises the gear, typed route, rendering and history command results. Ordinary navigation gets no additional engine calls.
