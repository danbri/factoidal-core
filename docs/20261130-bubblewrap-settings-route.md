# BubbleWrap Settings authority at the route boundary

A relative link resolves using the current base URL. A Settings-only page command uses the identity of the committed document. BubbleWrap supplies both values to `shellRoute` and Lean returns the route. Existing callers can continue to supply just a base URL. When their two values coincide, the new route gives the same decision as the existing route.

`WebRoute.settings_only_from_document` covers every href and base URL. If the committed document is outside Settings, the route cannot issue a Settings-only command. `WebRoute.routeFromDocument_same` gives the compatibility equality. The proofs use `propext`, `Classical.choice` and `Quot.sound`. The boundary assumes BubbleWrap supplies the committed engine document identity. Typed address bar commands have their separate Lean route. The guards exercise an authorised Settings command and a relative link resolved against a distinct base URL.

A native Settings view and its controls are a follow-up to this route checkpoint. The page will be written by Lean and will show transport capabilities supplied by the host. The full renderer build and the native UI acceptance for that view remain separate checks. The route still analyses each link once.

[Foafnaut native host milestone](https://github.com/danbri/factoidal-core/issues/1233) · [Host policy boundary](https://github.com/danbri/factoidal-core/issues/1269)
