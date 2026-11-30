# Lean routing and refusal pages in the Deno desktop host

The Deno desktop calls the engine's `shellRoute` operation directly for
the address field, links and browser-form links. The matched desktop
engine is now required for those decisions. Deno is still a desktop
build option, and the Hub keeps its compatibility router for older
engines.

A load or route refusal uses the new `refusalPage` engine operation.
The desktop passes the attempted URL and error text, then lays out the
page the engine wrote. Lean owns the wording and escaping, and removes
the engine's internal error prefix from the displayed reason. The
escape theorem proves that dynamic text cannot contain a raw tag
opener after escaping. The operation check covers markup in both
inputs and checks the exact displayed text.

Existing successful routes use the same matched engine operation as
before and avoid the compatibility probe. The refusal operation is
called only on a refusal. This change preserves the desktop's existing
history policy. Rust already uses the engine's route operation. Wiring
a Rust refusal page to its navigation outcomes is a separate change.
