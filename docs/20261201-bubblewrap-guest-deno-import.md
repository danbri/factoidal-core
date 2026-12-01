# Importing an offline Deno profile into Guest

Foafnaut 0.38.0 ran `factoidal lws-serve` on the `pod` directory beneath its
OS-specific state root. The default directory-backed configuration used
`lws-files.json` and `lws-journal` alongside numbered bodies. Snapshot mode
used `lws-state.json`. A storage key could seal either layout. The browser
state resources were already named using `WebState`.

`WebLegacyProfile.readOffline` reuses the read-only Lean decoder for the
two layouts, including journal replay and body integrity checks. It asks
its caller for bounded reads under a closed source directory. It does not
open the old server, inspect its credentials or apply old storage plans.
The Guest import checks source stability before any destination write,
then writes through its existing privileged Lean LWS client. The Guest
planner merges bookmarks and history using the WebState model. It imports
settings and the saved session when the Guest profile does not already
hold them, and leaves existing settings and sessions in place. It validates
the merged size and count before the first write. The profile already has
an exclusive lease, and updates also carry the destination resource's ETag.

The native launcher still needs a read-only old-pod directory capability
with regular-file and bounded read checks. It also needs to hold a compatible
offline lease or accept an immutable copy, confirm the input generation,
and expose an explicit import action. The old Deno `lws.lock` protocol differs
from the Guest profile flock. No page-facing call or native startup action
uses this importer yet. An interrupted import can be repeated; the
destination resource writes are independently durable.

The existing fixture set uses synthetic 0.38.1 pods from the released npm
engine in clear and sealed forms. The added cases compare exact body bytes,
test replay and ensure existing native settings and sessions remain in place.
Run those cases against the new Lean source and then through the native
directory boundary once it exists.
