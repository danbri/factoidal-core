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

The isolated native proposal exposes an explicit command in the packaged
launcher.

```sh
/path/to/native-package/foafnaut --import-legacy-pod "/path/to/closed/pod"
```

Finish any running Foafnaut session using either profile first. The old
source is a closed local pod, or an offline copy selected by the operator.
For a sealed pod the caller supplies its original `FACTOIDAL_LWS_KEY` in
the environment already used by 0.38.x. The import never prints that key.
No browser startup or page action runs this command.

Lean produces the old `DirLock` filename and holder bytes. The native
proposal moves these bytes through an exclusive marker create and opens
the control and body files read-only under the pinned directory descriptor.
It checks path ownership, refuses symlinks, rejects oversized reads, and
checks marker and observed file identities again before the imported
resource writes. It removes its unchanged marker at the end. It refuses
any marker present at acquisition, including stale locks. The old
writer’s crash recovery has a documented remove-and-create race for
stale markers. The import does not take over locks or make a live
migration guarantee. The normal Guest destination can be provisioned
before the input is admitted. An interrupted import can be repeated
because the destination resource writes are individually durable.

The synthetic 0.38.1 fixtures cover clear and sealed file layouts and
snapshots. The isolated native tests cover caps, links, changed source
state and held or replaced markers. The 0.38.0 writer host refused a live
Lean-format marker and could acquire after release, using the published
0.38.1 Lean lock engine with no listener. A small C/Lean ABI probe tested
the new callback marshalling. The assembled package replay still needs
to run against all four source fixtures. The native proposal remains
isolated pending explicit approval for the OS glue.
