# Plan an offline import of bookmarks and saved history

Foafnaut 0.38.1 stores local browsing data under `pod/` in its profile
root. Its `agent.json` contains the local did:key credentials. The
separate `FACTOIDAL_LWS_KEY` protects an encrypted pod at rest.
BubbleWrap stores browsing data under `bubblewrap/state.json`.
The existing BubbleWrap format is private local JSON.

The Lean planner accepts the validated export of a closed pod and the
destination snapshot bytes. It returns counts and, when browsing data
changes, a replacement native snapshot. It admits bookmark records
including tombstones and UTC history-day records. Without a conflict it
keeps the source body byte for byte. For a shared path it uses WebState's
bookmark last-writer rule and visit union. It verifies bookmark URL and
history-day bindings, preserves native settings and sessions, and
checks the complete encoded size. Repeating the same import returns no
write effect. Legacy preferences, open tabs and credentials stay with
their original pod. A sealed export yields counts in memory and cannot
produce a clear destination effect.

The focused checks used the original four synthetic pods produced by
shipped 0.38.1. Both clear layouts exercised exact resource bytes,
a populated destination, an older live bookmark versus a newer
tombstone, same-day visit union, and a repeated import. Both sealed
layouts were analysed in memory and refused by the clear planner.
The Lean theorems cover sealed refusal before planning and exact
retention of native resources outside the selected types.

The planner is separate from the renderer and ordinary browser launch.
No filesystem entry point is introduced in this change. The next step
is an explicit offline command using an immutable snapshot archive or a
copy captured after the predecessor shut down. The old LWS lock uses
exclusive file creation and removal, so taking a separate advisory
lock or checking the file twice cannot establish source quiescence.
The command should hold an opened snapshot capability, read only the
bounded control files and the body names returned by Lean, and refuse
an active or uncertain source. It can then offer a counts-only preview
and use the existing BubbleWrap lease, read and atomic replace sequence
to commit against the same destination bytes. Data and credentials stay
out of arguments, logs and receipts. Ordinary browser startup never
discovers or opens an import source.

A sealed destination needs end-to-end encrypted reads and writes or a
retained sealed LWS backend. That work precedes offering any sealed
migration. The existing save transaction and Settings are untouched.
