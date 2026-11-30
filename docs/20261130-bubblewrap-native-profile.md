# Native bookmarks and saved history

In the browser address bar, type `:bookmark` to save the current page,
or `:bookmark language, rendering` to add tags. Type `:unbookmark`
while a saved page is current to remove it. Use `:bookmarks` or
`:history` to reopen the saved lists. New committed web navigations
record visits with their titles. The lists are built-in pages and work
with session Back and Forward. A link can open a list and cannot edit it.

Lean retains WebState's JSON-LD paths and bodies, bookmark tombstones and
UTC history-day unions. The native profile stores those unchanged
resources in one versioned snapshot. BubbleWrap holds the private file
lease across read, Lean transaction, file sync, replacement and directory
sync. Concurrent instances cannot both update a stale snapshot. A busy
file refuses that transaction instead of delaying input indefinitely.
A failed automatic visit is reported by the host. The first implementation
does local file operations on the event thread.

The default root is the same macOS Application Support and Linux XDG
location as 0.38.1. `FOAFNAUT_STATE_DIR` overrides that root and
`FOAFNAUT_NO_STATE=1` disables native profile storage. The snapshot
lives in the separate owner-only `bubblewrap` subdirectory. Files are
plain local data protected by OS permissions. The old LWS pod, its key
and authorisation files stay in place. Its journal and encrypted files
need a checked import or an in-place LWS bridge before old bookmarks
appear. Remote pod sync remains separate.
