# Read-only export of a legacy Foafnaut pod

`WebLegacyProfile` accepts the control bytes of a closed local LWS pod. A
snapshot yields a typed export directly. For the file layout, Lean replays
the journal and returns the bounded body files to read. It checks the
original LWS filename binding and digests before returning the exact
profile resource bytes. Bookmark tombstones, saved history, settings and
sessions use the existing WebState paths. The export records the layout
and whether the source was clear or sealed.

The planner has no file, network or destination effects. It refuses an
invalid journal suffix instead of exporting only its valid prefix. Lean
checks the control and resource size ceilings, and the eventual host
must apply read limits before moving bytes across the boundary. That
host must also establish a stable, closed source and an appropriate
destination for sealed data. The existing native profile writer stays
outside this change. The new module is outside the renderer import graph,
so ordinary navigation does not load it.

Lean checked the allowed-path witness and the byte-preservation theorem
for JSON validation using only standard Lean axioms. The local Apple
Silicon fixture runner passed four synthetic pods produced using the
published 0.38.1 package, stamped
`bd0d78dd12ff727140262b5f88934c69d1f2d005`. Both file layouts had
non-empty journals. Each export returned five expected resources
byte-for-byte and excluded the unrelated resource. Sealed input refused
missing and incorrect keys. Missing and corrupted bodies and a damaged
journal suffix were refused. The sealed tests used the existing HACL
implementation. Native file access, live-source races and destination
encryption remain integration work.

`WebLegacyProfileFixture.lean` runs against a synthetic fixture directory
with `resources.json` and the `files-clear`, `files-sealed`,
`snapshot-clear` and `snapshot-sealed` cases, each containing `pod/`.
The local 0.38.1 generator, package hashes and receipt are in
`/private/tmp/foafnaut-profile-legacy-0381.ipZXA426`.
