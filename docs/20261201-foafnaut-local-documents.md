# Local documents in the native Foafnaut host

[Desktop migration item 38](https://github.com/danbri/factoidal-core/issues/1324)
tracks the local EPUB and XML paths of the 0.38.0 host. That host used the
Lean EPUB reader for a selected archive and called the Lean XML stylesheet
discovery and transform operations for an XML document. The native host
previously sent both sorts of file to the HTML byte decoder.

The native file path now asks `WebDocument.nativeEpubLimit` how many archive
bytes to read. Rust reads the selected regular file without following a
final symbolic link and carries the bytes over the existing base64 port.
The Lean reader provides the whole-book view for now. It includes the
reading order and all chapters. The Deno path still uses the same reader's
paged mode. Native chapter URL navigation and working chapter index links
remain to be replayed and brought to parity.

For a selected XML document, Lean reuses `WebXslt.stylesheetHref` and admits
a single direct relative filename. The native host reads that file from
the selected document's directory with the same symbolic-link and size
checks, then carries its decoded text to the existing `xslt` operation.
The transform receives no file or network callback. The host carries
Lean's result syntax to subsequent document requests. Nested relative
paths, remote XML stylesheets and the baseline multi-source inspector
remain due.

`WebDocument.nativeEpubLimit_requires_file` states that an address with a
scheme other than `file` does not get an archive plan.
`WebXslt.directLocalStylesheetName_no_absolute` states that an href with
an explicit scheme cannot yield a local filename. These statements do not
prove the host's operating-system selection, symbolic-link checks or
directory custody. The existing EPUB reader supplies the archive resource
admission rules. The additional guards cover mixed-case EPUB suffixes,
URI-encoded file names, and direct and encoded parent paths.

Rust reads bounded OS files and transfers bytes and Lean admission results
in `document.rs`. No additional file IO occurs for ordinary HTTP navigation.
Selected non-EPUB files do incur an additional engine probe.

The batch build must compile the statements and record their
`#print axioms` output. Replay
`docs/web/hub/epub/sample.epub`, `labs/demos/foafnaut/pages/books-xslt1.xml`
and `labs/demos/foafnaut/pages/books-xslt4.xml` in the exact native app, with
a sibling link refusal and recorded first-present times. Only source
formatting and whitespace checks were run for this commit.
