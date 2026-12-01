# Native EPUB chapter navigation

Foafnaut 0.38 opened a selected EPUB at the first chapter and used
`?epubChapter=N` to open subsequent chapters. The BubbleWrap port uses the
same Lean reader and restores those addresses. It retains any fragment in
the reader's link. Opening an archive from the picker or using the explicit
local file command starts at chapter one.

Lean accepts a chapter link only from the currently held selected archive.
It verifies the exact archive URL and admits the reader's chapter and
fragment link shapes. Its read plan uses a zero-based spine index. The
archive reader checks that the spine contains the requested chapter.
`nativeEpubPlan_same_archive` proves that a chapter read plan names the
same archive as the grant. The selected file grant, bounded file read and
tab history association remain in the native host.

The focused Lean checks cover initial chapter selection, encoded filenames,
cross-chapter fragments, same-chapter fragments and malformed or unrelated
addresses. The packaged desktop probe uses the existing two-chapter
`docs/web/hub/epub/sample.epub` fixture. Run the ignored
`packaged_engine_follows_a_chapter_in_the_selected_epub` test with
`FOAFNAUT_TEST_ENGINE` set to the matching renderer. The test writes the
fixture under an encoded filename in a temporary directory.
