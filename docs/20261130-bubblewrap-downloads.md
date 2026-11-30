# BubbleWrap downloads

Foafnaut 0.38.1 asked Lean to classify successful navigation headers in `native_html_document.ts`, wrote attachments under the selected download directory, and left the displayed page and history in place. BubbleWrap now consumes the same `WebDocument.download` effect. `Net.Subresource.navigated_save_safe` connects the existing filename safety theorem to the name in an actual save decision.

The host represents a transfer as a page or a download. Only a page reaches document decoding, subresource loading, scripts and history commit. A complete download carries the final URL, the Lean-selected filename and the unmodified body bytes. Disk IO is deferred until the browser consumes the active pending load. Stopping or replacing an unfinished load drops the pending transfer before it can write a file.

The host uses `~/Downloads` by default. `FOAFNAUT_DOWNLOADS_DIR` selects an alternative directory, including an isolated directory for verification. Exclusive creation preserves existing files including symbolic links. A collision tries the same numbered siblings as the released host. A write failure removes the incomplete file and reports the error. The headless URL check keeps its page-only behaviour.

The present Lean HTTP/1.1 binary interface delivers the response head with the complete bounded body. Downloads currently use its existing 16 MiB navigation limit. Larger downloads and writing chunks as they arrive require an HTTP interface that emits final headers before transfer body chunks. The ordinary successful page still makes the same Lean download-admission call and does no download filesystem IO. Wall-clock comparisons remain pending.

Checked the Lean filename theorem, the exact 6ca980373 packaged engine's page, attachment and error-page decisions, native collision and binary-byte checks, and existing pending-navigation history fixtures. The package currently in the preview lane does not contain this follow-up. A full displayed-window download replay remains to be run on the next integrated package.
