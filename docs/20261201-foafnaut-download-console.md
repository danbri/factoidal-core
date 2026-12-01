# Download results in the native Console

The [BubbleWrap migration](https://github.com/danbri/factoidal-core/issues/1233)
keeps filesystem outcomes in the host and Console decisions in Lean. The native
host sends the destination name, URL and optional filesystem error. `WebConsole`
chooses the System message, severity and bounded entry. A missing or ill-typed
outcome leaves the Console state alone. Successful downloads retain the page.

`WebConsole.downloadEntry_severity` proves that a filesystem failure is recorded
as an error and a successful result as information. The exact module guards check
both rendered messages, escaping and the missing-outcome case. A native installed
probe exercises recording while closed, then opening the Console and appending
an escaped failure. The installed probe requires the matching renderer.

The host still makes one Console request per completed download with browser
chrome. Browser and Console paths without a download perform no additional
engine calls or file operations.

If a file already occupies the requested name, the filesystem returns the
actual saved path. The host sends its leaf name to Lean for the success
message. Failures keep the requested name. The ordinary Rust file test checks
that the next available name is returned while earlier files stay intact.

After Lean admits an attachment, a transport failure drops the partial
staging file and returns the named download failure to the Console. The
installed fixture checks that an incomplete body produces that result and
leaves the earlier downloads as the only files on disk.
