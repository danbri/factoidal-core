# BubbleWrap streaming download staging failures

The sealed e63 Linux replay reached the attachment endpoint, then reported a navigation error when the downloads directory refused the write. Lean had already classified the response as a download. [Sealed X11 replay](https://github.com/danbri/factoidal-builds/actions/runs/46482701045)

BubbleWrap now carries staging open and write errors with the download effect. The existing download handler keeps the initiating document and history, reports the original I/O error, and adds a Console diagnostic. Dropping a failed writer removes its private partial file. HTTP body errors still follow the existing transfer error path. The Lean classifier and renderer are unchanged, and the added work runs only on the download path.

The offline Rust suite passed 26 tests, including a write failure after a successful chunk. The test checked that the original OS error survives, that the partial file disappears and that a pre-existing file retains its bytes. The new streaming regression used the verified signed e63 Apple Silicon renderer and a local fixture whose download directory was below a regular file. It checked that the result retained the Lean filename and URL, returned `NotADirectory`, and left the existing file and directory entries intact. Clippy passed with warnings denied. This branch has no rebuilt visible-window result.
