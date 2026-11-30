# Native link hit testing by frame token

Clicking whitespace on the W3C technical reports index caused the signed `e63b44d44` desktop build to exit. It sent the entire link-region list from the rendered frame back to Lean before the first hit test. The list exceeded the existing 1 MiB decoder limit. The same input-independent error can occur when clicking an actual link on a sufficiently large page.

The native host requests an opaque token for each frame and publishes it only after presentation succeeds. It supplies the previously presented token when requesting a new frame. For a press or release it submits the token and two coordinates to the same Lean session. The link gesture, destination and tab decision still come from Lean. The host does not parse link regions or raise the decoder limit.

Twenty-six ordinary native host checks passed. Installed-engine tests for pointer routing, scrolling, switching tabs and Console now exercise the frame tokens and require a matching renderer. The token path does not add a native ABI symbol. Other desktop paths can still use their existing interface.

The first integrated Linux build reached the full `WebDocument` module and rejected the indentation of the uncached plain-frame call. The corrected branch places both final arguments under the call. A bounded Lean check of that exact extracted branch passed. The full renderer and its installed package still need their own results.

The hosted installed tests of `fea918cce` passed 20 probes. The wheel probe confirmed the offset and link hit, then failed its old requirement for identical frames immediately after scrolling back to the top. That frame now draws the scroll indicator. The updated probe verifies that the indicator is present on the wheel frame and that a subsequent untouched frame matches the original. This is an assertion change. The running `b9952236f` renderer build can still verify the click fix, and the updated probe needs a matching installed replay.

The same visible Linux replay failed on `fea918cce` and passed on `b9952236f`. Its fixture produced 1,171,786 bytes of link regions in the legacy wire format. The old package exited on the whitespace click. The current package survived that click, followed Next and returned with toolbar Back. [Before](https://github.com/danbri/factoidal-builds/actions/runs/46495140571) · [After](https://github.com/danbri/factoidal-builds/actions/runs/46497421511)

The Apple Silicon package uses `b9952236f` for both host and engine. The installed-engine run passed all 22 probes, including the shifted link hit and resting scroll frame. It compiled the wheel assertion from `1bb90611b` after verifying the production source was byte-identical. The local copy passed the signature and 76 file checksum checks. [Apple Silicon package](https://github.com/danbri/factoidal-builds/actions/runs/46489709056/artifacts/15415970415) · [Installed probes](https://github.com/danbri/factoidal-builds/actions/runs/46498660827)

The exact Mac host ran a display-free public-site smoke. It loaded the W3C technical reports index in 19.75 seconds and followed Wikipedia's redirect to its Main Page in 5.33 seconds. Slashdot returned a rendered page in 15.13 seconds, with the contents of the cookie prompt unverified. These are single smoke observations. The physical trackpad and whitespace retest on the live W3C page remains open.

The exact Linux window passed an independent toolbar history replay. Back restored the first page, Forward restored the second page, and Reload displayed a fresh response at the same second-page URL. The archive checksum still matched after the replay. [Toolbar history replay](https://github.com/danbri/factoidal-builds/actions/runs/46500293281/job/142136165992)

A follow-up fixture held an HTTPS response while checking the actual window pixels. The browser retained the old page and drew the loading rail. Stop cleared the rail and kept that page visible. The replay then repeated ordinary address entry, Back, Forward and fresh Reload successfully. [Loading and Stop replay](https://github.com/danbri/factoidal-builds/actions/runs/46502467874)
