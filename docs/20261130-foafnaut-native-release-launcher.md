# Foafnaut native release launcher

On Apple Silicon, the unqualified `foafnaut` command selects BubbleWrap.
Run `foafnaut --update` to install it. `foafnaut https://example.org/` opens
the page with the address field and Back control. `foafnaut --which` verifies
the package, `foafnaut --list` lists the installed native releases, and
`foafnaut --version` asks the selected package for its build identity.
An old Deno installation can be opened with `foafnaut --deno` and updated
separately with `foafnaut --deno --update`.

The native launcher also prints `foafnaut --update` on Apple Silicon when the
managed package needs to be installed or its source metadata needs repair.
The Linux recovery command includes `--native`.

`foafnaut --native --update` installs the newest published native release of
main for Apple silicon or Linux x86-64. `foafnaut --native --which` verifies the
selected package. `foafnaut --native https://example.org/` starts it, and
`foafnaut --native --browser https://example.org/` requests the browser controls.
These launch commands use the installed files without a network check.
`foafnaut --native --latest` checks for an update before launching, and can still
run the verified installed native release if the update fails.

The launcher uses the matching release set in `danbri/factoidal-builds`.
It checks each candidate against main in the source repository, including
candidates from the per-set latest pointer. It verifies the archive digest
against `build-info.json`, then verifies the package checksums and the host
and engine source commits before atomically selecting the installation under
`~/.foafnaut/native-releases/`. Failed checks leave the selected installation
in place. The ordinary native launch also verifies the installed package.

An extracted directory selected by `FOAFNAUT_NATIVE_PACKAGE`, `nativePackage`
in `config.json` takes precedence on launch. `--bleeding-edge` uses one of these
local native packages on macOS. `foafnaut --deno --bleeding-edge` opens a local
Deno app. Explicit `--native` also checks the old `~/.foafnaut/native` preview
directory. `--latest` honours the selected extracted package. `--update` can
install a published release alongside it. The default on Linux is unchanged.

The CLI tests use temporary homes, generated archives and simulated GitHub
responses. They cover both package layouts, selection by distance from main,
pointer validation, offline launch, failure recovery and the retained Deno
and extracted-package entries. These tests verify the installer, selection and
argument forwarding. The GUI and gated publication workflow are checked
separately.
