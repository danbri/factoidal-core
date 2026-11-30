# Foafnaut native release launcher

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
in `config.json` or an existing `~/.foafnaut/native` takes precedence on launch.
`--native --latest` honours that choice. Explicit `--native --update` can install
a published release alongside the override. The platform default and
`--deno` continue to select their existing launcher and build paths.

The CLI tests use temporary homes, generated archives and simulated GitHub
responses. They cover both package layouts, selection by distance from main,
pointer validation, offline launch, failure recovery and the retained Deno
and extracted-package entries. These tests verify the installer, selection and
argument forwarding. The GUI and gated publication workflow are checked
separately.
