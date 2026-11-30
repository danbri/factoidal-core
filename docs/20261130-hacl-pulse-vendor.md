# HACL-Pulse source snapshot

[Vended sources and provenance](../third_party/hacl-pulse/PROVENANCE.md) record
the generated C distribution and its companion C files from one upstream
commit. The generated files stay byte-for-byte identical to the GitHub
Actions artefact, including their final blank lines. The snapshot has zero
build or runtime references, so it adds no work to a page load. Browser
timings were not collected.

## Checks

The received source and extraction archives matched the recorded SHA-256
values. All 11 vended files matched their source archive or extraction ZIP
entries. The original [HACL* snapshot](../third_party/hacl/PROVENANCE.md) is
unchanged.

The current [AES source gate](../tools/aes-gate.py) passes on the baseline.
With the snapshot staged, it reports two `round-functions` findings:

- `c/Hacl_Vec128.h` names AddRoundKey, MixColumns, ShiftRows and SubBytes.
- `dist/Hacl.c` names AddRoundKey, KeyExpansion, MixColumn, MixColumns,
  ShiftRows and SubBytes.

The gate applies to tracked source files. It reports these findings even
though no build uses the files. The source snapshot is queued on a local
work branch. It does not amend the AES gate or crypto policy.
