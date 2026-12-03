#!/usr/bin/env bash
# lean-shared-cache.sh: settings for Lake's local artifact cache, shared by all agent worktrees
# of one user on one machine (https://github.com/danbri/factoidal-core/issues/1390).
#
# Use:   eval "$(tools/lean-shared-cache.sh)"     then run lake as usual, from formal/lean4.
#
# What it does: prints three export lines.
#   LAKE_CACHE_DIR         the cache directory; default $HOME/.cache/factoidal-lake (set
#                          FACTOIDAL_LAKE_CACHE to change it).
#   LAKE_ARTIFACT_CACHE    true: each build puts its outputs in the cache (Lake's default is
#                          read only).
#   LAKE_RESTORE_ARTIFACTS true: each output taken from the cache is also put in
#                          .lake/build, because build-web-render.sh reads .lake/build/lib/lean
#                          and .lake/build/ir as files.
# Measured on 2026-12-03 (Lean 4.33.1, record docs/designissues/2026-12-03-lean-build-caching.md
# section 6): a new worktree with no .lake, whose sources equal those of a cached build, built
# the lab's formal targets in 25 s with 0 modules compiled (1085 reused); the outputs were equal
# by sha256. A tree that was built without the cache fills the cache with no compile: run
# `lake build <targets>` in it once with these settings (4.5 s for 1094 jobs).
#
# What it does not do:
#   - It does not fill the cache from CI and does not upload anything (lake cache get/put).
#   - It does not change the lakefile. A shell without these settings reads the cache but does
#     not write to it.
#   - Restored files are hard links into the cache, read only (mode 0444), with the time of
#     their first build. Never edit a file in .lake/build in place. LAB_SKIP=1 of
#     build-web-render.sh compares with each module's .trace for this reason. The cache and
#     the worktrees must be on one file system, or Lake copies each file.
#   - A module taken from the cache prints no messages: no warnings and no `#print axioms`
#     lines in the build log.
#
# Do NOT use it in the CI gate (.github/workflows/verify-lean4.yml): its hygiene audit
# (tools/lean-hygiene-audit.py --build-log) reads the `#print axioms` output of the build log,
# and a module that Lake restores prints nothing.
#
# `lake cache --help` (4.33.1) names no size limit and no prune command, only `lake cache
# clean`, which removes all of it. Check `du -sh` of the directory in the weekly disk audit.
set -euo pipefail
case "${1:-}" in
  ''|--print) ;;
  -h|--help) sed -n '2,37p' "$0"; exit 0;;
  *) echo "usage: eval \"\$($0)\"" >&2; exit 2;;
esac
DIR=${FACTOIDAL_LAKE_CACHE:-$HOME/.cache/factoidal-lake}
mkdir -p "$DIR"
printf 'export LAKE_CACHE_DIR=%q\n' "$DIR"
printf 'export LAKE_ARTIFACT_CACHE=true\n'
printf 'export LAKE_RESTORE_ARTIFACTS=true\n'
