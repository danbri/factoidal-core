#!/usr/bin/env bash
# The n, 2n, 4n check of Render.Plan.of (skills/danbri-function-precrime-checkers), issue
# https://github.com/danbri/factoidal-core/issues/1384 (audio plan cost). Builds and runs
# `webaudio-plan-scale` (formal/lean4/Harness/WebAudioPlanScale.lean): 100, 200, 400 and 800 chains
# of oscillator and gain into the destination, with and without a feedback delay; the time of each
# doubling must be at most 2.5 times the one before (floor 0.5 ms). Today an expected failure of
# issue 1384 (Kahn's loop is quadratic): exit 0 with XFAIL, exit 1 when it passes unexpectedly.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT/formal/lean4"
lake build webaudio-plan-scale
RC=0
lake exe webaudio-plan-scale 100 5 || RC=$?
exit $RC
