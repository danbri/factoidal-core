#!/bin/bash
# pull-window.sh NAME [OUT_DIR] [SOURCE]
#
# Copy the picture that the iOS test app writes of its own window 3 s after start
# (`Documents/window.png`, console line {"bubblepopSnapshot":PATH,"ok":1}) from the phone to
# OUT_DIR/window-NAME.png (OUT_DIR default: the current directory). Run it after each phone run:
# the next start of the app writes the file again. SOURCE: another file of Documents, for example
# window-1500.png of -BubblePopSnapshotAt 1500,3000 (its console line gives the view time, the
# page clock and the page clock of the frame shown before).
#
# The device id is read from the environment (BUBBLEPOP_DEVICE); it is never written in the
# repository. BUBBLEPOP_BUNDLE_ID is the bundle id of the app (default: the view probe).
#
# Use: a first check of the picture of a new path on the device (2026-12-03: the picture of a
# compositor layers run beside the picture of a plain run). It is not a compare at an equal
# animation time: the two pictures are at 3 s of wall time, and the page can be at different
# animation times. The compare at equal times is the Linux `layers_run` test.
set -u
name=${1:?usage: pull-window.sh NAME [OUT_DIR] [SOURCE]}
out=${2:-.}
source=${3:-window.png}
case "$source" in
  */*|..*|"") echo "pull-window: SOURCE is a file name in Documents" >&2; exit 2 ;;
esac
dev=${BUBBLEPOP_DEVICE:?set BUBBLEPOP_DEVICE to the device id (xcrun devicectl list devices)}
bundle=${BUBBLEPOP_BUNDLE_ID:-org.factoidal.foafnaut.ios-view-probe}
rc=0
xcrun devicectl device copy from --device "$dev" --domain-type appDataContainer \
  --domain-identifier "$bundle" --source "Documents/$source" \
  --destination "$out/window-$name.png" > "$out/pull-window-$name.log" 2>&1 || rc=$?
echo "pull-window $name exit=$rc $(ls -la "$out/window-$name.png" 2>/dev/null | awk '{print $5, "bytes"}')"
exit "$rc"
