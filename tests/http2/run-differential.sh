#!/usr/bin/env bash
# Differential check of the Lean HTTP/2 client against the Python h2 library (an
# independent implementation, used as a test oracle only): h2 reads the client's
# opening octets (preface, SETTINGS, WINDOW_UPDATE, HEADERS, DATA), answers with
# SETTINGS, HEADERS and DATA in three frames; the Lean client reads the answer;
# h2 reads the client's second output (SETTINGS ACK, the rest of the body).
# Needs: pip install h2. Issue: https://github.com/danbri/factoidal-core/issues/1330
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean4=$(cd "$here/../../formal/lean4" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$lean4" && lake build L4Factoidal.HTTP.H2.Client >/dev/null)
(cd "$lean4" && lake env lean --run "$here/H2Differential.lean") > "$work/client1.hex"
(cd "$work" && python3 -I "$here/h2_server_transcript.py")
(cd "$lean4" && lake env lean --run "$here/H2Differential.lean" "$work/server1.hex") > "$work/client2.txt"
head -1 "$work/client2.txt"
grep -q '^complete 200 40000 ' "$work/client2.txt"
(cd "$work" && python3 -I "$here/h2_server_transcript.py") 2>&1 | grep -q "second read events \['SettingsAcknowledged', 'DataReceived', 'StreamEnded'\] 4465"
echo "PASS: h2 server and Lean client agree (request 70000 octets, response 40000 octets)"
