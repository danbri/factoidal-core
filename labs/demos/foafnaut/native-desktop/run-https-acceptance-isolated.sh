#!/usr/bin/env bash
# Run as root in a disposable Ubuntu container started with --network none.
set -euo pipefail

if [[ $# != 1 && ( $# != 2 || $2 != --browser ) &&
      ( $# != 3 || ($2 != --controls && $2 != --tabs && $2 != --long-links && $2 != --history) || ! $3 =~ ^[0-9a-f]{40}$ ) ]]; then
  echo "Usage: $0 UNPACKED_LINUX_CI_BUNDLE [--browser | {--controls|--tabs|--long-links|--history} SOURCE_SHA]" >&2
  exit 2
fi
if [[ ! -f /run/.containerenv && ! -f /.dockerenv ]]; then
  echo "Run the fixture inside a disposable Podman or Docker container" >&2
  exit 2
fi
if [[ $(ip -o link show | cut -d: -f2 | xargs) != lo ]]; then
  echo "Run the fixture in a fresh container with only a loopback interface" >&2
  exit 2
fi

lab=$(cd -- "$(dirname -- "$0")" && pwd -P)
bundle=$(cd -- "$1" && pwd -P)
shift
(cd "$bundle" && sha256sum -c SHA256SUMS)
if [[ $# == 2 ]]; then
  for marker in engine-source-commit.txt host-source-commit.txt; do
    if [[ $(cat "$bundle/$marker") != "$2" ]]; then
      echo "The bundle has the wrong $marker for $2" >&2
      exit 1
    fi
  done
fi
# The CI archive ships its top-level directory with mode 0700.
chmod o+rx "$bundle"
scratch=$(mktemp -d)
server=''
cleanup() {
  local code=$?
  if (( code != 0 )) && [[ -f $scratch/server.log ]]; then cat "$scratch/server.log" >&2; fi
  if [[ -n $server ]]; then
    kill -TERM "$server" 2>/dev/null || true
    wait "$server" 2>/dev/null || true
  fi
  rm -rf -- "$scratch"
}
trap cleanup EXIT

# Only this isolated network namespace has the fixture address. Lean sees
# a normal address from the resolver and applies its existing policy.
address=93.184.216.34
name=foafnaut-acceptance.test
wrong=foafnaut-wrong-name.test
ip link set dev lo up
ip addr add "$address/32" dev lo
printf '%s %s %s\n' "$address" "$name" "$wrong" >> /etc/hosts

openssl req -new -x509 -newkey rsa:2048 -nodes -sha256 -days 1 \
  -subj '/CN=Foafnaut isolated acceptance root' \
  -addext 'basicConstraints=critical,CA:TRUE' \
  -addext 'keyUsage=critical,keyCertSign,cRLSign' \
  -keyout "$scratch/root.key" -out "$scratch/root.crt" 2> "$scratch/openssl.log"
openssl req -new -newkey rsa:2048 -nodes -sha256 -subj "/CN=$name" \
  -keyout "$scratch/server.key" -out "$scratch/server.csr" 2>> "$scratch/openssl.log"
printf 'subjectAltName=DNS:%s\nextendedKeyUsage=serverAuth\n' "$name" > "$scratch/server.ext"
openssl x509 -req -in "$scratch/server.csr" -CA "$scratch/root.crt" -CAkey "$scratch/root.key" \
  -CAcreateserial -days 1 -sha256 -extfile "$scratch/server.ext" \
  -out "$scratch/server.crt" 2>> "$scratch/openssl.log"

chmod 755 "$scratch"
chown nobody:nogroup "$scratch/server.key"
as_guest=(setpriv --reuid 65534 --regid 65534 --clear-groups --bounding-set=-all --no-new-privs)
history_marker="$scratch/runtime/history-refreshed"
"${as_guest[@]}" python3 "$lab/serve-https-acceptance.py" "$address" \
  "$scratch/server.crt" "$scratch/server.key" --history-marker "$history_marker" > "$scratch/server.log" 2>&1 &
server=$!
deadline=$((SECONDS + 10))
until grep -qx Ready "$scratch/server.log"; do
  if ! kill -0 "$server" 2>/dev/null || (( SECONDS >= deadline )); then
    echo "The isolated fixture server did not start" >&2
    exit 1
  fi
  sleep 0.1
done

check_url=("$bundle/foafnaut-native-desktop" "$bundle/libweb-render.so" --check-url)
assert_refused() {
  if "${as_guest[@]}" "${check_url[@]}" "$1" > "$scratch/refused.log" 2>&1; then
    echo "Expected TLS refusal of $1" >&2
    cat "$scratch/refused.log" >&2
    exit 1
  fi
  if ! grep -q '^Error: ' "$scratch/refused.log"; then
    cat "$scratch/refused.log" >&2
    exit 1
  fi
  printf 'PASS: %s\n' "$2"
}
first="https://$name:8443/index.html"
assert_refused "$first" "untrusted TLS issuer refused"
install -m 644 "$scratch/root.crt" /usr/local/share/ca-certificates/foafnaut-acceptance.crt
update-ca-certificates > "$scratch/trust.log" 2>&1
"${as_guest[@]}" "${check_url[@]}" "$first"
assert_refused "https://$wrong:8443/index.html" "incorrect TLS hostname refused"

install -d -m 700 -o nobody -g nogroup "$scratch/runtime"
export XDG_RUNTIME_DIR="$scratch/runtime"
export XDG_CACHE_HOME="$scratch/runtime"
if [[ ${1:-} == --tabs ]]; then
  "${as_guest[@]}" xvfb-run -a -s '-screen 0 800x600x24' \
    python3 "$lab/smoke-linux-controls.py" "$bundle" "$first" --tabs
  exit
fi
if [[ ${1:-} == --controls ]]; then
  "${as_guest[@]}" xvfb-run -a -s '-screen 0 800x600x24' \
    python3 "$lab/smoke-linux-controls.py" "$bundle" "https://$name:8443/controls.html"
  exit
fi
if [[ ${1:-} == --long-links ]]; then
  "${as_guest[@]}" xvfb-run -a -s '-screen 0 800x600x24' \
    python3 "$lab/smoke-linux-https-acceptance.py" "$bundle" "https://$name:8443/long-links.html" \
    --browser --long-links
  exit
fi
if [[ ${1:-} == --history ]]; then
  "${as_guest[@]}" xvfb-run -a -s '-screen 0 800x600x24' \
    python3 "$lab/smoke-linux-controls.py" "$bundle" "$first" --history-marker "$history_marker"
  exit
fi
"${as_guest[@]}" xvfb-run -a -s '-screen 0 800x600x24' \
  python3 "$lab/smoke-linux-https-acceptance.py" "$bundle" "$first" "$@"
