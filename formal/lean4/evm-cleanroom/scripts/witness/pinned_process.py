"""Test-only native runner. No protocol decisions or runtime implementation.
Caller must independently obtain the expected binary SHA256 from a qualified build.
A successful process is not by itself evidence of protocol conformance.
"""
import hashlib, json, os, pathlib, re, selectors, signal, subprocess, time

MAX_STDOUT = 64 * 1024 * 1024 + 1  # production CLI's 64 MiB JSON plus newline
MAX_STDERR = 1024 * 1024  # runner policy, not protocol policy

class ProcessFailure(ValueError):
    pass

def sha_file(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def strict_json(raw):
    def unique(pairs):
        result = {}
        for k, v in pairs:
            if k in result:
                raise ValueError('duplicate JSON key: ' + k)
            result[k] = v
        return result
    def bad_constant(s):
        raise ValueError('non-JSON constant: ' + s)
    if isinstance(raw, bytes):
        raw = raw.decode('utf-8', errors='strict')
    return json.loads(raw, object_pairs_hook=unique, parse_constant=bad_constant)

def run_pinned(binary, pin, args, input_path, input_bytes, expected_rc=0,
               timeout=240, stdout_limit=MAX_STDOUT, stderr_limit=MAX_STDERR):
    binary = pathlib.Path(binary).resolve(strict=True)
    input_path = pathlib.Path(input_path).resolve(strict=True)
    if not re.fullmatch(r'[0-9a-f]{64}', pin) or sha_file(binary) != pin:
        raise ProcessFailure('unqualified binary digest')
    if input_path.read_bytes() != input_bytes:
        raise ProcessFailure('input mismatch before launch')
    if min(timeout, stdout_limit, stderr_limit) <= 0:
        raise ValueError('invalid runner limit')
    # Keep the leader unreaped until group cleanup, so its PID cannot be
    # recycled as an unrelated process-group ID. This test runner requires
    # POSIX waitid with WNOWAIT; fail closed on unsupported hosts.
    if not all(hasattr(os, name) for name in ('waitid', 'P_PID', 'WEXITED', 'WNOHANG', 'WNOWAIT')):
        raise ProcessFailure('non-reaping wait unavailable')
    # Private process group: on failure only terminate processes in our group.
    p = subprocess.Popen([str(binary), *args, str(input_path)], stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    streams = {p.stdout: bytearray(), p.stderr: bytearray()}
    limits = {p.stdout: stdout_limit, p.stderr: stderr_limit}
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as sel:
            for s in streams:
                os.set_blocking(s.fileno(), False)
                sel.register(s, selectors.EVENT_READ)
            while sel.get_map():
                remain = deadline - time.monotonic()
                if remain <= 0:
                    raise ProcessFailure('process timeout')
                for key, _ in sel.select(remain):
                    s = key.fileobj
                    try:
                        chunk = os.read(s.fileno(), min(65536, limits[s] - len(streams[s]) + 1))
                    except BlockingIOError:
                        continue
                    if not chunk:
                        sel.unregister(s)
                    elif len(streams[s]) + len(chunk) > limits[s]:
                        raise ProcessFailure('stdout limit' if s == p.stdout else 'stderr limit')
                    else:
                        streams[s].extend(chunk)
            while True:
                remain = deadline - time.monotonic()
                if remain <= 0:
                    raise ProcessFailure('process timeout')
                # Do not call Popen.poll/wait here: they reap the leader.
                if os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
                    break
                time.sleep(min(0.01, remain))
    finally:
        # The group may outlive a normally exited leader even if all pipes
        # are closed. Signal before reaping, on both success and failure.
        # Processes that deliberately create a separate group are not covered.
        try:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            rc = p.wait(timeout=5)
        finally:
            for s in streams:
                s.close()
    if sha_file(binary) != pin or input_path.read_bytes() != input_bytes:
        raise ProcessFailure('binary/input changed')
    if rc != expected_rc:
        raise ProcessFailure('unexpected exit status')
    return rc, bytes(streams[p.stdout])
