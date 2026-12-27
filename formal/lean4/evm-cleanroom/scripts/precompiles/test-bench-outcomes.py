#!/usr/bin/env python3
"""Check the success-only native --bench transport against real CLI outcomes."""
import subprocess
import sys
import tempfile
from pathlib import Path


def check(binary):
    sha = 'shanghaiPlus 2 72 616263'
    empty = 'osaka 256 6900 -'
    extra = 'shanghaiPlus 2 100 616263'
    unavailable = 'shanghaiPlus 10 100000 -'
    short = 'shanghaiPlus 2 71 616263'
    invalid = 'cancunPlus 10 100000 -'
    # Retain the ModExp pre-Osaka local-resource refusal guard's exact input.
    header = ''.join(f'{n:064x}' for n in (1, 1048577, 1)) + '02'
    resource = f'shanghaiPlus 5 {1 << 80} {header}'

    def invoke(lines, repeats):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'cases.txt'
            path.write_text('\n'.join(lines) + '\n', encoding='ascii')
            return subprocess.run([binary, '--bench', str(path), str(repeats)],
                                  capture_output=True, text=True, timeout=30)

    def rows(done, expected):
        records = done.stdout.splitlines()
        if len(records) != len(expected):
            raise AssertionError(f'row count: {records!r}')
        for record, metadata in zip(records, expected):
            values = tuple(map(int, record.split()))
            if len(values) != 7 or values[:3] != metadata:
                raise AssertionError(f'wrong row: {record!r}')
            low, p50, p95, high = values[3:]
            if not 0 <= low <= p50 <= p95 <= high:
                raise AssertionError(f'bad timing: {record!r}')

    count = 0
    for repeats in (1, 3):
        done = invoke([sha, empty, extra], repeats)
        if done.returncode != 0 or done.stderr:
            raise AssertionError(f'positive cases failed: {done.stderr!r}')
        rows(done, [(2, 3, 72), (256, 0, 6900), (2, 3, 72)])
        count += 1
    for line, error in ((unavailable, 'benchmark case: refuse unavailable'),
                        (short, 'benchmark case: fail'),
                        (invalid, 'benchmark case: fail'),
                        (resource, 'benchmark case: refuse resource-limit'),
                        ('malformed', 'input error: expected: PROFILE ADDRESS GAS HEX')):
        done = invoke([line], 3)
        if done.returncode != 2 or done.stderr.strip() != error:
            raise AssertionError(f'wrong refusal: {done.returncode}, {done.stderr!r}')
        rows(done, [])
        count += 1
    done = invoke([sha, unavailable, empty], 3)
    if done.returncode != 2 or done.stderr.strip() != 'benchmark case: refuse unavailable':
        raise AssertionError('mixed batch must stop at first refusal')
    rows(done, [(2, 3, 72)])
    count += 1
    done = invoke([sha], 0)
    if done.returncode != 2 or done.stderr.strip() != 'REPEATS must be positive':
        raise AssertionError('zero repeats accepted')
    rows(done, [])
    count += 1
    return count


if __name__ == '__main__':
    print(f'{check(sys.argv[1])} native benchmark outcome checks passed')
