"""Check the isolated Prague diagnostic, not the full-corpus ratchet."""
import json
import sys
from pathlib import Path

REL = 'for_prague/ported_static/stSpecialTest/block504980/block504980.json'
ID = 'tests/ported_static/stSpecialTest/test_block504980.py::test_block504980[fork_Prague-state_test]'
COUNTS = {'Prague': {'pass': 1, 'fail': 0, 'unsupported': 0, 'not-executed': 0}}


def check(report, rows):
    if report['forks'] != ['Prague'] or report['jobs'] != 1:
        raise ValueError('wrong diagnostic selection')
    if report['counts'] != COUNTS or report['evidenceProblems'] != []:
        raise ValueError('diagnostic did not produce one clean pass')
    shards = report['shards']
    if len(shards) != 1 or shards[0]['fork'] != 'Prague' or shards[0]['files'] != 1:
        raise ValueError('wrong shard inventory')
    if shards[0]['timedOut'] != [] or shards[0]['nonzeroExit'] != []:
        raise ValueError('diagnostic invocation did not complete')
    if len(rows) != 1:
        raise ValueError('wrong diagnostic case inventory')
    row = rows[0]
    if (row['file'], row['id'], row['fork'], row['index'], row['verdict']) != (REL, ID, 'Prague', 0, 'pass'):
        raise ValueError('wrong diagnostic case identity or verdict')


def main(directory):
    try:
        report = json.loads((directory / 'scoreboard.json').read_text())
        rows = [json.loads(line) for line in (directory / 'cases.jsonl').read_text().splitlines()]
        check(report, rows)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        print(f'isolated Prague diagnostic: {exc}', file=sys.stderr)
        return 1
    print('isolated Prague diagnostic: exact case passed')
    return 0


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: check-isolated-prague.py TRIAL_DIRECTORY')
    sys.exit(main(Path(sys.argv[1])))
