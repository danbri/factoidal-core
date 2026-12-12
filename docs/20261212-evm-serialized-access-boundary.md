# Serialized access-list refusal boundaries — 2026-12-12

Related: #1223, #725, #652, #1085. Test-only branch from #1629 `cc8a492708b975e1f05e141b8dfc185c6c5e201a`; not a replacement landing candidate.

## Observable model

EIP-2930 access tuple grammar: exactly two members, a 20-byte byte-string address and a list of 32-byte byte-string storage keys. Type-2 raw envelope retains all non-edited signed fields. On the current implementation, the local tuple member cap (3) is checked before exact arity: a fourth field yields indeterminate resourceLimit, not consensus-invalid. The typed parity and destination checks precede the access list, which precedes signature recovery. A valid creation before a malformed entry must preserve first-failing index 1. Future proof: refinement of SignedTransaction.readAccess/readAccessList/admitEntry/runOne against typed RLP grammar, including distinct resource refusal and first-failure index. No theorem or protocol source is changed here.

## Local evidence

Pinned original comparator blob 778975385f3b6e23e3e5ce9ac94fee085dd93900. Ran the dependency-free static fixture, comparator and runner selftests in an isolated V8 JavaScript evaluator with imports removed and process.argv set to --selftest (the static branch does not use imported Node APIs). Old 57 / new 76 static cases; old/new results:

```json
{
  "before": [
    {
      "comparator": {
        "cases": 57,
        "acceptedMockResponses": 60,
        "rejectedMockResponses": 270
      },
      "runner": {
        "acceptedMockProcesses": 57,
        "rejectedMockProcesses": 10,
        "allControlsStoppedAtSecondCase": true
      }
    }
  ],
  "after": [
    {
      "comparator": {
        "cases": 76,
        "acceptedMockResponses": 79,
        "rejectedMockResponses": 365
      },
      "runner": {
        "acceptedMockProcesses": 76,
        "rejectedMockProcesses": 10,
        "allControlsStoppedAtSecondCase": true
      }
    }
  ]
}
```

All 57 retained static requests and expectations byte-identical in JSON. 57 independent RLP/anchor/index/field checks passed on 19 new fixtures. Three exact additive/reversible source edit anchors. Expected full native inventory 157 (138 retained + 19); not run locally. The dynamic existing oracle cases are unchanged. Actual native, compiled/proof/runtime and full retained CI are outstanding. No new dependency, key, wallet, release or gate edits. Local Lean and shared build coordination unavailable. Keep #1629 unchanged pending repository recursion, exact-head Linux and premerge gates.
