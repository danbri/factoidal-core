# 16 December 2026 — native boundary adapters

Follow-up to #1698, #846 and #858. Scope: https://github.com/danbri/factoidal-core/issues/846#issuecomment-7789831441. Base b6f51a9ce15aa9bd6629be537d440fbaec276cb8; fixture de9c38bab00f261f643d7ceaebb8af128a8953bd; prior harness 21fb4b1f7a26603063e3ad587df4494d1845cf77.

The existing three published adapters are integrated into the full-block harness and normal ordered native CI. All 169 case IDs, block hashes and expected outcomes are checked against their published inventory. All four retained modes remain. No Lean, runtime, dependency or theorem source changes. V8 executed the edited source with mocked Node file/hash IO (actual source/fixture Git blobs independently checked through GitHub); no native process was executed. Three malformed CLI invocations refused. Results:

```json
[
  {
    "mode": "",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 10,
    "acceptedMockResponses": 10,
    "rejectedMockResponses": 462,
    "acceptedWireControls": 54,
    "rejectedDuplicateWireControls": 176
  },
  {
    "mode": "pos-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 13,
    "acceptedMockResponses": 13,
    "rejectedMockResponses": 564,
    "acceptedWireControls": 63,
    "rejectedDuplicateWireControls": 184
  },
  {
    "mode": "fee-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 22,
    "acceptedMockResponses": 22,
    "rejectedMockResponses": 1034,
    "acceptedWireControls": 96,
    "rejectedDuplicateWireControls": 344
  },
  {
    "mode": "replay-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 9,
    "acceptedMockResponses": 9,
    "rejectedMockResponses": 338,
    "acceptedWireControls": 18
  },
  {
    "mode": "empty-fee-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 42,
    "acceptedMockResponses": 42,
    "rejectedMockResponses": 1890,
    "acceptedWireControls": 84
  },
  {
    "mode": "blob-cap-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 39,
    "acceptedMockResponses": 39,
    "rejectedMockResponses": 1796,
    "acceptedWireControls": 78
  },
  {
    "mode": "gas-floor-",
    "fixtureBlob": "de9c38bab00f261f643d7ceaebb8af128a8953bd",
    "cases": 88,
    "acceptedMockResponses": 88,
    "rejectedMockResponses": 6099,
    "acceptedWireControls": 176
  }
]
```

Native qualification on the new exact tree remains required. The generic header-pair-refused classification remains a known indeterminate resource/pair ambiguity. Separate draft branch based on the qualification candidate, not a competing renderer/landing branch. No external build dispatch, release or merge.
