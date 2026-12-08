# Enrichment of Foafnaut pod data with a local language model (2026-12-08)

Status: proposal for owner review. Tracking: https://github.com/danbri/factoidal-core/issues/1522
(LLM enrichment of pod bookmarks and history).

Owner, 2026-12-08, verbatim: "Lets gocus on Cloud pods for now, including enrichment via llm.
Search laptop under danbri/working/ for Qwen and Inkling tests related to this".
Owner, 2026-12-07, verbatim: "I look fwd to being able to save bookmarks into cloud from either
phone or from laptops, and to them build AI enrichments against that pod (later...)".

Related records: `docs/designissues/2026-12-08-foafnaut-profile-storage.md` (where bookmarks and
history are stored), `docs/designissues/2026-10-12-capability-aware-planner.md` section 15 (LLM
operations as approximate capabilities), `docs/designissues/2026-10-25-tabular-and-source-models.md`
section 4 (network retrieval records), `docs/designissues/2026-10-25-lws-dataset-view.md` (a pod as
a dataset), https://github.com/danbri/factoidal-core/issues/1500 (bookmarks in a remote LWS pod).

## 1. What exists today

- Pod: `https://foafos-xmpp.fly.dev:8443/` (`deploy/foafos-xmpp/README.md`), bearer token. Test data
  only.
- Input, read on 2026-12-08 by the probe of section 9: the listing of `/foafnaut/bookmarks/` has 1
  member, `/foafnaut/bookmarks/03e0e6ad14aa088d.jsonld` (HTTP 200, 613 bytes, ETag
  `"1796740522-bf96c72e"`, `@type` `BookmarkAction`, object URL `https://example.org/`, 0 keywords).
  The Moto phone wrote it at 14:35 UTC, with `/foafnaut/history/2026-12-08.jsonld`.
- Layout and decisions in Lean: `labs/demos/foafnaut/WebState.lean` (`bookmarkPath`,
  `historyPath`, `kindOf`, `podKind`), the sync client `labs/demos/foafnaut/WebPod.lean` over
  `L4Factoidal/LWS/Client/*`. `kindOf "/foafnaut/enrichment/..."` is `.other` and `podKind` is
  false for it, so the browser's sync today neither reads nor overwrites an enrichment resource.
- Planner: `L4Factoidal/Planner/Kinds/Llm.lean` describes an LLM operation as a capability with
  exactness `approximate` (a document that says `exact` is refused), cost, latency and optional
  confidence; `llmImpl` calls a function `model -> prompt -> Option String` (a mock in tests).
- Pod as a source: `L4Factoidal/Dataflow/LwsSource.lean` (`lwsSource_query_sound`, under the
  named assumption `lwsReadsAtSnapshot`).
- Local models on the owner's Mac (M1 Air, 16 GB), from files under `/Users/danbri/working/`:
  - `sandbox/localhosted/mlxchat.sh`: `mlx_lm.server`, model `mlx-community/Qwen3-14B-4bit`,
    OpenAI-style API on port 8080, bound to `0.0.0.0`. No measurement is recorded there.
  - `gs1w3czurichworkshop/leonie-jumper/` (a Codex session, 2026-09-08): MLX-VLM 0.7.0,
    `Qwen3.5-4B-4bit` (revision `0e7ffd5c629ef7719d4cbc04069232580bfa9d9c`) and `Qwen3.5-2B-4bit`,
    text and vision, a LoRA pipeline. Measured, single short runs (`analysis/VERIFICATION.md`):
    4B text 20.3 generated tokens/s, 123 prompt tokens/s, peak MLX memory 3.59 GB, load 3.56 s,
    first text 2.13 s after load; 2B text 43.6 tokens/s, 2.07 GB. Its quality notes apply here:
    the 4B answer added a claim that the source contradicted ("Model output must not substitute
    for inspecting the source").
  - State on 2026-12-08: no model weights are on the Mac (`leonie-jumper/models/` is empty, its
    `.venv` is gone, no `~/.cache/huggingface/hub`). `mlx_lm.server` is installed
    (`~/Library/Python/3.9/bin`). A first run needs a download (about 2.5 GB for the 4B model);
    free disk is 23 GiB.
  - No file named "Inkling" was found.

## 2. What enrichment means here

An enrichment is a statement made by a model about a resource of the person's pod. Four kinds, in
this order:

1. Bookmark topics: keywords and a topic list for one bookmarked page.
2. Bookmark summary: two or three sentences about the bookmarked page.
3. Links between bookmarks: pairs of bookmarks that the model says are related, with a reason.
4. History by day: groups of the pages of one history day (`/foafnaut/history/<day>.jsonld`), each
   group with a label.

Kinds 1 and 2 need the page text. The page is fetched for the enrichment, and that fetch is a
network retrieval with its own record (owner rule of 2026-10-25). Kinds 3 and 4 need only text that
is already in the pod (titles, URLs, earlier enrichments).

An enrichment is never written into the bookmark. The bookmark's `keywords` are the person's; a
model's keywords go in a separate resource with provenance.

## 3. Resource layout on the pod

One container, one resource per input resource and kind:

    /foafnaut/enrichment/bookmarks/<bookmark id>.jsonld     kinds 1 and 2
    /foafnaut/enrichment/links/<run day>.jsonld             kind 3
    /foafnaut/enrichment/history/<day>.jsonld               kind 4

`<bookmark id>` is the name of the bookmark resource (`hex16 (fnv1a url)`), so the path follows from
the bookmark path with no lookup. Proposed document, JSON-LD with schema.org and PROV-O:

```json
{
  "@context": ["https://schema.org/", {"prov": "http://www.w3.org/ns/prov#"}],
  "@id": "",
  "@type": ["CreativeWork", "prov:Entity"],
  "about": {"@id": "../../bookmarks/03e0e6ad14aa088d.jsonld"},
  "keywords": ["example domain", "documentation"],
  "abstract": "A placeholder page of IANA for use in examples.",
  "creativeWorkStatus": "machine-generated",
  "prov:wasGeneratedBy": {
    "@type": "prov:Activity",
    "prov:startedAtTime": "2026-12-08T16:00:00Z",
    "prov:endedAtTime": "2026-12-08T16:00:21Z",
    "prov:wasAssociatedWith": {
      "@type": ["SoftwareApplication", "prov:SoftwareAgent"],
      "name": "mlx-community/Qwen3.5-4B-4bit",
      "softwareVersion": "0e7ffd5c629ef7719d4cbc04069232580bfa9d9c",
      "runtimePlatform": "mlx-lm on Apple M1"
    },
    "prov:used": [
      {"@id": "../../bookmarks/03e0e6ad14aa088d.jsonld",
       "etag": "\"1796740522-bf96c72e\"", "sha256": "c5575abf..."},
      {"@id": "https://example.org/", "retrieval": "<retrieval record id>", "sha256": "..."}
    ],
    "promptTemplate": "foafnaut-bookmark-topics-1",
    "promptSha256": "...",
    "decoding": {"temperature": 0, "maxTokens": 256}
  }
}
```

`creativeWorkStatus: machine-generated` and the `prov:wasAssociatedWith` agent are the facts that
the browser reads to mark the item. The ETag and hash of each input say which version of the input
the enrichment is about: when the bookmark's ETag changes, the enrichment is stale. Exact property
names (for example `etag`, `promptSha256`, `decoding`, which are not in schema.org or PROV-O) are a
stage 1 decision; they go in a small local context, not as new terms in the schema.org namespace.

The enrichment container gets its own access rule later: a person may give a model agent write
access to `/foafnaut/enrichment/` and only read access to `/foafnaut/bookmarks/`.

## 4. Where it runs

1. Stage 1: the owner's Mac, a local model through `mlx_lm.server` on `127.0.0.1` (not `0.0.0.0`,
   as `mlxchat.sh` binds today). Default model: Qwen3.5-4B-4bit, because it is measured on this
   Mac (20 tokens/s, 3.6 GB). Qwen3-14B-4bit is a later comparison: it needs about 8 GB and is not
   measured here.
2. Later: a cloud model (an explicit opt-in per pod, because page text leaves the person's
   devices), or a model on the phone.

The runner is a client of the pod, the same as the browser. It needs no server of its own. It runs
on demand first: one command reads the pod, enriches what is missing or stale, and writes.

## 5. What is in Lean and what is host I/O

In Lean (one module, `L4Factoidal/Foafnaut/Enrichment.lean` or next to `WebState`):

- The resource layout: `enrichmentPath : bookmark path -> path`, the kind of an enrichment path,
  and the rule that `podKind` stays false for it (the browser's sync does not write it).
- The decision of what to enrich: given a listing and the existing enrichments with their `used`
  ETags, the list of tasks (missing, stale, or refused by policy). It is a pure function with
  `#guard` tests and a theorem that it never returns a task whose output path is a bookmark or
  history path.
- The prompt: the template and its slots, and the prompt hash.
- The check of the model's answer: a JSON object with the expected fields, string lengths and list
  sizes in bounds; an answer that fails the check gives no resource (as `Llm.llmImpl` does).
- The provenance record: built from the inputs, the model identity and the times; the writer of the
  JSON-LD document.
- The policy: which model locations are allowed (`local` by default), which pages may be fetched
  (no private addresses, the existing fetch guard), and a risk token for a cloud model.

Host I/O (Deno or Python on the Mac, later the phone hosts):

- The LWS requests (through the Lean LWS client where it is in reach; stage 0 uses plain GET).
- The page fetch, with the retrieval record of the 2026-10-25 rule.
- The model call: an HTTP POST to the local OpenAI-style endpoint, which returns text. The host
  does not read the text; it gives it to Lean.
- The clock and the model identity as the model server reports it.

The model is a named assumption of every path that uses it, never a theorem: the guarantee of a
path with an enrichment step is "the output has the declared form and provenance; its content is
approximate" (owner rule of 2026-10-25, "Freeform composition over checked components").

## 6. How the browser shows it

- An enrichment shows next to the bookmark, in a separate block with the label
  "Machine-made: <model name>", and the date. It never shows as the person's keywords.
- A stale enrichment (input ETag changed) shows as stale, or not at all.
- The person can hide all enrichments in Settings ("Enrichments: on" / "Enrichments: off", the
  state label rule of 2026-12-03) and delete one. Delete is the person's action in the browser;
  the runner never deletes.
- The browser reads the enrichment container only when the setting is on. Work: add an
  `enrichment` kind to `WebState.kindOf`, read-only in the sync.

## 7. Triggers

1. On demand: a command on the Mac (stage 1), later a button in the browser.
2. On change: LWS notifications (https://github.com/danbri/factoidal/issues/890) on
   `/foafnaut/bookmarks/`; a new or changed bookmark gives one task. The runner keeps no state of
   its own: the ETags in the enrichments are the state.

## 8. Privacy and cost

- Page text and bookmark data go only to the chosen model. Default: the local model; nothing
  leaves the Mac except the pod requests and the page fetch.
- The page fetch tells the page's site that someone read it again. The person can turn page fetch
  off; then only kinds 3 and 4 run, from titles and URLs.
- A cloud model is an opt-in per pod, with a risk token and a start warning, and each enrichment
  names it.
- Enrichments are personal data in the pod, with the pod's access rules. The test pod on Fly is for
  test data only (`deploy/foafos-xmpp/README.md`).
- Cost of the local model, from the 2026-09-08 measurement: about 5 s for a 200-token prompt and an
  80-token answer on the 4B model, plus 3.5 s to load the model once. 100 bookmarks: about 8 to 10
  minutes. A page text of 4,000 tokens takes about 33 s of prompt processing at 123 tokens/s; the
  page text is cut to a fixed number of tokens, and the cut is in the provenance. These numbers are
  from single short runs and are not sustained measurements.

## 9. Stages

0. Read-only probe (done 2026-12-08): `tools/pod-enrichment/probe-bookmarks.py` lists
   `/foafnaut/bookmarks/` and reads each bookmark: path, ETag, size, SHA-256, type, page URL. GET
   only; it reads the token from `~/.config/foafos-xmpp-fly/token` and never prints it. Result in
   section 1.
1. Lean layout, decision and provenance record, with tests, no network
   (`enrichmentPath`, the task decision, the answer check, the document writer).
2. One enrichment on the Mac: download Qwen3.5-4B-4bit (needs the owner's go-ahead; about 2.5 GB),
   start `mlx_lm.server` on `127.0.0.1`, enrich the one test bookmark, write to
   `/foafnaut-test/enrichment/bookmarks/<id>.jsonld` (the test container), measure time and memory.
3. The browser shows enrichments, marked as machine-made, behind the setting.
4. Writes to `/foafnaut/enrichment/` of the real layout, with the access rule for a model agent.
5. Kinds 3 and 4; triggers from LWS notifications.
6. The planner: the enrichment model as an `Llm` capability, so the planner can choose local or
   cloud by cost and policy.

## 10. Questions for the owner

1. May stage 2 download Qwen3.5-4B-4bit (about 2.5 GB) to the Mac and start a model server on
   `127.0.0.1`?
2. Is the page fetch for kinds 1 and 2 acceptable, or should the first runs use only titles and URLs?
3. "Inkling": no file with that name is under `/Users/danbri/working/`. Where are those tests?
