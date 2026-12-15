## How to write to the owner (read this first)

Owner, 2026-08-24, verbatim:

> "I pay Anthropic for you to ALWAYS BE STRAIGHT WITH ME. Every time you
> highlight your alleged honesty or straightness in a particular context
> wastes tokens undermining everything else you say."

1. **Never advertise honesty.** No "to be straight with you", "to be
   honest", "I need to be clear with you", "the truth is", "candidly".
   Straightness is the baseline. Announcing it in one place implies its
   absence everywhere else.
2. **Plain technical English**, with domain terminology from established
   authorities — the W3C specifications, the RDF/OWL/SPARQL literature,
   the Lean 4 and F\* manuals. Do not invent vocabulary.
3. **No unsolicited metaphors.** State the mechanism.
4. **Report in ASD-STE100 Simplified Technical English.**
5. **Keep it short.** The owner reads on a phone, between other
   commitments. Lead with the result or the decision needed.
6. **A repeated steer means the last report failed.** Record decisions
   in this file the first time, not the third.
7. **Every issue, PR and CI run you mention gets a full URL and a short
   gloss in parentheses**, e.g. "https://github.com/danbri/factoidal/issues/1009
   (SBM11 in npm)". Only a passing mention may have one of the two. Status
   lists are short paragraphs, not tables; text the owner may paste into
   another session goes in its own code block (the iOS app copies whole
   messages only). Owner, 2026-10-25: "Urls pls always as i am on phone";
   "Please when you mention issues, either link them fully or give a brief
   gloss in parens, ideally both unless the mention is very much \"in
   passing\"."
7. **An explanation of how a subsystem works, once given in chat, is
   written into `docs/designissues/` in the same landing** and linked
   from the worknote index and the relevant skill. Owner, 2026-09-03,
   verbatim: "this and similar ought to be recorded properly somewhere I
   can find it. Ephemeral coding logs aren't that place." The first such
   record: `docs/designissues/2026-09-03-rdf-parsing-strategy.md`.

> **only report to me in ASD-STE100 Simplified Technical English.**

## Repository layout (owner, 2026-10-09)

Owner, 2026-10-09, verbatim:

> "We want factoidal to be built in factoidal build from fstar and lean4
> trees in factoidal-core."
> "Ensure all target specs have a complete and tested lean4
> implementation"
> "/goal complete performant suite all in lean4"

- **`danbri/factoidal-core`** (this repository, branch `main`; it was
  `claude/core-split` until the owner's rename of 2026-10-11): the
  source. `formal/fstar` and `formal/lean4` with their git history
  (rewritten from `danbri/factoidal` to `formal/` paths only), plus tests,
  tools, skills, docs sources and npm sources. No compiled artifacts.
- **`danbri/factoidal-builds`**: the CI that builds Factoidal from a core
  commit (Lean native and wasm, F\* native, JS and wasm), runs the gates,
  and publishes one release per (core commit, artifact set). Its git
  history holds only workflows, build scripts, the `toolchain-cache` and
  `checked-cache` branches, and `latest/<set>.json` pointers.
- **`danbri/factoidal`**: the previous single repository. Its full
  history (2,531+ commits, binaries included) stays there as the record.
  Issues stay there until moved.

# Factoidal — a linked information system with graph data and the Web at its heart

(Owner's framing, 2026-08-22.)

**The product is the system**: a highly optimised, flexible, performant
environment for graph data on the Web — storing it, querying it,
linking it, and serving it over Web protocols. F\* and Lean 4 are how
its APIs, interfaces and protocols are grounded in the W3C
specifications and in mathematics. They are not a separate deliverable, and a specification
is not a substitute for the code that satisfies it.

That grounding is what buys the freedom to go fast: implementations
may be varied, tuned and replaced aggressively, because the specs make
it impossible for an improvement to silently destroy standards
compliance. Executable code is still obtained by **extraction from the
formal source**, never by hand-writing Rust/JS/OCaml that "mirrors" a
spec — that is the mechanism, not the goal.

## Founding view (danbri, 2026-08-22) — verbatim

> "The key thing is to define APIs and interfaces and protocols
> grounded via F\* and Lean4 in W3C specs and maths. These should be
> implemented faithfully, efficiently, tunably, and formally, but
> don't confuse the spec and the code satisfying it. Even as we use
> F\* and/or Lean 4 to define and implement everything. The use of
> these formal languages gives us, and coding agents, collaborators
> etc., a safe platform for experimentation and variation without
> fear that small improvements will destroy standards compliance."
>
> "If we get this right we may get a good chance of creating SOTA
> technology and a highly optimised, flexible, performant rdf db and
> querying etc environment."

What follows from it, and settles recurring arguments:

- **Spec and implementation are DISTINCT artifacts even when both are
  written in F\* or Lean.** A fast implementation is not a betrayal of
  the spec; a spec-shaped definition is not a performance failure. The
  correct relation between them is a proof, not a resemblance.
- **Efficiency and tunability are in scope, not concessions.** Speed
  work is legitimate everywhere, in either tree, provided the spec it
  satisfies stays fixed and the satisfaction is proved or measured —
  never assumed.
- **The point of the formal layer is freedom to experiment.** Agents
  and collaborators should be able to vary implementations
  aggressively; the specs are what make that safe. Treat a refusal to
  optimise "because it is the spec tree" as a category error — move
  or prove the boundary instead.

**Goal:** a performant, compliant engine for RDF Core 1.1 (all concrete
syntaxes), RDF/S, OWL, SHACL, RDFC-1.0 canonicalization, and full
SPARQL 1.1 (query, update, protocol, results) — grounded in F\* and
Lean 4, extracted to native/JS/wasm (and C via KaRaMeL), with
correctness and speed each established by proof, test suites and
measurement, never by assertion.
Standing priorities: `docs/claude-rules/current-state.md` § Standing
priorities.

## Browser and web platform work starts at the foafnaut skill (owner, 2026-11-10)

Owner, verbatim: "Update CLAUDE.md to point to the Foafnaut skill as entry point for working on
browsers and webplatform." Before any work on Foafnaut, Textnaut, BubblePopKit (rendering),
BubblePopJS (JavaScript), BubblePopWASM (WebAssembly), the Hub browser page, HTML, DOM, CSS,
fonts, or the Web Platform Tests, read [`skills/foafnaut/SKILL.md`](skills/foafnaut/SKILL.md)
first: code map, build, test, measure, traps, how to land. Then the newest handoff record that
it names. Current release: https://github.com/danbri/factoidal-core/issues/389 (release 0.35.0).

Owner, 2026-12-08, verbatim: "In general we must have parity between platforms wherever possible,
except where practically limited by hardware, OS and physicality of the experience. We strive to
reproduce the best of the current web platform, fully replicate classical html/css layouts
expectations, while also looking afresh at the possibilities (and challenges) opened up by AI."

- Each Foafnaut platform (macOS, Linux, Windows desktop, iOS, iPadOS, Android, Textnaut) has
  the same features and behaviour. A difference is allowed only where the hardware, the OS or
  the physical form of the device (touch against pointer, screen size, sensors) requires it.
  Each difference names that cause where it is written.
- Classical HTML and CSS layout gives the results that authors expect from current browsers
  (measured with the Web Platform Tests and against WebKit, Chrome and Firefox).
- New features that AI makes possible, and the risks that they bring, are in scope beside this.
  They do not replace the classical behaviour.
- Coordinator's reading, not the owner's words: a feature that lands on one platform has an
  issue, or a line in an existing issue, for each platform that does not have it yet. Example of
  the gap this rule prevents: on 2026-12-08 the Android APK did not include the offline page
  (Particle Rex), which the iOS app had since 2026-12-07 (fixed in 5943a321af).

## Work goes on main (owner, 2026-11-05)

Owner, verbatim: **"THE MAIN BRANCH IS OK FOR WORK IN PROGRESS! This whole project is in
a rapid experimental growth phase and can't be sandboxed 1000 ways from itself."**
Commit to `main`: `git pull --rebase`, then push. Do not hold work on a side branch,
behind a PR, or in uncommitted files until it is finished. Commit early and often. A worktree
is acceptable only to avoid a clash with another session's files; push it to `main` the
same day and remove it. This overrides "start every work branch" below. The npm release
rules are unchanged: a release is still one owner, through `npm-publish.yml`.

## Repository and branch (owner, 2026-10-10 and 2026-10-11)

Owner, 2026-10-10, verbatim: **"Factoidal-core should be the new home for
Factoidal."** New Shardborough work belongs here, Lean 4 first and test
first.

Owner, 2026-10-11, verbatim: **"We should call default branch “main”."**
The mainline of this repository is the branch `main`. It continues the
history of `claude/core-split`. Start every work branch from `origin/main`.
Before reusing any Lean file from another checkout or repository (the
`factoidal` monorepo, or a local working copy such as
`/Users/danbri/working/factoidal/formal/lean4`), fetch `origin/main` here
and compare: the file here is newer unless a diff shows otherwise.

Cost of not having this rule: on 2026-10-10 an agent imported Shardborough
Lean files from the `factoidal` monorepo (about 2026-09-07 content) onto a
2026-08-30 branch with no common history with `claude/core-split`. Of 59
changed Lean files, 18 were older than the mainline copies. The landing
took one more agent session (re-applied on `claude/core-split`, commits
`4bfa8b49`, `69e92e14`, `19a32098`).

Second cost, 2026-10-10 to 2026-10-13: the batch 1 coordinator kept landing
on `claude/core-split` after `main` became the mainline, because the
layout note above still read "until the owner renames it, the branch is
`claude/core-split`" in that checkout and it never fetched `main`. The two
lines diverged by 82 and 87 commits; another session merged them
(`a7e9adee`) and both sides had written the same `escapeString` fast form.
Rule: before every push, `git fetch origin main` and check that
`origin/main` is an ancestor of what you push
(`git merge-base --is-ancestor origin/main HEAD`); push to `main` only.

## The public site (owner, 2026-10-25)

Owner, 2026-10-25, verbatim, on the publishing proposal of
https://github.com/danbri/factoidal-core/pull/98: "site serves from /factoidal/
repo". The URL stays https://danbri.github.io/factoidal/. Its Pages workflow
(`danbri/factoidal/.github/workflows/deploy-pages.yml`) builds `docs/` of this
repository, branch `main`, daily and on a `repository_dispatch` that
`.github/workflows/dispatch-pages.yml` here sends when the site sources change
(it needs the secret `FACTOIDAL_PAGES_DISPATCH_TOKEN`). Edit the site here,
never in `danbri/factoidal/docs/`.

## Shardborough is a persistent store for very large data (owner, 2026-10-11)

Owner, 2026-10-11, verbatim: "As for “all in memory” that undermines whole
point of Shardcore which is to support very large persistent stores
efficiently."

Rules that follow:

- A Shardborough performance result is measured on the disk-resident
  query path, with peak RSS and on-disk size reported next to latency. A
  mode that materialises a whole generation in memory
  (`l4block-snapshot-session`, mode `ibk3-full-snapshot`) is an in-memory
  engine; its numbers are not Shardborough results and are not compared
  with disk-backed engines as if they were.
- Gap: query execution materialises the selected blocks (or the whole
  generation) before evaluation:
  <https://github.com/danbri/factoidal/issues/775>.
- Gap: no end-to-end theorem that a persisted query answers the same as
  the in-memory reference evaluator:
  <https://github.com/danbri/factoidal/issues/776>.
- Next layout, approved by the owner on 2026-10-12 ("2 yes", to the
  question "start the new Shardborough layout (SBM11) from the design
  record, in its stages?"): SBM11, wire version 11 — 64-bit global term
  ids, a byte-order global dictionary, sorted quad permutations PSO, POS,
  SPO, OSP with per-block key metadata, and a streaming id query path.
  Design and measured reasons:
  `docs/designissues/2026-10-11-shardborough-vs-qlever.md`. Tracking:
  <https://github.com/danbri/factoidal/issues/787>. IBK3 and IBK5 stay
  readable as the differential oracle until stage 7.
- Owner, 2026-10-12, verbatim: "Consider smb11 our baseline for
  shardcore." SBM11 is the Shardborough baseline: every new Shardborough
  performance or design result is compared with SBM11, not with IBK3/IBK5.
- Owner, 2026-10-14, verbatim: "SMB11 should store rdf graphs regardless of
  source formats - this is why we have reflected w3c rdf core concepts into
  Lean. I don't see any reason for the format to be made so explicit for
  internal data manipulation- file formats are for exchange and publishing".
  Rule: the store takes the RDF abstract syntax (the `L4Factoidal.RDF` terms,
  triples and quads of RDF 1.1 and RDF 1.2 Concepts) from one source layer
  and gives it to one serialiser layer. A concrete syntax is named only at
  those two edges. No module under `L4Factoidal/Storage/` imports an
  `L4Factoidal.Syntax` module. Cost of not having this rule: until
  2026-10-14 the SBM11 packer read only N-Triples and N-Quads, and the
  coordinator asked the owner whether SBM11 should "accept TriG", a question
  that the RDF abstract syntax already answers. Tracking:
  <https://github.com/danbri/factoidal/issues/837>.

## COTTAS suspended; Shardborough is primary; QLever reader (owner, 2026-10-11)

Owner, 2026-10-11, verbatim: "All work on cottas is suspended; Shardborough
is our primary persistent rdf storage mechanism."

- No new work on COTTAS in either tree (F\* `Cottas.*`, Lean
  `L4Factoidal/Cottas/*`, the npm COTTAS functions, which 0.9.0 removed).
  Existing COTTAS code and tests stay as they are; do not delete them
  without a further decision. Persistent RDF storage work goes to
  Shardborough. This replaces the 2026-08-24 "Not urgent: COTTAS" line
  below.
- Owner, 2026-10-13, verbatim: "cottas work is suspended as unnecessary
  unless you think needed for other goals". So the 25 F\* COTTAS theorems
  stay class A ("intentionally abandoned") in
  `docs/fstar-theorem-classification.tsv`
  (https://github.com/danbri/factoidal/issues/757), and COTTAS functions are
  not converted for other gates (the `namedGraphsAux` line of
  https://github.com/danbri/factoidal/issues/752 stays PENDING). Reopen a
  COTTAS item only when another goal needs it, and say which goal.

Owner, 2026-10-11, verbatim: "Can we build a medium sized qlever database
instance and work up enough Lean machinery (call it Factoidal/qlvr) to be
able to access its data on disk for query, or even create/edit? This may
teach us something about Lean." and "consider tail recursive approach".

- `Factoidal/qlvr`: Lean code that reads a QLever index from disk (and
  later may write or edit one). It is a study of an external on-disk
  format, in the same family as the Oxigraph reader
  (https://github.com/danbri/factoidal/issues/671). Tracking:
  https://github.com/danbri/factoidal/issues/778.
- Owner, 2026-10-11, verbatim: "I am interested to see if we can create
  Lean that approximates qlever perf avainst native qlever data, so we can
  work out why our own efforts are too slow: how much is lean vs approach."
  The qlvr performance work separates two causes of slowness: the cost of
  the Lean implementation (the same algorithm, measured in Lean and in C)
  and the cost of the storage and query design (the same Lean code, run
  on QLever's layout and on Shardborough's). Every claim in that record
  names the measurement that supports it.
- Every decoder over input-proportional data is a loop or tail call
  (accumulator), never one stack frame per item. Check with
  `python3 tools/lean-tail-recursion-audit.py --gate` (read the exit code)
  and a `tests/stack` case at a size above any wasm stack limit.
- Support library: owner, 2026-10-12, "library yes" (`L4Factoidal/Prim/Bytes.lean`,
  https://github.com/danbri/factoidal/issues/797). Rule: a C primitive
  (`@[extern c inline]`) always has a Lean reference body, a separate non-extern
  reference definition, and a differential test that runs on every target
  (native and wasm32: `tests/prim/run.sh`).

## Capability-aware planner (owner, 2026-10-12)

Owner, 2026-10-12, verbatim: "capability-aware, cost-based planner for data
access, computation and service interaction, with Lean-defined semantics and
adaptive execution." and "SPARQL would be one way to express requirements.
SQL, REST, MCP tools, file sources and LLMs would offer different ways of
satisfying them. Shardborough would be an execution and storage option, not
the place everything must first be imported."

- Owner, 2026-10-12, verbatim: "service descriptions and adaptive tool
  orchestration. Lean supplies knowledge the planner can exploit;
  Shardborough supplies one efficient place to retain and execute data;
  temporal reasoning makes the distributed strategies composable." A proved
  Lean equivalence is a planner rewrite; an unproved one needs a
  differential check.
- Do not design a path that must import data into Shardborough first.
- Probing and discovery are costed work: do a step only when the expected
  saving is more than its cost.
- Semantics in Lean; system behaviour as a state machine with invariants
  (TLA+ discipline). Candidate Lean framework: Veil (owner, 2026-10-12:
  "Keep Veil on the relevant mentions lists too").
- Full direction, model and prior work (PDQ, Calcite, Comunica, SPARQL
  Anything, Veil): `docs/designissues/2026-10-12-capability-aware-planner.md`,
  skill `capability-planner`. Epic:
  https://github.com/danbri/factoidal/issues/800. OKR batch 2 (proposed):
  https://github.com/danbri/factoidal/issues/801. Parallel block scans, then
  PushIR: https://github.com/danbri/factoidal/issues/799.

> **CLAUDE.md is short on purpose.** Operational detail lives in
> per-topic skill docs (`skills/<name>/SKILL.md` —
> [agentskills.io](https://agentskills.io) format, vendor-neutral) and
> design docs (`docs/designissues/`). The rules below are the ones
> every session must have in working memory. The rest is one click
> away — the `## Skills` section at the bottom of this file lists what
> exists, follow the link when a topic comes up.

## :warning: F\* Syntax Traps :warning:

Full examples + more traps: [`skills/fstar-module-style/SKILL.md`](skills/fstar-module-style/SKILL.md).
The two that corrupt files silently:

1. **F\* block comments `(* ... *)` NEST.** A stray `*)` inside a
   comment (e.g. quoting `construct(*)`) closes it early and F\*
   reports a syntax error **hundreds of lines later**. Never put `*)`
   or `(*` inside a block comment — reword ("COUNT-star") or use `//`
   line comments. Same trap in OCaml: write `(F-star)`, not `(F*)`.
2. **Reserved-ish identifiers with off-by-one errors.** `total`,
   `synth`, `in_mem`, and anything a parser can read as a dangling
   `in` are rejected with the error pointing at the line **after**
   (or below) the offender. Prefix with the domain noun
   (`triples_total`, `mem_dataset`). On any unexplained "Syntax
   error", check the line *above* the reported one first.

## Iron Rules

1. **The formal source is the source of truth.** RDF/SPARQL logic
   lives in `.fst` files (`formal/fstar`, the shipping engine) and in
   `.lean` files (`formal/lean4`, `L4Factoidal`) — never in
   hand-written code downstream of them.
2. **Code is extracted, not hand-written.** Use `fstar.exe --codegen OCaml`
   or KaRaMeL for C/WASM; the Lean tree compiles via Lean→C→wasm. Never
   vibe-code an implementation that "mirrors" the spec. Optimising an
   implementation IS allowed and wanted — inside the formal source,
   where the refinement can be proved.
3. **`assume val` = acknowledged gap OR allowed realisation — never a
   silent hole.** An `assume val` is one of two things, and each has a
   home:
   (a) an acknowledged **GAP** (logic that should be extracted-from-F\*
   but isn't yet) — MUST have a stub patch in
   `formal/fstar/minimal_regrettable_glue_code_each_with_an_open_issue/`
   named `<issue>_<description>.sh` with a corresponding open GitHub
   issue; or
   (b) an allowed **realisation** under rule #11 (pure I/O — file/clock/
   socket; a host-engine call-out; a vendored crypto primitive; or an
   Option-B perf realisation whose byte-format spec lives in F\* with a
   hash-witness CI test) — realised in `experimental_ocaml_glue/*.sh`.
   Most of the **82** `assume val`s today (18 modules, measured
   2026-09-03) are (b) (the COTTAS/HDT storage I/O layer). Count them,
   do not quote this line: `grep -rhE '^[[:space:]]*assume val '
   formal/fstar --include='*.fst' --include='*.fsti' | wc -l`. This rule
   said "~148" from an unmeasured estimate until 2026-09-03; per-module
   figures are in `docs/claude-rules/current-state.md` § assume val
   inventory, beside the same command.
   Neither kind may be a *silent* hole: a (a)-gap without an
   issue, or a (b)-realisation carrying semantic/planning/byte-layout
   logic that belongs in F\*, is a violation. (Audit: `docs/designissues/
   fstar-ocaml-boundary-audit.md`.)
**Lean Lake working directory.** `formal/lean4/` is the self-contained
Lake project. Every `lake build`, `lake exe`, or `lake env` command must run
with `formal/lean4/` as its explicit working directory. Repository Git
commands run at the repository root. Do not combine them in a command which
depends on a preceding `cd` remaining in effect. Never invoke `lake` from the
repository root: check the current tool call's working directory before every
Lean command. This was repeatedly missed on 2026-08-31 and produced invalid
root-level Lake failures.
4. **Parsers belong in F\*.** RDF format parsers (N-Triples, Turtle,
   N-Quads, TriG, RDF/XML, CSV/TSV results) are F\*-implemented and
   extracted. New parsers MUST be written in F\* first.
5. **Full SPARQL 1.1 is the target.** Query, Update, Protocol, SERVICE,
   all result formats. Never default to 1.0 manifests when 1.1 exists.
6. **Run the real W3C test files.** Read manifests, `.rq`, `.srx`,
   `.ttl` from disk. No synthetic queries "inspired by" W3C tests.
7. **No cobbling.** No hand-written JS/Rust/OCaml reimplementations of
   what F\* defines. Add functionality in F\* first, then extract.
8. **RDF semantics are not optional.** rdf-mt tests verify literal
   equivalence, datatype handling, language-tag normalization, RDFS
   closure rules. Core requirements, not "just inference."
9. **Binaries are built and published by `danbri/factoidal-builds`,
   never committed here.** (Changed 2026-10-09 by the core/builds split;
   until then this rule said "commit compiled binaries". Owner, 2026-10-10,
   verbatim: "Actually we have committed build artifacts before to aid
   testing in CI, but it got heavy hence new builds repo.") A fresh clone
   still runs tests with no toolchain: `tools/fetch-builds.sh` installs
   the newest release whose source commit is in this checkout's history
   into `bin/<platform>/` (plus the wasm and JS bundles under `npm/` and
   `docs/`), after checking every file's sha256 against the release's
   `build-info.json`. `tools/ensure-test-env.sh` calls it. The installed
   paths are in `.gitignore`. A binary that does not match a source
   commit of this repository is not a test subject: never copy one in by
   hand. Record: `docs/designissues/2026-10-09-core-builds-split.md`.
10. **No `--lax`.** All F\* must verify under z3 4.13.3 with no `--lax`,
    no `--admit_smt_queries`, no escape-hatch flags. The last legacy
    exception (`SPARQL11.Parser.fst`'s two `--admit_smt_queries true`
    pragma regions, 119 definitions) was eliminated 2026-07-10; the
    rule now holds with no carve-outs. Never add a new one.
11. **Inside the verified library boundary, OCaml is `assume val`
    realisations only.** Hand-written `.ml` in
    `formal/fstar/ocaml-output/*.ml` and patches in
    `formal/fstar/experimental_ocaml_glue/*.sh` may only realise
    `assume val` declarations: pure I/O (file/clock/socket),
    host-engine call-outs (e.g. regex), or vendored crypto primitives.
    Byte-layout for a companion file is **not** acceptable here — the
    byte assembly belongs in F\* (`serialize : data -> Tot (list u8)`),
    and the OCaml side reduces to `write_bytes`. Consumer tools (CLI,
    runners, HTTP entry points) are not part of the verified library
    and belong in `bin/<consumer>/`.

    **Recovery plan + boundary audit + I/O verification pattern:**
    - [`docs/designissues/2026-05-07-query-planning-fstar-recovery.md`](docs/designissues/2026-05-07-query-planning-fstar-recovery.md)
    - [`docs/designissues/2026-05-07-io-verification-and-third-party.md`](docs/designissues/2026-05-07-io-verification-and-third-party.md)

    The F\* qualifier sentence ("parser and algebra spec verified in
    F\*; on-disk backend has unverified OCaml-side optimization layers
    ...") is no longer required on READMEs, demo pages, talks or PR
    descriptions. Owner, 2026-10-27, verbatim: "Remove sentence" (after
    "Urgent: we are Lean centric - - why is
    https://github.com/danbri/factoidal-core/pull/166 concerned with the
    f* primarily???"). Cost of the old rule: that PR changed no file under
    `formal/fstar`, but the sentence was its second line, so the PR read
    as F\* work.
12. **Activate the F\* opam switch before any F\* work.**
    `eval $(opam env --switch=fstar)` — every shell, every time, before
    `make verify` / `build-ocaml.sh` / `fstar.exe`. If `fstar.exe` is
    missing from PATH, stop and activate; do not burn time on partial
    builds. See the `fstar-env` skill for setup.
13. **No Claude attribution anywhere in git history.** This covers
    two things, and the second was missed for a month:
    (a) **Message content** — no `Co-Authored-By: Claude`, no
    "Generated with Claude Code", no session links, no prose crediting
    Claude in commit messages.
    (b) **Author and committer identity** — every commit is attributed
    to the responsible HUMAN. Owner instruction, 2026-08-26, verbatim:
    "all attributions are to responsible human only".
    This repo policy overrides the harness default, and the harness
    actively pushes the other way: the hosted CCR image ships a
    SessionStart hook setting the GLOBAL identity to
    `Claude <noreply@anthropic.com>`, plus a Stop hook that instructed
    the agent to run `git config user.name Claude` whenever a commit
    failed GitHub's Verified check. An agent obeying that hook would
    have rewritten the human author out of the commit — the hook and
    this rule were in direct contradiction, and the hook was the one
    with teeth. `tools/sandbox-bootstrap.sh` now pins the
    REPOSITORY-LOCAL identity on every session start, which git prefers
    over the global one regardless of hook ordering, and reports it in
    the bootstrap block. Accepted cost, stated so nobody "fixes" it:
    the container's SSH signing key is registered to the bot address,
    so human-committed commits show as "Unverified" on GitHub. Correct
    attribution outranks the badge. Full rule:
    [`skills/github-coauthor-policy/SKILL.md`](skills/github-coauthor-policy/SKILL.md).
14. **A repaired methodology error is not done until the docs that
    prevent its repetition are updated.** After identifying and fixing
    an error in our own working method — a wrong causal claim, a
    silent-failure mechanism, a discipline that was skipped — revise
    CLAUDE.md and/or the relevant `skills/<name>/SKILL.md` in the SAME
    landing, so the next session inherits the correction instead of
    rediscovering the mistake. Name the error concretely, with its
    date and cost; a rule without its war story does not stick
    (`skills/measuring-inference/SKILL.md` is the model — every rule
    carries the wrong claim that paid for it). The repair commit and
    the doc update belong together; "fixed it, will document later"
    is how the same failure bills twice.

    Differential tests must join each reference outcome to the same fixture
    outcome and index used for the implementation. Agreement between two
    references is insufficient if they can agree on the wrong category or
    position. On 2026-11-24, review of the Ethereum ordered-list harness found
    that both references could agree on a rejection index without that index
    being compared to the native expectation. The recorded cases agreed, but
    the comparator needed explicit joins and common-mode mutations before
    publication. A transaction API is also not automatically a block oracle:
    EthereumJS `runBlock` owns cumulative gas-pool admission outside `runTx`.
    Record: `docs/20261124-evm-transaction-list.md`.

    Source audits that follow live integration use active manifests. Preserve
    dated evidence unchanged and review all affected active pins when imports
    change. On 2026-11-24, the London-fee hosted gate correctly stopped because
    its dated manifest still pinned the pre-integration root imports; a
    separate active manifest repaired the gate without rewriting that evidence.

    A JSON file-size cap does not bound parser nesting or numeric exponent
    work. On 2026-11-24, a 6 MB transaction-list request passed the 16 MiB
    file cap but aborted standard JSON parsing through deep nesting. The
    transaction CLIs now check nesting and numeric-token/exponent bounds in
    Lean before parsing, with a retained crash reproducer and boundary tests.

## Known sound-but-narrow rewrites

`OWL.QueryRewrite.fst` — N=1 qualified `CE_MaxCardinality` rewrite
emits an anchor triple `?subj P ?_mxqc1_anchor_<k>` to make parent7
pass. The anchor silently drops vacuous-truth individuals (zero
`P`-edges satisfy max-1) and OWL Full punned class-individuals — that
narrowness remains. The internal-variable LEAK the 2026-07-09 strict
runner exposed (`?_sv_`/`?_mc_`/`?_mxqc1_` vars appearing in `SELECT *`
result rows) is FIXED (task #100): `OWL.QueryEval.eval_select_query_owl`
strips rewrite-internal vars from the FINAL user projection only, via
`SPARQL11.Algebra.strip_rewrite_internal_vars`. It must stay at the
top level — inner `wrap_distinct_over_ggp` Select_All sub-selects
deliberately re-expose the anchor var so the enclosing pattern can JOIN
on it (simple5), so stripping inside them decorrelates the join. The
regime suite is at 70 pass, 0 fail (out of 70; re-measured 2026-07-10). Tracked in **#236**. Generalise from anchor
→ UNION as documented there before relying on this rewrite for OWL DL
outside the entailment regime suite (the anchor still MULTIPLIES rows
per P-edge and drops vacuous-truth individuals).

## Independent Ethereum implementation (2026-11-23)

The Ethereum execution-and-consensus goal is a fresh, independent, pure
Lean 4 implementation. Protocol logic and the proof engine must stay in
repository-owned Lean code. Do not introduce an external implementation
dependency without explicit approval, whether by package import, vendoring,
copying, translation, wrapping, a transitive package or a separate compiler
lane. Assistant-written proposals and general continuation instructions do
not provide that approval.

The unapproved EthLib proposal and dependency PR were withdrawn without
merging: https://github.com/danbri/factoidal-core/issues/830 and
https://github.com/danbri/factoidal-core/pull/832. The error was treating a
separate implementation as an established dependency, then treating the
assistant's own proposal as authority to adopt it. Do not reopen that path
or count it as implementation progress.

Normative specifications and published vectors remain reference material.
Existing reference clients and standard testing tools may be used as test
oracles; they do not supply the system's runtime answers. Reuse existing
pure Lean modules within this repository after checking their imports.
For Ethereum SSZ hashing, the selected source is the pure
`L4Factoidal.Crypto.SHA2` module, not `SHA2Native` or the broad Factoidal
root. Keep the compiler/runtime trust boundary and unproved cryptographic
properties explicit. Existing crypto choices for other products are not
changed by this Ethereum-specific direction.

### HACL\* is preferred; secp256k1 signer approved (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: "HACL* is both approved and PREFERED over our own
(crazy yolo roll your own etc.) Lean hackery." Then, to the statement that a
HACL\* secp256k1 signer for Ethereum needed approval: "Do it."

- The existing HACL\* requirement applies to cryptographic operations,
  Ethereum included. The narrowly scoped BubbleWrap native TLS exception
  is recorded in the AES policy below.
  Pure Lean crypto is a specification or a differential oracle, never the
  run-time path for secret data. The Ethereum independence rule above does not
  apply to HACL\*.
- A secret key is an opaque Lean type that only HACL\* calls can use
  (`tools/secret-type-gate.py`). Constant time is checked on the compiled code
  by Valgrind with leaking controls (`tests/ct/run.sh valgrind`).
- First instance: `L4Factoidal/Crypto/K256Native.lean` over HACL\*
  `Hacl_K256_ECDSA.c` (RFC 6979 nonce, low-S, recovery id), workflow
  `check-k256-ct.yml`. Record: `docs/designissues/2026-11-27-bignum-timing-and-aes.md`.
- Owner, 2026-12-04, verbatim: "Option 1: gcc, refuse", to the question "Which fix for
  the clang leak in the RSA private key operation (issue 1200)?"
  (https://github.com/danbri/factoidal-core/issues/1200, clang x86-64 branch in HACL\*
  `mod_exp_consttime`). HACL\* is compiled with gcc where it exists; a clang x86-64
  build refuses RSA private-key operations. Rule: `skills/crypto-policy/SKILL.md`,
  "Constant time is checked on compiled code, per compiler".

[Independent SSZ design and proof boundary](docs/designissues/2026-11-23-independent-ethereum-ssz.md).

Acceptance: https://github.com/danbri/factoidal-core/issues/725.
Concrete SSZ byte proofs: https://github.com/danbri/factoidal-core/issues/834.

## Standing decisions (owner, 2026-08-24)

Recorded here because they were repeated several times before being
written down. Verbatim; paraphrase drifts.

### Port functionality, not files

> "the key thing is to port functionality not files. The port was partly
> motivated by fear F\* version was accumulating cruft and this may help
> to clear it."

Module-count coverage is a progress indicator, not the goal. Where an
F\* module is cruft, the Lean side implements the FUNCTION correctly and
the F\* file is marked, not transcribed.

### Priority order

> "Good to progress Cottas but I suggest core of rdf/s, sparql, owl, rif,
> csvw, shacl, shex, xml, xpath, cslt, schematron are more urgent. Cottas
> rdf store didn't really get mature enough to use in f\*, we may ship
> Factoidal and make a separate FactoidalDB repo to focus attention on
> the issues."

- **Urgent:** RDF/S, SPARQL, OWL, RIF, CSVW, SHACL, ShEx, XML, XPath,
  XSLT (read from "cslt"), Schematron.
- **Not urgent:** COTTAS. Possible future split into a FactoidalDB repo.

### Lean 4 is the intended full-scope target (owner, 2026-08-29)

> "The Lean port is only a week old, but improved quickly enough that I am
> inclined to make the switch. It hasn't yet been applied to the full scope of
> Factoidal but that is my intent."

This newer direction makes the Lean 4 tree the target for the full Factoidal
scope. It changes the 2026-08-24 COTTAS ordering for the block-engine
workstream. It does not claim current Lean/F* parity. Keep the existing F*
path executable as lineage and a differential oracle until the corresponding
Lean functionality and gates land. Port functionality, not files.

### F\* stays as the reference until every relevant theorem is classified (owner, 2026-10-10)

> "preserve the F* implementation as a reference until every relevant
> theorem is classified as:
> Reproved in Lean with the same meaning and hypotheses.
> Replaced by a clearly stronger Lean theorem.
> Superseded by a different explicitly justified semantic formulation.
> Intentionally abandoned, with the loss of assurance documented."

- This is the exit criterion for retiring the F\* tree. It adds to the
  2026-08-29 decision below (keep F\* as lineage and differential oracle
  until the Lean functionality and gates land): both must hold.
- Until every relevant F\* theorem has one of the four classes, with the
  Lean theorem named (or the justification or the loss written), F\* stays
  in `danbri/factoidal-builds` CI and in the differential tests (`l4diff`,
  `tests/known-defects`). Nothing under `formal/fstar` is deleted.
- Tracking: https://github.com/danbri/factoidal/issues/757.

### Work is organised as OKR batches (owner, 2026-10-10)

> "Ok lets organize work as OKRs, can you batch up some work as OKRs "batch
> 1"? Track in a single issue and point to issues. I will review and approve
> the goal."

- One GitHub issue per batch holds the objectives and key results. Each key
  result has a measured baseline, a target number, the command that measures
  it (in its issue) and links to the issues that do the work.
- The owner approves a batch before its new work starts. Work already
  running when the batch is proposed continues.
- Batch 1: https://github.com/danbri/factoidal/issues/768.
- Owner, 2026-10-12, verbatim: "OKRs - extend batch 1 to 2026-10-15." and
  "/goal OKRs addresses successfully especially perf and scaling should
  approach SOTA". So batch 1 runs to 2026-10-15, and performance and
  scaling are measured against state-of-the-art engines on the same machine
  and the same input (for example Oxigraph and Serd for parsing and SPARQL,
  HermiT for OWL DL), never only against the F\* engine or an earlier
  Lean build.
- Batch 2: https://github.com/danbri/factoidal/issues/801 (approved
  2026-10-12). Owner, verbatim: "Batch 2 yes, noting that some lean overhead
  may be unavoidable". A Lean-against-C speed target is a goal: when it is
  not met, name each remaining cost and say whether Lean's semantics need it
  or an issue removes it.
- Batch 1 KR 1.3 (TriG packs in chunks,
  https://github.com/danbri/factoidal/issues/769): owner, 2026-10-13,
  verbatim: "Kr 1.3 store". It belongs to the store session.

### OKR batch 3 approved; IBK refuses empty graphs (owner, 2026-10-22)

> "Batch 3 / Work on Batch 3 progress. Issue 880: refusal."

- Batch 3 (https://github.com/danbri/factoidal/issues/875) is approved.
- https://github.com/danbri/factoidal/issues/880: the IBK4 and IBK5 stores
  refuse a request whose result needs a named graph with no triple (CREATE
  GRAPH, a TriG graph block with no triple), with a message that names the
  rule. They do not get the SBM11 graph list. IBK stays a read oracle until
  SBM11 stage 7.
- KR 1.2 (4 threads against 1 thread), owner, 2026-10-23, answers to two
  questions: "Start now" (the allocator work deferred on 2026-10-22 with "Yes
  lets come back to allocator later") and "Remove it" (d17, which block
  metadata answers with no scan). KR 1.2 is judged on d10, q07, q19 and q21.
  The allocator work starts from branch `batch3/kr12-percache`; a change to
  the default allocator settings is shown to the owner with its measurements
  before it lands. Record: https://github.com/danbri/factoidal/issues/961.
- Owner, 2026-10-23, answer "Land it" (to: land branch `batch3/kr12-thp` on
  `main`): `l4sbm11` turns transparent huge pages off at the start of `main`
  (`prctl(PR_SET_THP_DISABLE, 1)`; `L4_THP=on` keeps them), and each pool
  worker keeps a 2,048-page dictionary page cache. Reason: d10 peak RSS 4/1
  2.10 to 1.19 with no time change (stage 1i of
  `docs/designissues/2026-10-12-parallel-block-scans.md`).
- KR 1.2 closed, owner, 2026-10-24, answer "Close: 3 of 4 met" (to: how to
  finish KR 1.2). d10 0.39, q19 0.38 and q21 0.36 meet the 0.4 ratio; q07 is
  0.50 and not met. Stage 1p measured that block decode scales with threads;
  the rest of the q07 gap is variation between processes on the 4-vCPU VM
  (single q07 runs 1.8 to 2.6 ms at 4 threads), larger than any remaining
  fix. https://github.com/danbri/factoidal/issues/961 stays open for q07.

### Issue 566 — the hex layer. RULED, do not ask again.

> "Yeah DO NOT PORT THAT TERRIBLE HEX CRAP!!!"
> "We have no users so rip it up where it is crap."
> "Fix it upstream in F\* and do not worry about legacy. You can defer
> that for now just mark the F\* file as fucked and link to GitHub. Do it
> right in Lean. F\* Cottas is essentially unused. I am only human using
> anything."

- Do NOT port the hex layer to Lean. Lean implements the byte format
  directly.
- The F\* file carries a header marking it broken and linking
  <https://github.com/danbri/factoidal/issues/566>. Legacy compatibility
  is deferred; there are no users.
- `Parquet.Footer` was waiting on this call. The call is made and the
  same ruling applies. It is not blocked and needs no further asking.

### RDF.NQuads.Streaming and SPARQL11.Parser.AskBgpRoundTrip

> "These are important. We need performant nquads and sparql
> implementations across all surfaces!"
> "Rdf.nquads.streaming it is ok to make the changes, ideally both f\* and
> lean4 behave same"

Changes approved. The two trees should agree in behaviour; where the
Lean side changed (the streaming offset), the F\* side follows rather
than the two drifting.

### Prove over an abstraction

> "Ideally we should prove it over an abstraction of both, in lean4 and
> also optionally f\*"

Where a property holds of both trees, state it once over an abstraction
(a typeclass or parameterised structure in Lean) and instantiate it,
rather than proving it twice. Lean first; F\* optional.

### One fat core wasm; no demo content in the package (owner, 2026-10-20)

> "Ok that settles it / For now, we have a single fat core. / PUT EVERYTHING
> IT. Remove demo triplestore fontent and demo functions from npm zip. We can
> revisit efficient modules later. / We will also try to improve LWS before
> shipping"
> Earlier the same day: "Hold off on the grouping" (no README tiers of
> conformance-tested / own-suite / experimental).

- `@factoidal/core` is one module with one wasm that carries every
  capability the Lean tree has. Owner, same day, verbatim: "all this stuff
  goes into a single mod we call Factoidal/core and a dingle wasm. Filename
  is less important". No capability is removed: the old second wasm
  (`l4factoidal-core.wasm`) served a subset of the full table
  (`Wasm/Dispatch.lean` holds every core op; `Wasm/CoreDispatchTests.lean`
  checks this at build time), so dropping it from the package removes a
  duplicate, not a function. Profiles per package (`@factoidal/kgx`,
  `kgx-lite`, `xml`) are deferred, not refused.
- The bundled sample-store data (4,434 triples) and the demonstration-only
  functions (`matrix*`, `sigmoid*`) leave the tarball. Every CLI command
  stays. Owner, verbatim: "All the CLIs are still bundled i just didn't
  want any actual demo triples cluttering the file." The `sample-store`
  command builds a small store from inline triples on demand.
- LWS work happens before 0.10.0 is published.
- Tracker: https://github.com/danbri/factoidal/issues/882.

### The npm package is Lean 4 only (owner, 2026-10-10)

> "I understand our NPM module Factoidal/core is currently a mix of components
> derrived from the F\* and/or Lean4 trees here. This looks potentially bloated
> and bug-prone. We should make the main module Lean4-based. Private builds
> might compare this with F\* (or indeed different wasms from different
> toolchains)."

The published `@factoidal/core` carries one engine, the Lean 4 build. F\*
bundles and builds from other toolchains are for private comparison builds
(factoidal-builds artifacts, `l4diff`), not for the package. Plan and gaps:
`docs/designissues/2026-10-10-npm-lean-only.md`,
https://github.com/danbri/factoidal/issues/713.

### OWL 2 test scoring (owner, 2026-10-10)

> "711 accept your recommendation"
> "721 Add an OWL 2 RDF-Based Semantics"

- https://github.com/danbri/factoidal/issues/711: `WebOnt-I5.5-005` is a
  disputed fixture. It is a local override that names the issue, counted
  apart, and stale (the run fails) if it ever passes. Reason: OWL 2 Mapping to
  RDF Graphs §3.1.2 Table 4; its conclusion has no ontology header.
- https://github.com/danbri/factoidal/issues/721: the Lean tree gets an OWL 2
  RDF-Based Semantics regime. The 12 PositiveEntailmentTests that are DIRECT
  with species FULL only, and the catalog's 482 RDF-BASED cases, are judged
  there. They are not moved to an "unsupported" or "not applicable" bucket.

### rdf:first and rdf:rest functionality in the RDF-Based regime (owner, 2026-10-10)

> "as rdfs editor and rdfcore wg cochair I consider those properties
> functional by their definitions, even if the available languages at the
> time didnt make it easy to state. We can go either way, be guided by
> related specs/tests. Just decide and move on."

- Decided by the coordinator, guided by the related specifications as asked:
  WebOnt-I5.5-001 and -002 are local overrides of suite `owl-rdf-based`
  (https://github.com/danbri/factoidal/issues/734), counted apart and STALE
  (the run fails) if they ever pass. Reasons: RDF 1.1 Semantics Appendix D
  imposes no well-formedness conditions on the collection vocabulary and
  leaves them to semantic extensions; OWL 2 RDF-Based Semantics section 5,
  that extension, declines them; the catalog marks both cases `Proposed`.
- The owner's reading (functional by definition) is not built into the
  regime, whose rules are proved against the 2012 conditions. A semantic
  extension that adds it is permitted by Appendix D and would be its own
  opt-in regime with its own condition bundle.

### GRDDL: 13 disputed cases are not valid tests currently (owner, 2026-10-10)

> "Grddl - postpone for now, i am making enquiries. So just mark it as not a
> valid test currently."
> "Grddl should not be postponed, only that test"
> "730 - do langconneg2 and langconneg3 join h - yes"

- GRDDL work continues. Only the cases under the owner's enquiries are marked
  not valid: the 7 cases whose networked inputs the W3C edited after 2007 and
  the 4 `loopx` cases whose served stylesheet contradicts the expected outputs
  (https://github.com/danbri/factoidal/issues/730). The third quote adds
  `langconneg2` and `langconneg3`: both served language representations of
  `td/conneg.html` link to `https://musicbrainz.org/...` where the 2007
  expected outputs say `http://`. They are files
  `tests/local-overrides/grddl__*.json`; `l4grddl` counts them apart and
  reports a STALE override (a failure) if one starts to pass.
- Coordinator error, recorded per rule 6: the first message was read as
  "postpone the GRDDL suite", and for about 30 minutes the whole suite was
  labelled not valid in `tools/lean-scoreboard.sh` with its failures
  uncounted. The owner corrected the scope; the suite-level label is removed.

### Triple-term transparency and the isomorphism row (2026-10-19)

Owner, verbatim, on two open questions: "Decisions: go with your gut".
The choices below are the coordinator's, under that delegation.

- https://github.com/danbri/factoidal/issues/873, W3C `opaque-iri`: the
  OWL 2 RL closure op applies `owl:sameAs` substitution to IRIs inside a
  triple term, as RDF 1.2 Semantics and the W3C positive entailment test
  require, and as `regimeEntails .rdfsPlus` already does. The OWL 2
  Profiles §4.3 rule table is the floor, not the ceiling.
- https://github.com/danbri/factoidal/issues/868, row
  `iso-many-bnodes-relabel`: keep the time bound of 3.0 per doubling.
  Instructions grow linearly (4.01x for 4x input); the extra time is
  cache misses, and a linear parse alone gives 2.1 to 2.2 on the same
  machine. No instruction-count harness is added for this row.

### JSON-LD-star follows the RDF 1.2 direction (owner, 2026-10-26 and 2026-10-27)

> "implement JSON-LD-star: JSON-LD-star is SOTA. It will likely change a bit,
> but let's start there first."
> "decisions - do something sensible and record the choice. Go for whatever is
> closer to RDF 1.2 direction."

- Target: the json-ld-star PR 61 tests (`third_party/testing/json-ld-star`),
  Lean 4 only, opt-in option `rdfstar`; score `l4jsonld-api --star`.
- Where the fixtures or the outline disagree with RDF 1.2 Turtle, follow RDF
  1.2 and record a local override: an annotation's `@id` may be an IRI; fromRdf
  folds any reifier of an asserted triple into `@annotation`.
- Record: `docs/designissues/2026-10-26-jsonld-star.md` § Decisions.

### Freeform composition over checked components (owner, 2026-10-25)

> "we want to enable and underwrite freeform composition as I sketch, using
> checked components and checkable paths, without anticipating each path
> explicitly. ANd maybe sure do stuff \"off the ranch\" but know we're in the
> jungle when doing so"

- Prove each component's contract once, against the wire types; a general
  composition lemma gives the guarantee of any pipeline that type-checks.
  Do not write one theorem per path (`pipeline_sound` was one path; the
  replacement is `query_sound` over any `LawfulStore` plus one theorem per
  data source).
- The guarantee of a path is computed: the composed contract plus the union
  of the named assumptions of its components (npm `run()` reports it).
- A component that is not proved may run after an explicit opt-in; its
  evidence record says so. Never report a guarantee the path does not have.
- Record: https://github.com/danbri/factoidal/issues/975#issuecomment-6393905605

### Network retrieval goes into the evidence record, as high-risk data (owner, 2026-10-25)

> "Any transactions with the global web also need to go into the evidence
> pipeline system - if we dereference http or https at least. maybe ftp,
> gopher and others, keep records of headers, ip addresses, certs, timing etc
> etc. Treat this information as potentially high risk re security/privacy."

- Every HTTP or HTTPS read for a pipeline step gives a retrieval record
  (request and response headers, redirects, remote address, TLS and server
  certificate fingerprints, timing, body SHA-256). A scheme with no record type
  is refused, not fetched without a record.
- Default deny: credential values (Authorization, Cookie, Set-Cookie, token
  query parameters) are removed, never hashed; no local address or client
  certificate; the full record stays in a local store; shared provenance gets
  a small subset unless the caller opts in.
- TLS: keep the crypto details (version, cipher suite, key exchange group,
  signature algorithm, ALPN, SNI, the full server certificate chain in DER,
  the verification result and trust anchor, SCTs, a stapled OCSP response).
  Owner, 2026-10-25, verbatim: "Re recording tls, keep more of the crypto
  details too, certs etc". Never session keys, key logs or client
  certificates.
- A retrieval is an assumption of the run, named with the body checksum, never
  a theorem.
- Pipeline wires: SELECT gives `table` ("select give table? Sure"); a source's
  name has no default from its locator ("no default"). Owner, 2026-10-25.
- Design: section 4 of `docs/designissues/2026-10-25-tabular-and-source-models.md`;
  tracking https://github.com/danbri/factoidal/issues/1035.

### Experimental code notice; AES through WebCrypto (owner, 2026-10-27)

Owner, 2026-10-27, verbatim: "main docs, cli, readme, hub should say that all
protocol, auth/security code, CLIs etc (core library) “EXPERIMENTAL
UNDEREEVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS
WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.”"

- The notice, spelled `EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.`, is at the top of `README.md`,
  `npm/factoidal/README.md`, the hub index and the hub servers page, in the
  npm package description, in every `factoidal` help text, and on standard
  error when a server, client or key command starts (`REVIEW_WARNING` in
  `npm/factoidal/bin/factoidal.mjs`). A new server, protocol or security
  surface carries it too.
- Spelling: "UNDER-REVIEWED". Owner, 2026-10-28, verbatim: "UNDER-REVIWED",
  to the question "Should the notice say "UNREVIEWED" (what ships now and what
  CLAUDE.md records) or "UNDER-REVIEWED"?"; then, 2026-11-03, "2 sure", to
  the proposal to change only the notice to "UNDER-REVIEWED" everywhere.
  Packages up to 0.29.0 carry "UNREVIEWED"; the change ships in the next
  release.
- AES (for XML Encryption and JWE, https://github.com/danbri/factoidal/issues/1081):
  WebCrypto on every JavaScript host, decisions in Lean, measured by vectors
  and a differential run. Owner, verbatim: "Why not just WebCrypto everywhere
  (browser/node or wasm fallback?)"; then "Yes" to amending the crypto policy.
  Native executables: owner, 2026-10-27, verbatim: "Ok for now: “My proposal
  is HACL* Vale on x86-64 and a refusal on other CPU”". So native x86-64 uses
  HACL\* Vale AES-GCM; other native CPUs refuse AES with a message that names
  https://github.com/danbri/factoidal/issues/677. Rule text:
  `skills/crypto-policy/SKILL.md` § AES through WebCrypto.

- For BubbleWrap native HTTPS and TLS only, the owner approved AES-GCM
  through the authorised native rustls provider, conditional on a robust
  software backend when CPU AES instructions are unavailable. The approved
  provider pin is ring 0.17.14. Review and release checks are in
  [`aes-hardware-only`](skills/aes-hardware-only/SKILL.md#bubblewrap-native-rustls-exception).
  Engine primitives, page WebCrypto, Lean TLS and other contexts retain
  their existing crypto policy and refusal rules.

### Four answers of 2026-10-28 (owner)

Owner, 2026-10-28, verbatim: "1. Y 2. Y 3. Y 4. Y. Re 3 if controversial or
risk file issue to flag for expert review", to these questions:

1. Publish npm 0.20.0: yes. It is published from the commit that cut 0.20.0
   (`0c9a222b`, CHANGELOG "Unreleased" empty), through `npm-publish.yml` in
   `danbri/factoidal-builds`, dist-tag `latest`; then the hub pages load it.
2. Remove the old F\* qualifier sentence from the public pages
   (`docs/index.md`, `docs/web/how-it-works.md`, the three conformance
   pages): yes.
3. WebDAV listener login (https://github.com/danbri/factoidal/issues/1108):
   PBKDF2-HMAC-SHA256, yes. The question named "the vendored HACL\* HMAC" as
   the source; the coordinator then chose WebCrypto PBKDF2 (`deriveBits`)
   through the host instead, as for AES above (`webdav-serve` runs only on
   Node; no PBKDF2 composed in Lean). That source choice is the coordinator's,
   not the owner's, and is named in the expert-review issue
   https://github.com/danbri/factoidal/issues/1117, as the owner asked: "if
   controversial or risk file issue to flag for expert review".
4. HTTP over XMPP (https://github.com/danbri/factoidal/issues/1107): start
   stage 1 of `docs/designissues/2026-10-28-http-over-xmpp.md`.

Owner, 2026-10-28, verbatim, on the WebDAV login: "Does “no rate limit”
expose our server passwords to automated hacking tools? In which case default
to protection but have a —dangerously-disable-ratelimits option ?" Rule: a
login surface limits failed logins by default; turning the limit off needs an
option whose name starts with `--dangerously-`, and the server warns at start
when it is used. First instance: `webdav-serve --users`
(https://github.com/danbri/factoidal/issues/1119).

### Feature-combination safety; MCP over XMPP (owner, 2026-10-28)

Owner, verbatim: "Thanks for your care re open proxy. We will need careful
documentation and theorems to ensure that subtle combinations of these
features are not disasterous." Tracking:
https://github.com/danbri/factoidal/issues/1120. A PR that adds a server
target, a transport, a client option or a tool states the invariants of that
issue it touches, and the theorem or test for each. Audit and the gate for a new
surface: `docs/designissues/2026-10-28-feature-combination-safety.md`
(section 5).

Owner, verbatim: "there is value in implementing both sides of mcp-over-xmpp
(“xmpcp”?), please progress that - issues, subagent, lit review", then "maybe
i meant xmpp+mcp as “xmcpp”; needs a bacronym" and "Note also we will want mcp
controls for factoidal CLIs too; or subsets. And webmcp options for our
browser-visible servers." Tracking:
https://github.com/danbri/factoidal/issues/1121; review and order:
`docs/designissues/2026-10-28-mcp-over-xmpp.md`. The name's expansion is the
owner's to choose.

Owner, 2026-10-28, verbatim: "Stateless mcp is future of mcp afaik; can we
align even if support classic for historical reasons and legacy
deployments?" Rule: the Lean MCP core is 2026-07-28 stateless only; the
2025-11-25 `initialize`/session flow is a separate compatibility layer over
it, for stdio and HTTP only. Record: section 7a of the design record above.

### WebDAV media types; single-file executables (owner, 2026-10-28)

Owner, 2026-10-28, verbatim: "Decisions / 1 y / 2y", to these questions
(https://github.com/danbri/factoidal-core/pull/179, desktop WebDAV labs):

1. https://github.com/danbri/factoidal/issues/1122 (PUT with no
   Content-Type): yes. A PUT with no Content-Type, and a LOCK that makes an
   empty resource, get the media type of the name's extension from a fixed
   table in Lean (`formal/lean4/L4Factoidal/WebDAV/MediaType.lean`); a name
   with no known extension stays `application/octet-stream`; a client's
   Content-Type is kept.
2. Single-file executables, stage 1 of
   `docs/designissues/2026-10-28-single-file-app.md`: yes. `deno compile` of
   the CLI with the wasm included, for six targets (`tools/build-exe.sh`,
   checked by `tools/check-exe.sh`), built and released by
   `danbri/factoidal-builds` (`exe.yml`, set `exe`). Stages 2 to 4 (the
   local web GUI, the Cosmopolitan study, signing) still need a decision.

Owner, 2026-10-29, verbatim: "if we want to facilitate ios and android apps
using it, what is our best path? C on ios?", then "Yes" to a design record and
an issue: `docs/designissues/2026-10-29-mobile-native-library.md`,
https://github.com/danbri/factoidal/issues/1198 (native library from Lean's C
with the wasm's C ABI; graphics from Lean in its section 8). Its section 9
decisions are still open.

### Fonts: safety policy, Lean shaper, pinned OFL fonts (owner, 2026-11-03)

Owner, verbatim: "fonts embed software". Answers to four questions:
"1. Make refusals understandable, and configurable, with current safety
settings easily accessed. We can also have a \"safe\" mode that uses only a
baked in, no wasm etc. ascii font." "2 yes, if license good." "3. we should
note dsig and exercise our factoidal/core signature checking but not read too
much into it." "4. our npm already huge so pinned i guess".

- One Lean `FontPolicy` value decides what font content is used; modes `safe`
  (baked-in ASCII bitmap font only), `standard`, `custom`. CFF, GSUB/GPOS and
  COLR are interpreted in Lean with fuel; hinting is not run; AAT, Graphite and
  `Wasm` tables are refused. Owner, 2026-11-05, verbatim, on the `Wasm` table:
  "update policy: we aspire to support this and build a fresh wasm engine from
  the official wasm formal defs, converted to lean." It stays refused until that
  engine exists: https://github.com/danbri/factoidal/issues/1244. A refusal names the code, the font, the table,
  the risk, the setting and its source, and what the renderer did instead.
  Allowing a table refused by default needs a `--dangerously-allow-font-*`
  option and a start warning.
- The shaper is ported to Lean; HarfBuzz's tests are the target and native
  HarfBuzz/FreeType is a differential oracle. No test data is vendored before
  its licence is recorded.
- `DSIG` is checked and the result recorded; it never changes trust or policy.
- Fonts are a pinned OFL set fetched and checked by sha256; not in npm.
- Record: `docs/designissues/2026-11-03-font-trust-and-safety-policy.md`;
  tracking https://github.com/danbri/factoidal/issues/1233.

### foafnaut2525 is the Lean browser; a Claude session leads it (owner, 2026-11-05)

Owner, verbatim: "Is this the session leading the \"make a browser rendering
engine in Lean\" work? (aka foafnaut2525, a browser not the pure foaf social net
thing it is named after)." and, to the proposal to record it: "Yes, record it in
Claude." Earlier the same day: "yes any codex work can pull into claude".

- foafnaut2525 is the browser rendering engine in Lean. It is not the FOAF social
  network application that it is named after.
- A Claude session leads this work, from 2026-11-05. It took over from the Codex
  root session, which had no credit. The work is on `main`.
- A session that returns to this work, Codex included, reads this entry, the open
  PRs and https://github.com/danbri/factoidal/issues/1230 (shared renderer) before
  it changes the renderer. Coordination goes in GitHub: a file under `/private/tmp`
  is deleted by a restart, as the overnight coordinator file was on 2026-11-05.
- Release management is separate: "One owner per release" still applies.

### foafnaut2525 releases (owner, 2026-11-05)

Owner, verbatim: "Daily releases progressing foafnaut2525 a lean web rendering
engine aspiring to be a browser. Releases improve perf, observability, standards
compatibility, ux, test passing and richness of demos." "I will declare end. One
release a day is ok, 3 is great. 4 is too many." "Put details into OKRs and be
prcise about test suites."

- One to three releases a day, never four. The owner declares the end of the goal.
- Key results, suites, baselines and commands:
  https://github.com/danbri/factoidal/issues/1245 (proposed batch 1).
- The status note `docs/web/hub/foafnaut2525-status.md` is rendered by the engine
  itself (owner, same day: "This is a good \"eat yr own dogfood\" discipline."):
  `tools/status-to-html.py` writes `web-render/fixtures/status.html`, and `test.sh`
  fails when the two differ. Update it with each release.

### Observability from the start (owner, 2026-11-05)

Owner, verbatim: "we must eng for observability, perf, debugging and automatic
ai optimization from beginning."

- Every stage of a browser host writes one JSON line for each unit of work, with
  its time, its sizes and enough fields to name the slow stage. First instance:
  `native-html-frame` and `native-html-pump-stall` in
  `labs/demos/foafnaut/run_html.ts`.
- A performance question gets a repeatable command that needs no person, so an
  agent can change code, run it and compare. First instance: `--resize-sweep`,
  read by `tools/native-frame-report.py`.
- Cost of not having this: on 2026-11-05 an agent reported live reflow as a fix
  from reading the code. The owner saw it still lag. The first trace showed 1.3 to
  2.9 seconds per frame, nearly all in the GPU draw.

### foafnaut2525: SVG basics, fonts, then page JavaScript (owner, 2026-11-07)

Owner, verbatim: "I suggest progressing the work on DRAWING SVG GOOD by passing
tons of tess."; "do gradients and so on. There is so much complex stuff to do,
let's get svg drawing basics nailed down, and also fonts."; "We should move to
VerifiedJS for JS. And get it wired up via DOM. Behaviour in pages needs to be
JS."; "VerifiedJS: implement now, I will talk to them, we can always back out.";
"don't delete the old js, we might flip back."

- Order of work: SVG drawing basics and fonts first, measured by the W3C SVG Tiny
  1.2 pixel suite (`tests/browser-wpt/svg-tiny-pixels.py`).
- Page JavaScript moves to https://github.com/BasisResearch/VerifiedJS, with DOM
  effects through typed Lean commands. Work: branch `wip/verifiedjs-page-scripts`.
- QuickJS stays in the tree and selectable. Do not delete it.
- VerifiedJS has no licence file. The owner is asking its authors. Until they answer
  it is fetched at a pinned commit and none of its source is committed here.
- SVG Tiny 1.2 is implemented in full (owner, 2026-11-27, verbatim, on the admission count of
  https://github.com/danbri/factoidal-core/issues/1166: "It still sounds like you're giving yourself
  a pass instead of getting the full thing properly implemented."). The target is all 496 files of
  the W3C suite admitted and drawn correctly, every feature group included: animation, SVG fonts,
  `textArea`, scripts and handlers, external references, media. The admission check only stops
  wrong drawing; a refusal is a gap to implement, never a place to stop. Report admitted and pixel
  counts together.
- A node of the FOAF graph may not cover another: `WebGraph.keepApart` holds the
  layout policy on each step. Owner, verbatim: "this version of the foafy svg
  doesn't come with the inability for a node to occlude another". Cost of the
  earlier choice: on 2026-11-06 a refused drag was fixed by removing the check.

### Foafnaut: what it is, its measure, BubblePopJS and Textnaut (owner, 2026-11-09)

Owner, 2026-11-09, verbatim: "created a brand new browser, with builds including native OSX,
and a wasm web-based version exposed in Factoidal hub. It is called FOAFNaut"; "our own new JS
engine called BubblePopJS"; "Also a text terminal frontend, Textnaut. The goal is to be
competitive as a real browser, measured against the official Web Platform Tests, and to be
efficient, performant, fast, private, accessible, international, and secure."

- The measure of the browser is the Web Platform Tests. The seven qualities have equal standing.
- The whole statement, and where each part is in the tree: `skills/foafnaut/SKILL.md`, "What
  Foafnaut is".
- Speed work is measured: by operation against QuickJS-NG and V8 with no JIT for BubblePopJS,
  by phase for the engine. A cloud session with no Mac can do both. First record:
  `docs/designissues/2026-11-09-foafnaut-perf-exploration.md`.

Owner, 2026-11-09, verbatim, the goal for BubblePopJS: "concrete plan to take BubblePopJS into
the big league of SOTA engines, blazing fast with and without JIT. Efficient and light profiles
for lower end hardware. Modern and freshly thought through design aesthetic. Fast, compliant, and
taking every advantage from being Lean-based, with theorems typing the codebase together and
underwriting daring heuristics, optimisations, and shortcuts." And: "Remember to test on commin
real world js and wasm, including the patterns we'll increasingly see downstream from verified
languages like Lean and Rocq."

- The plan, with its key results and the decisions it asks for:
  `docs/designissues/2026-11-09-bubblepopjs-plan.md`; tracking issue
  https://github.com/danbri/factoidal-core/issues/378 (BubblePopJS plan and proposed key
  results). It is a proposal until the owner approves its key results as an OKR batch.
- A BubblePopJS speed or compliance claim is measured on real-world code
  (`labs/demos/foafnaut/bubblepop_perf/realworld.py`, which includes output of verified-language
  toolchains) before single operations.
- Relayed by the owner the same day from the session that wrote stages A and B (`wip/bpperf`,
  `wip/bpperf-vm`): "That session stops after landing A and B, so everything from "compile
  functions with captured variables" onward is yours" (the cloud session of the plan).
- Owner, 2026-11-09, verbatim: "To avoid clashing with daily work, commit only in branches for
  tonight." This was for that night; "Work goes on main" above is the standing rule.

### BubblePopJS JIT: mode parameter accepted; LTO default and tier 2 started (owner, 2026-11-25)

Owner, 2026-11-25, verbatim: "yes start on 1 and 2 now too" and "ok launch a subagent to begin
progressing JIT", to the questions: accept the mode parameter of
https://github.com/danbri/factoidal-core/pull/557 (tier 1, proved) as the way tiers are switched
and proved; (1) make the link-time optimised build the default for the native engine; (2) start
tier 2, inline caches for property reads (target: at least 3 times faster on sites that see one
shape). Tracking: https://github.com/danbri/factoidal-core/issues/471. Each step reports its
measurement before and after.

### BubblePopJS JIT: order after tier 2 (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: "next: 1. then 2 then3 then 4. Close 475. Your advice needed on 476,
486." The numbers are those of the coordinator's question after tier 2 was measured and not landed
(https://github.com/danbri/factoidal-core/issues/471#issuecomment-7200198103):

1. The global-name cache (`vmGlobalHit` walks the environments with `findEnv` before every cached
   read: 25% of `props.js`, 14% of `method.js`).
2. Cheaper register-machine steps (values as 64-bit words, registers with no boxes; heap plan rule 1).
3. Object shapes (design: `docs/bubblepopjs-heap.md` of PR 538).
4. LTO as the default for `leanjs` (needs three packages in the factoidal-builds image first).

PR 475 is closed (replaced by PR 557). PRs 476 and 486 wait for the owner after the coordinator's
advice. Their measurements are in `docs/bubblepopjs-jit.md`, copied to `main`.

Owner, 2026-11-27, verbatim, on stages E and F of the plan (generated code), which were design only:
"ensure we get to these!" Goal of the same day: "performant JIT JS improving our ux": each step is
judged on page script time (start turn and timer turns of Particle Rex on the Linux rig) as well as
on the corpus.

A new heap field that changes rarely goes in `ColdHeap`, not in `HeapOf`: the hot record is rebuilt
at every change of the heap. Cost: `docs/designissues/2026-11-27-global-name-scope-chains.md`, trap.

### No V8, no engine of another browser (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: "Please ensure in CLAUDE.md and elsewhere that we never slip into
using V8. The hub thing is a cute demo, our main mission is a full independent web browser. Not
something that runs inside someone else's browser, js or wasm implementation." Said after a session
had written stage E as "generated WebAssembly run by the host's WebAssembly engine" (V8 on the
desktop): that wording came from the plan's Hub text and was carried to the native browser without
a check.

- Page JavaScript and page WebAssembly run on our own engines only: BubblePopJS, BubblePopWASM
  (WasmVM), and the code generators of the JIT stages. No JIT stage hands code to V8, to the Deno
  host's WebAssembly engine, or to any engine of another browser.
- Stage E is code that we generate and our own engine runs (WebAssembly run by BubblePopWASM's own
  compiled path, or Lean-compiled code); stage F is machine code from our own templates (its trusted
  primitive, "run bytes as code", still needs its own decision). `WasmVM.Aot`'s hand-off to the
  host's engine is a Hub demonstration, not a route for the browser.
- V8, QuickJS-NG and JavaScriptCore stay as measurement references and differential oracles in
  benchmarks and tests, never as the path that runs a page.
- Cost of not having this rule: on 2026-11-27 issue 471 was planned with V8 inside stage E.

### SVG Tiny pixel harness: frame border out; fonts in (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: ""can the harness exclude the 3-pixel frame border from the
comparison?" - I think yes is ok, but we should add the fonts anyway".

- `tests/browser-wpt/svg-tiny-pixels.py` leaves the outer 3 pixels of each image out of the
  comparison. Reason: the W3C PNGs draw the 1-pixel `test-frame` with stroke normalization
  (one opaque row); an anti-aliasing renderer draws two half-grey rows, about 3,344 different
  pixels against the 864 that MATCH allows. Chromium got 0 MATCH with the old bands. The
  tolerance and the bands do not change.
- The harness gives the engine the vendored OFL fonts (`third_party/fonts`) for text that the
  SVG font does not draw.
- Tracking: https://github.com/danbri/factoidal-core/issues/1165.

### Foafnaut: desktop gestures are answered at once (owner, 2026-11-25)

Owner, verbatim: "Think of user as having likely many desktop habits learned over years with
Chrome, Firefox, Safari et al." and "We should ensure all of these gut-powered interaction
attempts are honoured INSTANTLY thanks to having a UX thread that isn't trying to run 100 JS jobs
in finely sliced parallel. Make this a priority."

- Priority: Command-click and middle click open a new tab; Control-click and right click open a
  context menu for the link, image, selection or page; double and triple click select; Command-C
  copies at once. The decision of each gesture is in Lean.
- Input never waits for page scripts: these gestures use the frame already shown, on the main
  thread or in an input lane before script turns.
- Record: `docs/designissues/2026-11-24-foafnaut-concurrency-and-network.md` section 0; tracking
  https://github.com/danbri/factoidal-core/issues/1031 (also threads, tabs, processes, DNS, HTTP).
- Owner, 2026-11-25, verbatim: "For all of this do seek to be metrics driven." Each step of
  issue 1031 names its measurement (for gestures: `native-html-gesture` `queuedToActionMs` and the
  `gestures` block of `--perf-summary`) and reports it before and after.

### Foafnaut is native first; the in-browser build is a curio (owner, 2026-11-25)

Owner, verbatim: "I have never, NEVER, said we are WASM first. The ability to run inside another
browser is largely a curio at this point, and was always destined to be constrained (e.g. loading
fucking pages from the web...)."

- The native desktop browser is the product. A limit of the wasm build (no Lean threads, one
  module per Web Worker, cross-origin fetch) is not a reason to shape the native design.
- Native designs use what Lean gives natively (tasks, dedicated threads, promises, mutexes,
  channels, `IO.Process.spawn`) where it measures better; the wasm build may lag or differ.
- Cost of not having this rule: on 2026-11-25 a session told the owner "Much of our design came
  from this wasm-first path". No owner statement and no record supports it; the recorded reason
  for one Deno worker per tab is engine state held per loaded library copy, not wasm.

### Foafnaut: one engine worker per tab; a new tab page (owner, 2026-11-25)

Owner, verbatim: "one engine per tab seems good" and "It was always fairly snappy opening up a new
tab." So one engine worker per tab (839dc27f0, https://github.com/danbri/factoidal-core/issues/1031)
stays the default. A new tab must stay as fast as before: report `tabFirstFrame` before and after a
change to it. New tab page, owner, same day: links to Settings and the Console, small search forms
(SPARQL demos), and a dinosaur emoji link to the owner's game Particle Rex
(`pages/particle-rex.html`, keys WASD and arrows), which is also a real-world test of the engine.

2026-11-26: one library can now hold an engine session per tab, on a worker
(`--engine-mode sessions`) or on its own Lean dedicated task (`--engine-mode tasks`). The default
stays one worker with its own library copy per tab (`copies`). Rule, owner's brief for the night of
2026-11-25, verbatim: "Changing the default from workers to Lean tasks: land it as default only if
it measures better on tabFirstFrame, memory per tab and tab-B input latency with no frame
regression; otherwise land it behind a flag and report." Measured on Linux only against `main`
`7285ab37`: `tasks` uses 23 against 109 MB per extra tab, but its new tab first frame p95 is
1,369 against 1,269 ms and tab B's first frame while tab A loads is 1,424 against 1,122 ms. A
first report that night said `tasks` was better on the new tab first frame; its numbers counted
only the tabs that drew within 1 s, and they are withdrawn. Record (D11, sections 6 to 6b) and
macOS gap: `docs/designissues/2026-11-26-foafnaut-engine-sessions.md`. Those first-frame numbers
include CPU probes that every frame of a `--steps` run asks for and a window in use does not
(`everyFrame`, trap in `skills/foafnaut`); numbers without them: section 7 of that record.

Owner input, 2026-11-26, as written in the status note "Foafnaut engine per tab: status and
proposals": "The Linux tests had no GPU." "A Deno per tab is too costly if it is used only for
host work and WebGPU. Can we pool and reuse one or two Denos?" "New tab first frame matters, but
steady speed and memory use may matter more." So a change of the engine-mode default is judged on
steady state with 5, 20 and 50 tabs (resident memory, idle CPU per background tab, frame time p95
and `queuedToActionMs` of the tab on screen while other tabs run scripts, GPU memory per tab on the
Mac), with new tab first frame as a guard. The shape to test (not decided): every tab's engine a
Lean task in one library, one GPU owner, a pool of 1 or 2 Deno workers for host I/O, background
tabs make no frames. Work: https://github.com/danbri/factoidal-core/issues/1031.

### Theorems from any contributor; a theorem is not a design rule (owner, 2026-11-10)

Owner, verbatim: "a proof is a proof is a proof and once any model - however useless in general -
blunders into a proof then it contributes to a web of independently verified observations that
can constrain and inform engineering work." And: "We must be careful to avoid cases where poorly
considered theorems might be misinterpreted by humans or fallible AI as requiring or forbidding
particular engineering directions or UI/UX/feature design choices. This needs careful
documentation. By analogy early developer reception around RDFS often assumed that missing data
was evidence of invalid content, rather than embracing RDF's open world web ethos."

- Theorem-only tasks for new contributors and tools, with setup pointers:
  https://github.com/danbri/factoidal-core/issues/388 (theorem tasks for new contributors).
- A missing theorem is not a defect and not a prohibition. A hypothesis is not a requirement
  on web pages. An invariant describes today's code; it is not a design rule. No theorem
  decides a feature, a default or the user interface. The reading rules, the five kinds of
  theorem and the doc comment form ("Says:", "Does not say:") are in
  `docs/designissues/2026-11-10-theorems-as-contributions.md`. Those rules are a session's
  proposal: add each real misreading to that record's section 5 with its date and cost.

### XML Signature: DSA and P-384/P-521 deferred; 1024-bit RSA behind an opt-in (owner, 2026-11-17)

Owner, verbatim: "1223 1224 1227 - do not implement currently. Investigate usage, libraries. Are
they obsolete? Widely used? Both?" and "1227 - off by default and make user pass in a
"dangerously_and_regrettsbly_.... " symbol as we have done elsewhere somehow."

- https://github.com/danbri/factoidal/issues/1223 (ECDSA P-384 and P-521) and
  https://github.com/danbri/factoidal/issues/1224 (DSA): not implemented now. The issues stay open,
  and the expected failures that name them stay.
- https://github.com/danbri/factoidal/issues/1227 (1024-bit RSA keys): verification is refused by
  default. The opt-in is `Risk.rsa1024Verify` in Lean, and the `xmlVerify` option
  `dangerouslyAndRegrettablyAcceptRsa1024: true` (with a warning in the result). Signing keeps the
  2048-bit minimum.
- Answer to "obsolete, widely used, or both?", with sources:
  `docs/designissues/2026-11-17-xmldsig-dsa-p384-p521-status.md`. DSA is obsolete, although XML
  Signature 1.1 still requires its verification. P-384 is current and widely used. P-521 is
  current but rare.
- Coordinator's reading, not the owner's words: track B item 4 is no longer blocked by 1223 and
  1224, so item 5 (XML Encryption 1.1) can start.

### XML Encryption 1.1: deferrals; AES on emulators (owner, 2026-11-23)

Owner, verbatim: "I am concerned re cryptography. Wary of rolling our own. Unhappy about partial
implementation of standards. Recall some issue with aes being vulnerable when no hardware support
for some op (eg outside of x86); but this sounds risky given existence of emulators, wasm etc. We
can defer for now and add more if concrete usecases arise."

- Deferred, with expected failures: AES-192 in XML Encryption
  (https://github.com/danbri/factoidal/issues/1304, W3C WRAP.2 and AGRMNT.2) and ECDH-ES on P-384
  and P-521 (https://github.com/danbri/factoidal/issues/1223, W3C AGRMNT.3). Add an algorithm only
  for a concrete use case and only from a verified source.
- AES on an emulated CPU (CPUID reports AES-NI, the emulator runs it in software):
  https://github.com/danbri/factoidal/issues/1305, for expert review. No code change yet.
- Coordinator's reading, not the owner's words: this answer does not decide
  https://github.com/danbri/factoidal-core/pull/766 (finite-field Diffie-Hellman, dh-es, with
  1024-bit primes behind an opt-in). It stays unmerged until the owner answers on it.

### Tor in Foafnaut: desktop on macOS, keychain, no Hub (owner, 2026-11-26)

Owner, 2026-11-26, verbatim, to three questions (connect Tor to the browser; the storage key;
the Hub): "YES"; "Storage key - os keychain, yes on macosx. For now we build tor and test it
macosx only."; "Hub: NOT A GOAL. Security and browser-in-a-browser are odd bedfellows."

- Tor is connected to the native desktop browser: page requests go through the Tor worker of
  the host, one partition (circuit set) per top-level site, with a new identity control.
- The Tor state key comes from the macOS Keychain.
- Tor is built and tested for macOS. Coordinator's reading, not the owner's words: runs of the
  private chutney network in a Linux cloud container stay as development checks; the test that
  counts is on macOS.
- No Tor in the Hub (the browser running inside another browser), and none inside pages: Tor runs
  only in the host's worker. Record:
  `docs/designissues/2026-11-25-foafnaut-tor-onion-routing.md`, section 17.
- A Tor control in Settings requires a text field. The person must type exactly
  `this is not an anonymity-preserving Tor browser` to enable it. Lean checks the complete
  text, including case and whitespace. The Tor release conditions still apply. The
  command-line flag `--dangerously-use-unreviewed-tor-transport` stays for tests and scripts.
- Settings shows that the Tor worker shares the browser host process. Separate process
  isolation from page JavaScript and page WebAssembly is planned.

### One host runtime: Deno; XMPP must not break (owner, 2026-11-26 and 2026-11-27)

Owner, verbatim: "yes the intent is for this to be as internal to our packages as possible";
"Seeing some use node, some use deno, feels off."; then, to the proposal that Deno be the single
host runtime for our CLIs, servers, tests and scripts while the npm library stays usable from
Node and browsers: "ok procede cautiously, and without breaking our xmpp".

- Move one component at a time. Each move runs its suites under Node and under Deno; a move
  lands only when the Deno run passes what the Node run passes. XMPP moves last. Its two Deno
  differences are fixed (2026-11-27): all 20 XMPP test files pass under Node and Deno.
- The npm library (`import '@factoidal/core'`) keeps working in Node and browsers.
- `npx factoidal` keeps running under Node. Owner, 2026-11-27, verbatim: "keep running - yes
  pls"; then "yes, re deno" (go on with the move), and: "we don't want to be too tied to any of
  these, and the exposure to external code needs to be clear and documented". So code is not
  tied to one runtime: runtime calls go through small host adapters, and a record lists every
  piece of external code each path depends on (runtime, TLS library, crypto provider, crates,
  packages), with its version and what it decides.
- Baseline and plan: https://github.com/danbri/factoidal-core/issues/1176.

### Media: audio first; decoders vendored in factoidal-builds; OS video decoders (owner, 2026-11-26)

Owner, 2026-11-26, verbatim, to the three questions of
`docs/designissues/2026-11-26-foafnaut-audio-video-status.md` section 3: "1. vendor them into
factoidal-builds/ repo third_party/ with provenance version and license info. Include wasm and
build chain." "2. Yes. Think about how to tie all this in with Lean proofs to avoid weird weak
links." (question 2: may the Mac host use the operating system's hardware video decoder,
VideoToolbox?) "3. Yep, let's get Audio working decently before getting bogged down in the endless
woes around video, codecs etc. For audio we should be able to fully support the WebAudio API (and
eventually its use in WebXR). And we should be able to make a simple web jukebox (ideally mp3
covered too). If we need an arms length friendly site with the wasm plugins for mp3 mp4
lean-certified we can investigate that."

- Decoder Wasm modules, their build chain (Emscripten 6.0.8, source tarballs by SHA-256, flags),
  provenance and licences live in `danbri/factoidal-builds`, `third_party/media-decoders`, not
  here. `formal/lean4/L4Factoidal/Media/Modules.lean` pins each module's SHA-256 and interface
  version; `tools/fetch-media-decoders.sh` fetches them. A rebuilt module is taken on purpose.
- Audio first: the whole Web Audio API (WebXR later) and a jukebox page with MP3. Video waits.
- The Mac host may use VideoToolbox. Every part that is not Lean has a contract in Lean, Lean
  checks its inputs and outputs, it is a named assumption of the paths that use it, and a
  conformance or differential test runs it in CI. Plan, with the table of these ties:
  `docs/designissues/2026-11-26-foafnaut-audio-plan.md`. Tracking:
  https://github.com/danbri/factoidal-core/issues/1169 (audio in Foafnaut).

### Audio: AAC through AudioToolbox, HRTF data, autoplay rule (owner, 2026-11-26)

Owner, 2026-11-26, verbatim, to the three questions of section 7 of
`docs/designissues/2026-11-26-foafnaut-audio-plan.md` (1. AAC through AudioToolbox, the macOS
decoder, as Firefox does; 2. later, the HRTF data set for `PannerNode`; 3. may a page start sound
only after the person has used it, a click or a key, as Chrome and Safari do): "1. yes 2. yes 3. yes
(but with a Settings or CLI setting --dangerously-permit-audio). In future we may have other
mechanisms for page trust."

- AAC: AudioToolbox decodes it on macOS (stage H of the plan). Lean reads the MP4 container and
  checks what the decoder gives back (plan section 4). No AAC code ships.
- HRTF: `PannerNode`'s `HRTF` model uses the impulse responses that Chromium, WebKit and Firefox
  use (from the IRCAM Listen database). The licence is reported before the data is used; the data
  goes in `danbri/factoidal-builds` `third_party/` with provenance, as the decoders do (stage F,
  after equal-power panning).
- Autoplay: a real-time `AudioContext` starts `suspended`, and `resume()` waits, until the page has
  sticky activation. Lean decides which input gives activation (`WebDriver.Input.activates`); no
  page script can give it. The option `--dangerously-permit-audio` or a switch in Settings turns
  the rule off; it is a risk token in Lean (`skills/lean-risk-flags`), and the browser warns when it
  is on. A WPT run passes it and says so in its record, as Chrome's WPT runs pass
  `--autoplay-policy=no-user-gesture-required`.
- Coordinator's reading, not the owner's words: "other mechanisms for page trust" (for example a
  permission for each site) are a later design. One Lean value decides "allowed to start" today, so
  such a mechanism changes one function.
- Owner, 2026-11-27, verbatim: "ok", to the question "may I raise the lab hygiene count for the
  audio output?" (`labs/demos/foafnaut/LabHygiene.lean`: formal `extern` 32 to 38 and `opaque` 1
  to 2, the six C functions of `formal/lean4/ffi/audio_sink.c` and its handle type).

### Our own app: audio with no tap; state labels use a colon (owner, 2026-12-03)

Owner, 2026-12-03, verbatim, on the iPhone app that shows the Foafnaut ident page in
BubblePopView: "we are in an app not a browser showing untrusted web content and it is our browser
engine, so we can suspend the rule about needing a touch or click before audio engages."

- An app of ours that shows our own bundled page (not web content from another origin) sends
  `dangerouslyPermitAudio: true` on the script session start (`Risk.audioWithoutActivation`), and
  prints the warning at start. The page starts its `AudioContext` at load. A host that shows web
  content keeps the autoplay rule of 2026-11-26.
- Coordinator's reading, not the owner's words: the decision is for bundled pages of our own apps.
  A BubblePopView that loads a page from the network keeps the rule until the owner says otherwise.

Owner, same day, verbatim: "never write \"sound on\" (ambiguous wrt state vs action); when a
state write \"sound: on\" (or off)."

- A label that shows a state has the form `name: value` ("Sound: on", "Sound: off"). A label
  without the colon reads as an action. This applies to pages, Settings, the Hub and CLI text.

### Rendering speed: 60 to 90 Hz, a checklist and a frame budget gate (owner, 2026-12-02 and 2026-12-03)

Owner, 2026-12-02, verbatim, on the Foafnaut ident page in BubblePopView on the iPhone: "still we
shouldn't be sending the full dom. For a simple animiation like this I would expect us to be able
to serve it at webxr-speeds ie 60-90hz without breaking a sweat."

Owner, 2026-12-03, verbatim: "ALSO please ensure every insight from this work informs our SKILLS
documentation and tooling, whether ios-specific, svg-related, graphics or rendering in general. We
do not want to end up with graphics this slow and janky ever again so a checklist and some built-in
code based tooling would be invaluable here."

- Before a change to the paint path, the scene compile, the tile listing, a shader, animation, a
  host frame loop or a device build, read
  [`skills/rendering-performance/SKILL.md`](skills/rendering-performance/SKILL.md): answer its design
  checklist, and run its checks before the change lands. The gate is `tools/frame-budget.py`, with
  budgets in the repository. Tracking: https://github.com/danbri/factoidal-core/issues/1381 (frame
  path: 60 to 90 Hz on the iPhone, frame budget gate). Record:
  `docs/designissues/2026-12-03-bubblepopview-frame-path.md`.
- A speed rule in a skill names the command that checks it. Where the check is a count, it is a
  gate with a budget, not a tool that only lists. Cost of not having this: `skills/lean4-performance`
  had the rule on `Float.ofNat` since 2026-11-09, with `tools/lean-literal-parse-audit.py`, which
  listed and was run by no build. `SVGCurves.lean` was written without the import, and on
  2026-12-03 that conversion was 25% of every render call. The session that found it then wrote it
  into a design record as a new defect of Lean core, because it had not read the skill.
- An insight from speed work goes into the skill of its area in the same landing (iron rule 14):
  `rendering-performance`, `foafnaut-ios`, `foafnaut`, `lean4-performance`, `perceived-performance`.

Owner, 2026-12-03, verbatim, after a session started a GPU measuring tool on Linux while fixes with a
measured cause were not on the phone: "It seems to me that we have known for many hours the core cause of
being slow (avoidable repetition in tight loops, underexploited gpu compute/storage capability, etc.), and
the shape of a solution has been clear. Metrics are essential BUT I am worried to see you messing with linux
gpu mechanics when the expected fixes we know about are undeployed. Your fine grained metrics will be
essential for squeezing out final efficiencies of course. Are we on track or losing focus?"

- A fix whose cause is measured goes on the device, and is measured there, before work starts on a new
  measuring tool. Rule 6 of `skills/rendering-performance/SKILL.md`, with its cost.

Owner, the same day, verbatim, after the coordinator paused the GPU layers work to give its agent slot to
the WebDriver gate: "When is next stage of this to happen? Why PAUSED? this is biggest win."

- When agent slots or the build lock are short, the order is by expected gain on the device. Work on a
  tool, a record or a new surface never takes the slot or the build of the largest open speed win. A
  status report gives the order of the open speed wins and says which agent has each one.
- Order on 2026-12-03: the fix for the sound path, GPU layers stage 0 and stage 1
  (`docs/designissues/2026-12-03-gpu-compositor-layers.md`), the opacity paint value with the touch fix,
  then the WebDriver listener. Cost of the wrong order: the layers build was stopped two times and the
  layers agent was paused for about 25 minutes while a Lean gate for a tool was written.

Owner, 2026-12-03, verbatim, on the finding that the phone's Lean core was built at `-O1`: "I
thought we were on -O2 😞 Slower builds for faster perf are generally worth it, unless we are
making a test build for some specific quick check that isn't for device/graphics perf."

- A build that goes on a device, or that gives a graphics or speed number, uses the full
  optimisation of the reference build for all C that Lean generates (Lean core, runtime, engine):
  the same level (`-O3` on Linux today) and the same flags (`-fwrapv`, `-ffp-contract=off`,
  `-DNDEBUG`, heartbeat removed). A longer build is accepted. A quick-check build may use less;
  its report says so, and no speed number comes from it. State on 2026-12-03: phone engine and
  runtime `-O2`, Lean core `-O1`.

Owner, 2026-12-03, verbatim, on the finding that the iPhone host uses the engine path that keeps
nothing between frames: "this is a big screwup and maybe my fault from building this up from a toy
demo instead of starting with clear instructions to make our entire browser work in iOS. We have
had other investigations into doing more with GPU. I hope these enquiries are joined up with our
treatment of this issue - please search Issues list."

- Before a design for the frame path, a host frame loop or GPU work, search the issues and
  `docs/designissues` and name the related work in the design record. The related work on
  2026-12-03: https://github.com/danbri/factoidal-core/issues/398 (scene state kept on the GPU),
  https://github.com/danbri/factoidal-core/issues/1124 (kept display list, `have` and byte
  patches), https://github.com/danbri/factoidal-core/issues/495 (animation frames fixed at 16 ms),
  https://github.com/danbri/factoidal-core/issues/1309 (native host frame parity). Cost of not
  doing it: the kept-frame work of November is reached only with the request field `layers:true`,
  which the Deno host and the Hub send. The Rust desktop host and the iPhone host, both written
  later, do not send it, and no session compared the request fields.
- Coordinator's reading, not the owner's words: a new host asks the engine for frames with the
  same request contract as the desktop browser, not with a smaller one of its own. The owner
  answered the question about the whole browser on iOS the same day: see the next section.

Owner, 2026-12-03, verbatim: "We discussed buffering animation data on gpu for rapid access. Happening?"
Then, while the coordinator wrote the record of the answer: "Just ship layers" and "Also the device and
laptop are on same network now".

- GPU compositor layers stage 1 goes to the phone in the next build, behind `-BubblePopLayers 1`
  (https://github.com/danbri/factoidal-core/issues/1383, compositor layers on the GPU). The stage 0 rule
  table no longer decides whether stage 1 is built: the raster rules are chosen from one dump, and the phone
  result decides the next change. Checks before the phone: the engine builds, and the composed picture
  agrees with the plain picture on Linux. Layers builds use `tools/buildslot.sh -p 1`; other speed wins use
  `-p 2`.
- A design step that is agreed in chat gets an issue and a place in the order of open speed wins in the same
  landing as its record. Cost of not having this: step 4 of section 6 of the frame path record (animation
  values kept on the GPU) had no issue, no stage and no agent, and the owner had to ask. It is now
  https://github.com/danbri/factoidal-core/issues/1389 (steady frame: data kept between frames and on the
  GPU), with the measured split in section 9.15 of that record.
- Coordinator's reading, not the owner's words: (a) "ship" means on the phone behind the launch option; the
  app's default stays the plain path until a phone run shows that layers are better, then the default
  changes. (b) "On the same network" means that the Mac can reach the phone for installs, runs and the
  WebDriver endpoint over Wi-Fi.
- Result, 2026-12-03 (record section 9.17 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`):
  layers stage 1 runs on the phone (build 8, commit 7ce7e5d4b). At full resolution it serves as many frames
  as the default path, which draws at scale 2 during motion. The default stays the plain path: the picture
  compare on Linux has not run and the footprint is 100 to 420 MB higher. The first phone runs went before
  that compare (its Linux build was more than 30 minutes from its end; a phone run is 3 minutes) and found a
  host defect. Coordinator's rule, not the owner's words: a phone run behind the launch option can go
  before the Linux picture compare when its report says that the picture is not checked; the app default
  does not change before the compare passes.

Owner, 2026-12-03, verbatim, after that result: "Seems like layers or some successor should be default
except when memory or gpu constrained".

- Compositor layers, or the path that replaces them, are the default frame path of BubblePopView. The plain
  path is for a device that is short of memory or whose GPU refuses the work. This replaces "the default
  stays the plain path" of the result above.
- Coordinator's reading, not the owner's words: (a) the default changes in phone build 9, after the picture
  compare on Linux passes: a wrong picture is a defect, not a memory or GPU limit. The footprint that is
  not explained no longer holds the default; it stays an open item with a budget. (b) "Constrained" is
  decided in Lean from limits that the host gives in the request (memory available to the process, a
  memory warning, largest texture, Low Power Mode, thermal state). A refused raster gives one plain frame;
  it never turns layers off for the session. (c) `-BubblePopLayers 0` keeps the plain path for comparison
  runs. Tracking: https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU).
- Result of the picture compare, 2026-12-03 (Linux, `layers_run`, the composed picture against the plain
  picture at 1.5, 8, 15, 24 and 32 s, at scale 2 and at scale 3): pass. Share of pixels that differ by
  more than 16 levels: 0.03% to 0.33%; longest row of such pixels: 7 to 22 px (edges of shapes only). The
  rule is a gate in the test: share under 0.5% and longest row 32 px or less. So phone build 9 has layers
  on by default.
- Correction, 2026-12-03, 23:30 UTC (coordinator's error, rule 14): that compare ran on
  `foafnaut-ident-cut-paper.html`. The app shows `foafnaut-ident-sound-noconv.html`. On that page the
  compare fails on the build 9 library at scale 2 (3 of 3 samples: share 0.42% to 0.49%, longest row 359 to
  441 px, largest difference 91 levels); the cause is not known yet. So the layers default of build 9 has
  no picture check on the page of the app. Until the cause is found, a phone report of build 9 says "the
  picture is not checked on this page", and the phone runs include the plain path for comparison. Rule: a
  gate that decides a default runs on the page that the app shows, and on a page set
  (`skills/rendering-performance/SKILL.md`, trap 20).
- Cause, found 2026-12-03, 23:35 UTC: an engine defect, not a gate defect. The composite op of the slice
  that holds the two HTML chips ("Tap to play with sound", "Sound: on") is a translation with a fraction
  (131.189, 0.625). The host samples the raster with a linear filter, so each edge pixel gives 0.12 to 0.24
  of its coverage to the adjacent pixel: the chip outline and the text are soft with layers on. Control:
  two plain runs differ in 0 pixels. Fix, stage A: the engine puts each raster origin on a whole target
  pixel (`snapRegion`, `labs/demos/foafnaut/WebLayers.lean`, branch `wip/layers-origin-snap`); the picture
  compare of that fix on the page of the app decides if layers stay the default in the next phone build.
  Record: section 11.8 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`.
- Result, 2026-12-04, 00:32 UTC (Linux, library of commit b5efacbc6: `main`, host work and stage A): on the
  page of the app the compare passes at scale 2 (6 of 6 samples, exact rule, longest row 7 to 20 px) and
  at scale 3 (5 of 5 samples at rest, exact rule; a new sample at rest at 4.5 s: share 0.006%, row 4 px).
  The sample at 1.5 s at scale 3 has one row of 40 px: it is a falling drop in motion (`path.drop`,
  animation `fall`, about 54 px for each frame), and it passes the rule for a sample in motion. Cut-paper
  page: 6 of 6 at each scale. Fallback frames: 0. So layers stay the default in phone build 10, with a
  picture check on the page of the app. The gate has a rule for each sample: exact at rest; `edges` in
  motion, with a text that names the animation (`tools/ios/layers-gate-pages.json`; checked by
  `tools/ios/test_gate_pages.py`). Stage A is on `main` (merge 3870d163c).
- Result on the phone, 2026-12-04, 01:11 UTC (build 10, commit 39654b52a; record section 9.20 of
  `docs/designissues/2026-12-03-bubblepopview-frame-path.md`): layers at scale 3 serve 55.0 frames for each
  second from 5 to 20 s and 58.7 after 25 s, as many as the plain path at scale 2. The chip text is sharp in
  the window picture. Footprint: plain 187 to 250 MB (build 8: 383 to 475 MB, before the sound buffer fix);
  layers 248 MB steady, 515 MB highest (420 MB with a 16 MiB texture pool). Open: one frame of about 200 ms
  in 11 to 13 seconds of each run on both paths, at the frames with a new layout
  (https://github.com/danbri/factoidal-core/issues/1395, cost of a frame with a new layout); 23 fallback
  frames for group opacity. Coordinator's error (rule 14): the first build chain stopped after the Lean source
  build, because my compile check did not set the define of the app build; rule in
  `skills/foafnaut-ios/SKILL.md`: cheap checks of every later step run before the first long step.
- Result on the phone, 2026-12-04, 04:12 UTC (build 11, commit c7fda9255 = build 10 + os2; record section
  9.22): after the first 2 seconds the longest frame is 33.4 ms with layers and 29.4 ms on the plain path
  (build 10: 8 and 11 frames of 180 to 228 ms). Layers at scale 3 serve 58.3 frames for each second from 5
  to 20 s and 60.0 of 60 ticks after 20 s. Open: footprint with layers at rest 310 MB against 248 MB in
  build 10 (textures at rest 100.8 MB against 33.9 MB; the cause is in the engine's layer list after os2,
  https://github.com/danbri/factoidal-core/issues/1383); first frame 298 ms and a frame of 209 ms in second
  1; CPU of the process 720 to 760 ms for each second at rest; a tick rate above 60 on the 120 Hz display
  is not tested. Coordinator's error (rule 14): the runs started 105 minutes after the install, because the
  phone was locked and a script on the Mac that waits for the unlock needs a person; rule in
  `skills/foafnaut-ios/SKILL.md`, trap 12: the cloud session does the wait with the plain lock state read,
  then starts the proven runs command.
- Result on the phone, 2026-12-04, 08:05 UTC (build 13, commit `af8dd79c89a322c6f3bc86e6fde53c353d016f9e` =
  the frozen candidate 073ae2d6c + one host fix; on `main` as merge 97f650594; head of branch
  `wip/ios-build-13`; record section 9.27). Owner, 2026-12-04, verbatim, on the first run (the default
  launch: layers, scale 3, 60 ticks): "wow that one was great"; on the second run (the plain path): "run 2
  good also:)"; then: "make sure we know which version made it! and tagged and merged to main". Numbers: at
  60 ticks layers serve 58.4 frames for each second from 5 to 20 s and 60.0 of 60 after 25 s; at 120 ticks
  (the first test above 60) 115.1 and 120.0 of 120. Longest frame after the first 5 s: 33.3 ms. CPU of the
  process at rest: 695 ms for each second = 445 on the Lean task threads (the sound render task, with no
  sound to make) + 248 on the main thread. Start to the first picture: 415 to 443 ms in four of seven runs.
  Footprint at rest with layers: 241 MB (build 11: 310 MB). Open: footprint peak during motion 481 to
  578 MB with layers; one frame of 168 to 474 ms in the first 2 s; the sound repair
  (https://github.com/danbri/factoidal-core/issues/1384, cost of one sound quantum) and the page start
  repairs are not in this build. The tag `foafnaut-ios-build-13` is not on GitHub: the cloud session cannot
  write tags (HTTP 403); the owner makes it with their own credentials. Coordinator's reading, not the
  owner's words: each phone build that the owner judges is recorded here and in the record by its full
  commit id on the same day, its branch `wip/ios-build-N` is kept, and it is on `main` before the report.
  Coordinator's error (rule 14): the first build chain stopped in the Mac precheck, because a host header
  called a function that the public iOS SDK does not declare and no Linux gate compiles Objective-C; rule
  in `skills/foafnaut-ios/SKILL.md`, trap 16: the host syntax check runs on the Mac when a candidate is
  frozen, before the review prompt.
- State of phone build 14, 2026-12-04 (record section 9.29): built on the Mac from commit
  `6530627242461ae82ce21cd9d10f9ad1716726c8`; frozen head of branch `wip/ios-build-14`:
  `103dd8735ea0f67b1022a19a2a0b2423452164ce` (gate data and skill text only on top of that commit). It
  is the engine of release 0.42.0. Gates on Linux: picture gate on the 14-page set at scale 2 and at
  scale 3: 6 pass, 0 fail, 8 pages make no layer; frame budget gate: 104 checks, 85 pass, 0 fail, 19
  expected failures. Not installed and not measured on the phone: the phone and the Mac were on
  different networks (`docs/designissues/2026-12-04-ios-delivery-across-networks.md`). Coordinator's
  errors (rule 14): a worker's test count came from a run before its last edit, and the committed
  budget file failed that test; the maximum of a check was inside the spread of its measure
  (https://github.com/danbri/factoidal-core/issues/1404, frame budget count not stable). Rules:
  `skills/subagent-prompting/SKILL.md`, "A test count in a report comes from a run after the last
  edit"; a budget maximum is set outside the measured spread of its metric, by the ratchet rule.

Owner, the same message, verbatim: "Are we doing all the lean build caching that we can? Lake etc tooling i
mean" and "Are devtools helping us with timings?"

- Build caches: the answer was "no". What is in use, what is not, the measured split of a full build and
  the CI check that needs a compile: `docs/designissues/2026-12-03-lean-build-caching.md`; tracking
  https://github.com/danbri/factoidal-core/issues/1390 (lab build compiles all lab modules each build).
- Debugging tools: the answer was "partly". Until that message every phone number came from the app's own
  one-second records. The first uses of the remote debugging work on the phone (a scripted tap, the window
  picture copied from the phone) are in section 9.18 of the frame path record. A timeline for each frame on
  the phone is not built: https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView: remote
  debugging and automation), stage 0.

### The phone work must hold for all web content, and it is the foundation of the browser on iOS (owner, 2026-12-03)

Owner, 2026-12-03, verbatim: "I hope all this work generalises to other web content on same engine/browser"
and "You should be laying a foundation for the ios build of complete foafnaut browser..."

- A change made for the ident page is an engine change for all content. A special case for that page (a
  page name, an element id, a constant fitted to it) is a defect. A budget or a rule table that was fitted
  on one page says so where it is written.
- The iOS test app is the first stage of the browser host on iOS, not a product of its own. Its build
  steps are scripts in `tools/ios/` in git, not files under `/private/tmp` on one Mac. Its host asks the
  engine for frames with the request contract of the desktop host.
- Coordinator's reading, not the owner's words: (a) before a frame path becomes the default for content
  other than the bundled ident page (the desktop browser, a BubblePopView that loads other pages), its
  gates (picture compare, frame budget, fallback counts by reason) run on a set of pages of different
  kinds, not on one page. The layers default of phone build 9 is for the test app with its bundled page.
  (b) The gap from the test app to the complete browser, with stages and a check for each stage, is in
  `docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`; it is a proposal until the owner
  approves its stages. Tracking: https://github.com/danbri/factoidal-core/issues/1337 (Build Foafnaut for
  iOS and define BubblePopView).

### Foafnaut on iOS and iPadOS is a major goal; mobile needs fluid motion (owner, 2026-12-03)

Owner, 2026-12-03, verbatim, to the question whether the whole Foafnaut browser on iOS (tabs,
navigation, network) is now the goal:

> "Aside: YES, entire Foafnaut browser running on iOS and iPadOS is (and was) always a MAJOR GOAL.
> This particular first experimental iOS demo app (the animation) serves to shake out issues:
> * bureacracy and busywork around Apple's developer tooling and program
> * get ios builds into our regular routine"

Owner, a few minutes later, verbatim:

> "... and also we want to be able to post a "this was rendered on an iphone by a
> WPT-93%-capable codebase that Apple makes difficult to ship to appstore" promotional animation at
> some point. Also when we move to having mobile builds we want to start to bring a bit of
> character to the browser, otherwise it seems little improved over generic webviews. So it's a
> step towards more character, befitting the mobile, touch-first world rather than treating mobile
> as inherently a reduction of desktop capabilities. For this we need fluidity - jank is never
> great but it really kills the mobile experience. Nobody will sit through animations if they seem
> to be slowing down the phone, making it run hot, use up their batteries etc etc."

- The whole Foafnaut browser on iOS and iPadOS is a major goal. The ident animation app is the
  first experimental app. It has two purposes: to find the problems of Apple's developer tools and
  developer program, and to make iOS builds part of the regular routine.
- Mobile is touch-first. Do not design the mobile browser as the desktop browser with functions
  removed. Mobile builds are where the browser starts to get its own character.
- Fluid motion is a requirement on mobile. A frame path or animation result for a phone reports
  heat and energy with the frame times: CPU time of the process, thermal state, Low Power Mode,
  and no work when nothing changes. Checks: `skills/rendering-performance/SKILL.md`, Checklist 3.
- Coordinator's reading, not the owner's words: (a) "regular routine" means that
  `danbri/factoidal-builds` builds the iOS engine and app from scripts in `tools/ios/` (on
  2026-12-03 the scripts are in `/private/tmp` on one Mac); tracking
  https://github.com/danbri/factoidal-core/issues/1337 (iOS host and BubblePopView) and item 6 of
  https://github.com/danbri/factoidal-core/issues/1381 (frame path). (b) "WPT-93%" is the wording
  of a possible later post, not a measured score; a published text gives the measured score of its
  date (`skills/wpt-runs`). (c) "Character" has no design yet; it is the owner's to define.

### A release-grade demo from the work so far; then the general picture (owner, 2026-12-04)

Owner, 2026-12-04, verbatim, after phone build 13 (the ident page at 60 of 60 and 120 of 120 frames
at rest): "i'd like to see synthesis of progress so far into a release-grade demo, even if it leaves
us with dangling issues to follow up on" and "After all, this is just one page; the web contains
billions! we need to step back and look at the general picture. Also a release means I can send the
demo to friends to try."

- The work on the ident page ends in a release that a person outside the project can try. Open
  items become issues; they do not hold the release.
- After that release, speed work is judged on a set of pages of different kinds, not on the ident
  page. A change that helps only that page is not a result.
- Coordinator's reading, not the owner's words: (a) "try" needs a channel that a friend can use
  with no developer account and no build: a URL, or a package to download. The iPhone test app
  is signed with a personal team and installs only on the owner's own devices; a channel to other
  iPhones (TestFlight) needs the paid Apple Developer Program, which is the owner's decision.
  (b) Phone build 14 (the sound engine at rest, the page start repairs) is the last build made for
  the ident page; it is the engine of the release. Plan and the state of each channel:
  `docs/designissues/2026-12-04-ident-demo-release-and-general-picture.md`; tracking
  https://github.com/danbri/factoidal-core/issues/1406 (release 0.42.0: the ident demo).
- Owner, 2026-12-04, verbatim, to the statement that the cloud session cannot write tags: "sure I
  can tag when time comes". The release manager gives the owner the full id of the release commit
  and the tag command in a code block; the owner makes the annotated tag `v0.42.0`. No build of
  the release is dispatched before the tag exists.
- Owner, 2026-12-04, verbatim: "Make a release over wifi/3G/Tailscale, devices are not on same LAN
  much of today". Coordinator's reading, not the owner's words: a phone build must reach the phone
  when the phone and the Mac are on different networks, with Tailscale as the only link. Apple's
  device connection (`devicectl`) needs one network or the cable (measured: `CoreDeviceError 1011`
  with Tailscale on and two networks). The route is an install page served inside the tailnet; it
  installs the app but gives no frame record. Route, limits and state:
  `docs/designissues/2026-12-04-ios-delivery-across-networks.md`. A phone report says which route
  delivered the build and which numbers could not be read for that reason.

### Formal-verification batch approved; claims register first (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: "file them all!", then "Approve, start P1", then "keep working on
this all night". Batch: https://github.com/danbri/factoidal-core/issues/1189 (OKR batch,
formal-verification discipline after https://www.anthropic.com/research/formal-verification);
record `docs/designissues/2026-11-27-formal-verification-post-review.md`.

- P1 first: `foundation/claims.toml`
  (https://github.com/danbri/factoidal-core/issues/1178, claims register). The word "proved" in
  a release note, hub page or README is for a register entry only. The owner reviews the register;
  entries are Claude proposals until the owner marks them reviewed.

### Foafnaut timelines, remote debugging and WebDriver scores (owner, 2026-11-27)

Owner, 2026-11-27, verbatim: "Do items 1 and 2" and "Yes to a and b", to these proposals
(session on https://github.com/danbri/factoidal-core/issues/1168, real-page load time):

1. Write the host's trace records (`native-html-load-phases`, `native-html-frame`,
   `native-html-script`, engine-worker records) as a Trace Event Format file, so that a run's
   timeline opens in Perfetto (https://ui.perfetto.dev) or the Chrome DevTools Performance panel.
2. Live remote debugging, WebDriver BiDi first, then a part of the Chrome DevTools Protocol only
   where Chrome's own panels need it. Tracking https://github.com/danbri/factoidal-core/issues/372.
   A debug port is a security surface: the experimental code notice, a `--dangerously-` option, the
   invariants of https://github.com/danbri/factoidal/issues/1120.
   (a) `branch-wpt.yml` in `danbri/factoidal-builds` gets the input
   `dangerously_enable_webdriver_endpoint` that `skills/wpt-runs` described but that never existed;
   one branch run of `webdriver/tests/classic/` gives the first WebDriver numbers.
   (b) Full runs report the classic wdspec tests.

Context for the owner's question "Can chrome/firefox do that remotely??" (coordinator's answer, not
the owner's words): Chrome DevTools attaches to any Chrome DevTools Protocol server over WebSocket;
Firefox's remote debugger speaks its own protocol, not Chrome's, and supports WebDriver BiDi.

### Foafnaut on iOS: navigation glue approved; TLS trust on iOS (owner, 2026-12-06)

Owner, 2026-12-06, verbatim, to two questions on stage 4 (navigation and network) of
`docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`: "1 yes" and "2A with B also
implemented and selectable in Settings".

- Question 1 was the Rust glue that https://github.com/danbri/factoidal-core/issues/1338 says needs
  approval: an iOS adapter in `tools/ios/view-host` for `native-core`'s `Browser`; the desktop
  socket, HTTP/1 and TLS code moved to a crate that the iOS host can use; a static table of the
  engine's `web_http1_*` functions for iOS. Approved. The glue moves bytes and passes facts; browser
  decisions stay in Lean.
- Question 2 was the source of TLS trust anchors on iOS, where `rustls-native-certs` 0.8.5 finds none
  (its `unix, not macos` branch reads OpenSSL file paths). Default: A, `rustls-platform-verifier`
  (Apple's SecTrust and the system trust store). Also implemented: B, `webpki-roots` (Mozilla's root
  list in the app), chosen in Settings. Coordinator's reading, not the owner's words: the choice is a
  Lean setting value, as the other network settings are (`L4Factoidal.Net.TlsSetting`); Settings
  shows which source is in use.

### Addresses of the browser's own pages: foafnaut:// (owner, 2026-12-06)

Owner, 2026-12-06, verbatim: "A, but lets use foafnaut://", to the question whether the address
bar shows the browser's canonical address (A, then `foafnaut:about`) or the typed `about:foafnaut`
(B). So each built-in page has one canonical address, in the form `foafnaut://NAME[/ARG]` (for
example `foafnaut://about`, `foafnaut://search/hello`), and Lean routes a typed `about:foafnaut` or
`foafnaut:NAME` to it. `about:blank` and `about:srcdoc` keep the meaning that WHATWG HTML and Fetch
give them (RFC 6694 registers the `about` scheme). Work:
https://github.com/danbri/factoidal-core/issues/1473.

### Foafnaut on iOS: bookmarks and history in LWS pods; usability round (owner, 2026-12-07)

Owner, 2026-12-07, verbatim, after the first web pages loaded on the iPhone: "Scrolling is juddery
especially when left to ineria ie after a rapid touch event or series. Please research platform
conventions." "Layout engine is not yet fully conventional vs webkit et al, can we make a round of
differential tests and strive for near pixel perfect renders as a capability even if we are able
to do things differently?" "Any offloading from main thread we can do in lean." "Long press on
links should give info on where they go - in console if nowhere else." "Plus we need a star icon
unfilled vs filled to left of url bar representing bookmarking of page. Bookmarks/history should be
in lws pods which could be remote."

- Bookmarks and history are stored in an LWS pod, which may be local (in the app container) or
  remote. The bookmark state shows as a star left of the address field: unfilled when the page is
  not bookmarked, filled when it is. The star is Lean chrome.
- Coordinator's reading, not the owner's words: "near pixel perfect" is a capability measured
  against WebKit and Chrome on a page set; a difference that we choose is recorded as a choice,
  not counted as a defect. Work: https://github.com/danbri/factoidal-core/issues/1473.

### Foafnaut on iOS: the long-press menu is drawn by Lean (owner, 2026-12-07)

Owner, 2026-12-07, verbatim, to the question whether the long-press link menu stays an iOS action
sheet (`UIAlertController`) or is drawn by Lean: "Lean, so it is portable. We can do more native
later."

- The long-press menu (link address, open, open in a new tab, copy link, share) is Lean chrome:
  Lean decides its items and draws it, as it draws the address bar and the tab strip. The host
  passes the touch facts and does the action that Lean asks for (copy to the pasteboard, the share
  sheet).
- Coordinator's reading, not the owner's words: the same Lean menu serves the desktop browser's
  context menu. A native menu can come back later as a host option, not as the default.

### Apple Developer Program (owner, 2026-12-07)

Owner, 2026-12-07, verbatim, after the install from a page inside the tailnet gave no clear result
and could not give frame records: "I think i should set up apple developer account". This answers
the open question of stage R5 of https://github.com/danbri/factoidal-core/issues/1406 (a channel
to other iPhones, TestFlight). Coordinator's reading, not the owner's words: after enrolment,
phone builds go through TestFlight (any network; friends' phones); measured phone runs still use
`devicectl` on one network or the cable. Signing keys and the App Store Connect API key stay in
the owner's keychain or in CI secrets, never in a chat or in the repository.

### Goal: mobile Foafnaut browsers on iOS and Android, with LWS pods (owner, 2026-12-07)

Owner, 2026-12-07, verbatim (`/goal`): "performant stable mobile foafnaut browsers on ios and android
(with remote LWS pods for bookmarks, history etc.)."

- Both phones are measures: the owner's iPhone 17 Pro and a low-end Motorola moto g06 (MediaTek
  Helio G81, Mali-G52, 4 GB; owner: "should be a good test of whether our browser respects the low
  end"). A speed or stability result names the device and the build commit.
- Bookmarks and history are stored in a remote LWS pod when one is set (the earlier rule of the
  same day). Tracking: https://github.com/danbri/factoidal-core/issues/1500 (bookmarks in a remote
  LWS pod), https://github.com/danbri/factoidal-core/issues/1473 (iOS browser),
  https://github.com/danbri/factoidal-core/issues/1495 (Android).
- Coordinator's reading, not the owner's words: under this goal the coordinator chose the open
  decisions of issue 1500 so the work can go on, each to be changed if the owner says otherwise:
  (a) first login method: an access token pasted into Settings and kept in the OS keychain;
  Solid-OIDC or the project's authorization server comes next; (b) no copy or sync of the
  bookmarks kept on the device when a pod is set; the pod is the store from then on; (c) history
  goes to the same pod, in its own container, with the same rules.

Owner, 2026-12-07, verbatim, for the night of 2026-12-07: "Please conmtinue progressing these mobile
versions while I am afk, do not get blocked, assume sensible permissions. Don't communicate to outside
world (PRs etc) but you can commit and push to our factoidal repo(s) and to these 2 phones freely."
Coordinator's reading: for that night the coordinator checks out reviewed commits on the Mac build tree,
builds, and installs on the iPhone and the moto g06 without asking; no PRs, issue comments only where a
work rule already asks for them.

### LLM enrichment of pod data: local model, cloud pod (owner, 2026-12-08)

Owner, 2026-12-08, verbatim: "Lets gocus on Cloud pods for now, including enrichment via llm."; on
https://github.com/danbri/factoidal-core/issues/1522: "Enrich against clud server eg fly"; in chat:
"qwen etc can run on mac but bookmarks are in server eg fly".

- The model (Qwen through `mlx_lm.server`) runs on the Mac, bound to 127.0.0.1. It reads bookmarks
  and history from the cloud pod (https://foafos-xmpp.fly.dev:8443/) and writes enrichments back to
  that pod under `/foafnaut/enrichment/`, as separate resources with provenance; never into a
  bookmark. Design: `docs/designissues/2026-12-08-pod-llm-enrichment.md`.
- Coordinator's reading, not the owner's words: the first runs use the bookmark title and URL plus
  the text of the public page, fetched on the Mac with a retrieval record; the page text goes only to
  the local model.

### HTML forms and page scripts before more phone work (owner, 2026-12-08)

Owner, 2026-12-08, verbatim: "I feel like our entire system has very poor support for HTML forms and
associated scripting, and perhaps we might do better to attend to that general problem for a day or so
first. Get some progress on Web Platform Tests for CSS/HTML and forms etc.? look at state of JS?"

- For about a day, the work order is HTML forms (form controls, form submission, constraint validation,
  focus and text editing in controls) and the page scripts that use them, measured by the Web Platform
  Tests (`html/semantics/forms/`, `html/semantics/interactive-elements/`, the form parts of `dom/`,
  `css/` where it styles controls) and by the BubblePopJS state.
- Coordinator's reading, not the owner's words: phone builds already started still land, but new phone
  work waits. A forms result names the WPT directory, its pass and fail counts, the engine commit and the
  baseline run it is compared with (`skills/wpt-runs`).

Owner, 2026-12-09, verbatim: "yes, largest failing WPT directories next" and "Also forms - it may shake out
deeper flaws in our design causing fails elsewhere". So the forms work continues beside work on the WPT
directories with the most failing subtests. A forms fix names its cause as a shared engine mechanism or as
local to forms; a shared cause is fixed at the mechanism, measured outside forms, and recorded on
https://github.com/danbri/factoidal-core/issues/1546 (shared engine causes found by forms work).

Owner, 2026-12-09, verbatim: "WebCrypto - yes but bear in mind cryptography an ouncements from Anthropic et al
this month". Coordinator's reading, not the owner's words: page WebCrypto implements what the W3C specification
requires, with HACL* primitives only; no cryptanalysis; no classical public-key algorithm (P-256 included) becomes
a new default in our own protocols; NIST post-quantum algorithms come first among new primitives; a library that
is not HACL* needs the owner's approval. Sources: https://www.anthropic.com/news/joint-statement-cryptography,
https://www.anthropic.com/news/joint-statement-post-quantum-cryptography,
https://www.securityweek.com/openai-anthropic-confirm-cryptographic-flaws-as-browsers-move-away-from-p-256/.

Owner, 2026-12-09, verbatim: "libcrux approved". Cryspen libcrux may supply the ML-KEM and ML-DSA primitives of
page WebCrypto, beside HACL*. It is pinned by commit or version, its provenance and licence are recorded, and the
constant-time checks of skills/crypto-policy apply to it.

Owner, 2026-12-09, verbatim: "Volume 0 on moto between 9pm and 6am when building". Between 21:00 and 06:00 UK time
(Europe/London), a session that builds, installs or starts Foafnaut on the moto g06 sets its media volume to 0
first. Outside those hours it does not change the volume.

Owner, 2026-12-09, verbatim: "However a new priority: I need to prepare a portfolio of what it *can* do." The
portfolio (the intro linked from the new tab page, showcase pages on every platform, MathML, XForms, SVG, XSLT 4 and
a dashboard of our test results) comes before the Particle Rex speed work
(https://github.com/danbri/factoidal-core/issues/1561). Tracking: the portfolio issue linked from issue 1561.

Owner, 2026-12-09, answers: "Raise budget (Recommended)" to raising the Linux engine size budget by about
0.95 MB so the XForms page is in the showcase (https://github.com/danbri/factoidal-core/issues/1562); and "Low
default limit (Recommended)" for the shipped RDFC-1.0 canonicaliser, which did not stop on the W3C poison graph
(https://github.com/danbri/factoidal-core/issues/1565): a low default step limit, a refusal that names the limit,
and an option to raise it.

Owner, 2026-12-09, verbatim, on the portfolio: "these pages need to be a normal site on github Pages, so we can
review from other browsers easily too. Linked from our hub or part of it?"; "in general we shouldn't be
snapshotting docs from the foafnaut dev site and bundling in the app"; "except easter egg and polished design like
the foaflet faces animation". So the portfolio pages are files of `labs/demos/foafnaut/pages` on GitHub Pages
(`portfolio.html`, linked from the Hub index); the apps link them and do not hold copies. The engine copies of
commit cc79def5 are removed, so the XForms size budget raise above is not used.

Owner, 2026-12-09, verbatim, with three iPhone screenshots of the Gutenberg Alice e-text: "Please set ios and moto
settings pages up with a font size scale and a default bassd on this ^^^.  Also consider issue that pinch and stretch
for resizing is slow." Measured from the screenshots: today about 6 pt body text (110 characters per line); first
readable about 15 pt; comfortable about 17 to 18 pt (38 characters per line). Work and numbers:
https://github.com/danbri/factoidal-core/issues/1568 (text size scale, readable default, fast pinch zoom).

Owner, 2026-12-09, verbatim, on the portfolio order: "dont over push the rdf" and "Or brag re crypto - we are far
from reliable on security". So in the portfolio (https://github.com/danbri/factoidal-core/issues/1570) linked data
is at most one demo, there is no cryptography demo, and no page claims security, privacy protection or verified
cryptography.
Owner, the same day, verbatim: "Dont put numbers on the pages just show things working". Portfolio pages show no
scores, frame times or other measured figures; the measurements stay in the design record and the issue.

Owner, 2026-12-09, "WebCrypto: approved x3", to three proposals of the WebCrypto session
(https://github.com/danbri/factoidal-core/issues/1551): (1) raise the Linux engine size budget by about 2 MB
for libcrux ML-KEM and Vale AES-GCM; (2) raise the formal extern count of `LabHygiene.lean` from 38 to 45;
(3) no AES-GCM short-tag check built from two HACL* encryptions: those subtests stay expected failures.

Owner, 2026-12-09, verbatim: "yes you may, and in general have permission to do so for rest of today (Dec 9th
2026)", then "uk timezone:)". To 23:59 on 2026-12-09 UK time (Europe/London), the coordinator may check out a
reviewed commit of `main` in the phone build tree on the Mac, build it, install it on the iPhone and the moto g06,
and run measured runs, without asking each time. The review (commit id, the two diff lists) is still made and
shown in the report.

Owner, 2026-12-09: "1. size approved 2. yes", to: (1) the Linux engine size budget raise to 88,442,360 bytes made
by the WebDriver session (https://github.com/danbri/factoidal-core/issues/1547), and a session for the WebDriver
BiDi endpoint next; (2) WebDriver Send Keys to a file input may read local files, only in runs started with the
`--dangerously-` WebDriver option (a risk token in Lean, `skills/lean-risk-flags`).

Owner, 2026-12-09, verbatim: "We should finish test262 and get wpt for html and css into high 90s before
targeting specific socials. Oh also search engines." Order: Test262 complete on BubblePopJS, and WPT `html/` and
`css/` in the high 90s (share of Chrome's passing subtests), before work aimed at specific social sites. The
survey of YouTube and the Instagram, X and Facebook login pages only measures until then. Coordinator's reading,
not the owner's words: search engines (results pages of Google, Bing and DuckDuckGo) join the measured target
pages under the same rule. Owner, 2026-12-09, verbatim, on the three questions of
`docs/designissues/2026-12-09-video-and-social-sites.md` section 9: "1 each release 2 yes 3 whatever codecs
are mainstream conventional for this, ideally opensource but we are not zealots on this point". So the seven
live pages (YouTube watch, Instagram, X and Facebook login, Google, Bing and DuckDuckGo results) run on each
release in the live survey, information only; a session may load the search results pages; video codecs on
Linux are the mainstream ones for web video, open source preferred, not required (work after the order
above). Tracking: https://github.com/danbri/factoidal-core/issues/1600. State at the 02:05 UTC full run: `html/` 94.83%, `css/` 89.75% of Chrome's passes;
Test262 at 14:10 UTC: 49,148 pass (out of 53,795), 91.36%.

Owner, 2026-12-09 ~22:40 UTC, verbatim: "You are empowered to do useful work all night- do not block on bs
questions and busywork! Keep up the amazing progress". Coordinator's reading: for the night of 2026-12-09 to
2026-12-10 the permission for phone builds, installs and measured runs of reviewed `main` commits continues past
midnight (the review is still shown in the morning report; the Moto volume rule applies); the coordinator decides
ordinary engineering questions itself and records each such decision for the morning report.

### Cross-platform behaviour is written in Lean (owner, 2026-12-08)

Owner, 2026-12-08, verbatim: "Implement cross-platform in Lean except in very special cases eg where we
integrate with OS (pasting, virtual keyboards etc.)."

- Browser behaviour that is the same on every platform (forms, events, focus, editing, layout, menus,
  settings) is written once in Lean and used by every host. A host (Objective-C, Java, Rust, JavaScript)
  only passes facts to Lean and carries out OS operations that Lean asks for: the pasteboard, the virtual
  keyboard, the share sheet, sockets, files, the GPU and sound output.
- A behaviour that is written in a host language and is not an OS operation is a defect: it gets an issue
  and is moved to Lean.

### Release 0.42.0 tonight; limits may be raised (owner, 2026-12-08)

Owner, 2026-12-08, verbatim: "yes you have permission to raise all these limits tonight, as pragmatism
requires. Just report on it all at end of night ie. Weds breakfast uk time. DO NOT GET BLOCKED."

- For the night of 2026-12-08, the release manager may raise a size budget or a similar gate limit that
  blocks the release, with the measured value and the reason written beside it. Every raise is in the
  morning report.
- Report: Wednesday 2026-12-09, breakfast UK time.

### Settings: "Boring mode: on" first (owner, 2026-12-07)

Owner, 2026-12-07, verbatim: "First option in Settings should be: Boring mode: on. This will try to
replicate common/default browser experience especially webkit on ios, Tor/Firefox in deaktop."

- The first item of Settings is `Boring mode: on` (a state label with a colon, as the 2026-12-03
  rule says). It is on by default.
- With boring mode on, each behaviour that has a common convention follows it: on iOS the WebKit and
  Safari conventions (for example scroll physics, text size steps, the 980 CSS px layout width of a
  page with no viewport `meta` element, the long-press link menu); on the desktop the Firefox
  conventions, and Tor Browser's where they differ for privacy.
- Coordinator's reading, not the owner's words: boring mode is one Lean setting value that the
  decisions read; a behaviour of our own is used only when boring mode is off, or where no
  convention exists. Each convention that we copy names its source (Apple documentation, WebKit or
  Firefox source, Tor Browser design document).

### Remote debugging applies to the webview case too (owner, 2026-12-03)

Owner, 2026-12-03, verbatim: "Also consider looking at our implementation of remote debugging
technologies (the chrome devtools protocol or w3c headless thing) for the browser. It ought to be
applicable to webview usecases too."

- BubblePopView (the iPhone host today, an embedded view later) gets the same Lean protocol layer
  as the desktop browser (`L4Factoidal/WebDriver`: `Gate`, `Protocol`, `Page`, `BiDi`), not a
  second one. Stage 0 has no listener: scripted WebDriver actions from a file, and a record for
  each frame that `trace_to_perfetto.py` reads. Survey, gaps, stages and security rules:
  `docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md`; tracking
  https://github.com/danbri/factoidal-core/issues/1386 (BubblePopView: remote debugging and
  automation).
- Owner, 2026-12-03, verbatim, to the two decisions of that record (1. the route from the Mac to
  the phone: a USB forward to the phone's loopback, or a listener on a network address; 2. accept
  `Risk.webdriverEndpoint` for the iOS test app behind a launch argument): "2 dangerously
  webdriver, over wifi not need cable".
- So: the iOS test app gets a WebDriver endpoint behind a launch argument whose name starts with
  `-BubblePopDangerously`, and the Mac reaches it over Wi-Fi with no cable. `Gate` gets a network
  mode with its own risk token (`Risk.webdriverEndpointNetwork`); the loopback mode and its
  theorems stay.
- Coordinator's reading, not the owner's words: (a) the decision is for the iOS test app; the
  desktop browser and an app that embeds BubblePopView keep loopback only until the owner says
  otherwise. (b) The network mode binds one private address, never the wildcard address, and lets
  in one client address (the Mac's), with the secret, the `Host` check, the `Origin` refusal and
  the lock of the loopback mode. (c) HTTP over Wi-Fi sends the secret and the page's answers in
  clear text: a device on the same network that can read the traffic can control the page while
  the endpoint is on. Use it only on a network where each device is trusted. This is in the
  register of open risks; a change to TLS or signed requests is a later decision.

### Never report upstream (owner, 2026-11-25)

Owner, 2026-11-25, verbatim: "Nothing upstream. Sites are swamped with sloppy llm tickets. Never
report upstream." Said in answer to the question whether to report a defect found in a third-party
Rust crate (`saturating-time` 0.6.0, section 8 of
`docs/designissues/2026-11-25-foafnaut-tor-onion-routing.md`).

- Never open an issue, pull request, comment or mail on a project outside the owner's own
  repositories. A defect found in third-party code is recorded here (a design record, and an
  issue in an owner repository when it blocks work), with a local patch or workaround.
- Owner, same day, verbatim: "I am the upstream route." Report each third-party defect to the
  owner in the session report (crate or project, version, the defect, the evidence, the local
  workaround), and record it in a design record. The owner decides whether it goes further.
- This replaces "then it is reported to the Touchstone author" in the LWS entry above and the
  upstream bug-report route of the vendored `lean-mwe` skill: record the evidence locally.

### One owner per release (owner, 2026-10-28)

Owner, 2026-10-28, verbatim: "Ok you are release manager for 0.20.0" and
"Yes, re one owner". From the first build of a release commit until the
version is on npm, only the release manager named in the release issue
dispatches, cancels or re-runs builds in `danbri/factoidal-builds`, pushes
to its `main`, or runs `npm-publish.yml`; other sessions comment on the
release issue (first instance: https://github.com/danbri/factoidal/issues/1140).
Reason and cost: `skills/npm-release/SKILL.md` § One owner per release.

### Pipelines after XProc 3.1 (owner, 2026-10-28)

Owner, 2026-10-28, verbatim: "Merged
https://github.com/danbri/factoidal-core/pull/185 - do it!" and "Also we add a
lot more xml stuff soon". The five proposals of
`docs/designissues/2026-10-28-dataflow-and-xproc.md` are approved, in their
order: (1) an acyclic graph of stages with named, typed ports, (2) sequence
ports and for-each, (3) choose and try/catch, (4) a pipeline document, (5) an
XProc 3.1 subset read in Lean. Epic: https://github.com/danbri/factoidal/issues/1129;
stages https://github.com/danbri/factoidal/issues/1130 to
https://github.com/danbri/factoidal/issues/1134. More XML support (XPath 2.0
and later) widens stage 5.

### There are no users. Prefer the right structure to the compatible one

The issue-566 ruling above says "We have no users so rip it up where
it is crap." That is a GENERAL rule, not a hex-layer one. Owner
restatement, 2026-08-26, verbatim:

> "You speak like this is a huge codebase with many users. Thw honest
> truth is that I made it using my anthropic claude subscription
> overnight, and it has zero audience and users so far."

Blast radius, backwards compatibility and migration cost are not
arguments here. When a design is wrong, change the design; keep the
superseded artifact only as the record of why it changed. Cost of
getting this wrong: on 2026-08-26 the coordinator recommended the
conservative option for
[issue 609](https://github.com/danbri/factoidal/issues/609) item 3 —
adopt the divergence as a stated interpretation condition rather than
repair the dataset embedding — on blast-radius grounds that only apply
to a codebase with users. The owner overruled it: "The correct path is
(3.)".

### A stated shortfall is a failing test plus an open issue (owner, 2026-09-07)

Owner, verbatim, on a hub sentence saying a module header "states plainly" that
PRECIS is not implemented:

> "If you're talking about prose in comments, that is better than nothing, but
> it is close to nothing. You must use failing tests, annotated to show the
> expected failure, and an associated open github issue to track the
> shortfall."

Rule: any "not implemented", "not yet", "deliberately does not", "out of
scope for now" or "known gap" in code, README, design record or hub post
carries (1) an OPEN GitHub issue (full URL in the text), and (2) a test that
FAILS today, marked as an expected failure naming that issue, whose harness
turns the suite RED when the case unexpectedly passes, so the flip to a real
assertion and the issue closure cannot be forgotten. Prose alone is not a
record of a shortfall. First instance: PRECIS for XMPP JIDs,
<https://github.com/danbri/factoidal/issues/676>, with the `xfail` cases in `npm/factoidal/test/xmpp.test.mjs`.
Conventions per test kind: `skills/test-suites/SKILL.md` § Expected failures.

### Defective W3C test data is not our failure (owner, 2026-10-21)

> "Dont list bad tests as our failing"

A test with defective upstream data is reported apart, after the total, as
"K excluded (defective test data)", with an open issue that gives the
evidence. It is not in pass, fail or the total, and it is not an expected
failure. The run still fails if the case passes. An engine shortfall is never
put in this category. Rules: `skills/test-suites/SKILL.md` § Defective test
data. First case: CSVW validation test308,
https://github.com/danbri/factoidal/issues/700.

### Test failures and scores: Lean 4 only (owner, 2026-10-21)

> "No focus on lean4 here. F* out of scope"

Said in reply to a report that put an F\* RDF 1.2 Semantics failure beside
the Lean scores. Read it as: when you report or work on test failures and
scores, report the Lean 4 engine only, and do not open F\* failures as work.
It does not decide the general F\* direction, which the owner left open on
2026-10-21 ("I don't need to decide now").

### LWS: Touchstone is the conformance target (owner, 2026-10-21)

> "ok work with touchstone to make our stuff State of the Art compliant!!!"

Touchstone (https://github.com/ebremer/touchstone, the LWS conformance
harness of another implementer, 221 tests, results for six servers at
https://ebremer.com/lws/conformance) is the external measure for LWS. Our own
tests (`tests/lws/*.mjs`, the `#guard`s) check our reading of the draft;
Touchstone checks it against another reading. Target: `tools/lws-touchstone.sh`
exits 0 in both configurations (open and authorization on), with 0 failed and
no test inapplicable for a feature we could implement, which is the level of
the best servers on that page (lws-drupal: 210 passed, 0 failed, 11
inapplicable). A test is called defective only with the spec text quoted, and
then it is recorded locally (see "Never report upstream" below), not worked around. First run,
2026-10-21: 0 tests ran (https://github.com/danbri/factoidal/issues/911).
Features to add: https://github.com/danbri/factoidal/issues/890 (notifications),
https://github.com/danbri/factoidal/issues/912 (type index and search),
https://github.com/danbri/factoidal/issues/913 (access grants),
https://github.com/danbri/factoidal/issues/914 (moving resources).

### LWS extras: Merkle, encryption at rest, confidential computing, search results (owner, 2026-10-21)

> "1. After, yes. As an optional, probably default off until we settle on
> stronger motivating usecase but good to have the fundamentals there and I
> believe we have Merkel in the codebase somewhere already.
> 2. Yes env var please. Again off by default but good to show we can.
> 3. Research note for now.
> Also what do we think a Content-Locatioon results resource looks like? Can
> we draft an anticipatory impl flagged as likely unstable?"

- Merkle trees (https://github.com/danbri/factoidal/issues/919): after
  access grants (https://github.com/danbri/factoidal/issues/913) land. An
  option, off by default. Build on `L4Factoidal/Storage/BlockMerkle.lean`
  (hash as a parameter; pure Lean SHA-256 as the specification instance).
- Encryption at rest of the LWS storage: key from an environment variable,
  off by default. Crypto per `skills/crypto-policy`. Owner, 2026-10-28,
  verbatim: "For our lws encourage attention to encryption at rest also".
  Rule: it stays off by default; every server that keeps a storage in a
  directory (`lws-serve`, `solid-serve`, `webdav-serve` local mounts) says
  at start, on standard error after the experimental code notice, whether
  the storage is sealed (with the key id) or written in clear text, and how
  to make a key (`factoidal lws-keygen`). The engine words the notice
  (`LWS/DirLock.lean`, `atRestNotice`). Docs: the hub servers page and the
  npm README, section "Encryption at rest". No re-key or seal-in-place yet:
  https://github.com/danbri/factoidal/issues/1136 (expected failure in
  `tests/lws/encryption.mjs`).
- Confidential computing (SEV-SNP, TDX, Nitro, SGX, TPM measured boot): a
  research note only.
- Type search `Content-Location` results resource: an anticipatory
  implementation, off by default and marked unstable in code, docs and the
  storage description, because lws10-index defines no such resource and only
  says a server that exposes one "MUST subject it to the same authorization
  filtering on every access and MUST prevent its reuse across clients".

### Order after LWS storage stage 2 (owner, 2026-10-22)

> "Approved. Do auth server (as a component other servers might use too).
> Then LWS client. Then also the XMPP-related work items in the conversation
> quoted here"

1. Finish LWS storage on disk stage 2 (https://github.com/danbri/factoidal/issues/918).
2. An authorization server as a component that other servers can use, not
   only `lws-serve` (https://github.com/danbri/factoidal/issues/916).
3. An LWS client (https://github.com/danbri/factoidal/issues/917).
4. The three items from the glitchcan-minigam foafos report of 2026-10-21
   (`magpie/miniapps/lws/README.md` there): CORS headers in the LWS HTTP
   binding; XMPP over WebSocket (RFC 7395) in `l4xmpp-serve`; LWS
   notifications sent as XMPP messages. Issues are linked from
   https://github.com/danbri/factoidal/issues/901.

### Loops yes, new partial def no (owner, 2026-10-23)

> "Re partial def, I don't want more non-proofy code but loops aren't
> inherently evil. Sometimes we have chosen a looping construct to avoid eg a
> fueled deep recursion blowing up memory use unpredictably, rather than a
> fixed usage making streaming processors more feasible."

- No new `partial def` (`tools/lean-hygiene-audit.py`; the baseline does not
  go up).
- An `IO` loop that ends on an outside event (a worker's stop flag, a value
  from another thread, a socket) is a `repeat`/`while` loop in `do` notation,
  with a comment that names the event. `repeat` runs on Lean core's own loop,
  so it proves nothing about termination; it keeps the code out of new opaque
  declarations and in one frame.
- Work over input-proportional data is a loop or a tail call with fixed
  memory, total, with theorems where a property is claimed.
- Cost of not having this rule: on 2026-10-23 two such loops in
  `Harness/WorkerPool.lean` were written as `partial def`, the count went to
  165 against the baseline 163, and "Verify Lean 4 corpus" on main was red for
  about a day (https://github.com/danbri/factoidal/issues/965).

### Ill-formed BCP 47 language tags (owner, 2026-10-24)

Owner, 2026-10-24, verbatim answer "B." to the question on
https://github.com/danbri/factoidal/issues/1004 and
https://github.com/danbri/factoidal/issues/1005, where option (b) was: "Jena
style: the readers keep the triple and warn, and the writers write the tag
unchanged."

Specifications: RDF 1.2 Concepts §3.4 says a language tag MUST be well-formed
per BCP 47 §2.2.9; RDF 1.2 N-Triples §6.4 leaves "Error detection, reporting,
and recovery" to implementors; the RDF-star WG thread of July 2025
(https://lists.w3.org/Archives/Public/public-rdf-star-wg/2025Jul/0005.html)
lists the options; Apache Jena keeps the triple and warns.

Rule, in Lean, on every surface:

- A reader that meets a language tag which its concrete-syntax grammar reads
  (LANGTAG [144s] of RDF 1.1, LANG_DIR of RDF 1.2) and which is not
  well-formed per BCP 47 §2.2.9 keeps the triple and gives a warning that names
  the tag and its position (class `ill-formed-language-tag`): the `warnings`
  member of the `datasetOpen`, `parseToDatasetJson` and `parseDocument`
  envelopes, `Dataset.warnings` in npm, standard error in the CLI.
- Every writer writes the tag unchanged (after its case normalisation) and
  does not refuse it.
- One predicate: `RDF.isWellFormedLangTag` (`RDF/LangTag.lean`). The positions
  come from `Syntax/LangTagWarnings.lean`.
- Exception, decided by the W3C suite: the RDF 1.2 N-Triples negative syntax
  test `ntriples-langdir-bad-4` (`"Hello"@cantbethislong`) requires the RDF 1.2
  readers to refuse a subtag of more than 8 characters. That case stays a
  syntax error in RDF 1.2 mode, and an RDF 1.2 writer refuses to write it
  (`langTagWritable`), because no RDF 1.2 reader reads the text. In RDF 1.1
  mode it is read with a warning and written.

## Reading owner steers: prioritization is not prohibition

The owner usually steers this project from a phone, between other
obligations, against a fast stream of agent output — with no good
tooling for bookmarking, tagging, or cross-referencing what scrolled
past. Instructions given under those conditions are prioritizations
made on a partial view, and the owner has said plainly that they are
sometimes inaccurate or flawed — most likely for protocol-shaped work,
which is harder to test casually than format-shaped work (a format
test is files-in/triples-out; a protocol test needs simulated or live
endpoints, so a quick scope judgment about it is easier to get wrong).

Rules that follow:

1. **"X deprioritized" is an ordering decision, never a scope
   prohibition.** Do not let a steer calcify into "out of scope by
   owner directive" through document inheritance. (It happened: a
   2026-07-11 "protocols deprioritized" was inherited three documents
   deep into "owner-excluded" labels on specific CSVW tests. The owner
   never made that call; see the 2026-07-15 correction in the CSVW
   triage ledger. The owner's own account of what that steer meant,
   given 2026-08-22, verbatim: "Protocols were not deprioritised but
   we needed basic sparql first - and early f\* was glacially slow at
   points where io bridged the non f\* universe." Note that BOTH the
   original label and the earlier gloss recorded here were wrong: it
   was a sequencing constraint plus a performance problem at the I/O
   boundary, not a judgement about protocol work.)
2. **Quote steers with date and original wording** when writing them
   into ledgers or design docs. Paraphrase drifts; drift compounds.
3. **Never invent a rationale and attribute it to the owner.** State
   who decided a thing, or label it a Claude-inferred default. In this
   repo `git blame` CANNOT settle provenance — every commit carries
   the owner's git identity by iron rule #13 — so provenance survives
   only if the prose carries it. (It happened: 2026-08-22, a
   Claude-authored skill bullet said the Lean tree's plain evaluator
   split was "absolute — never port performance machinery here",
   placed under an "owner priority" heading it was never given. It
   hardened into "must stay that way" in a design doc, then into a
   chat claim that the owner considered indexed joins destructive.
   Owner: "BS, I never said this." Cost: a real design question —
   should the Lean tree get indexed joins and a refinement proof? —
   was recorded as closed for a day. Corrected in
   `skills/factoidal-lean-basics` with a standing provenance note.)
4. **Load-bearing implications get surfaced, not inferred.** Before
   recording "owner excluded N tests" or dropping a suite from a
   goal, put the implication back to the owner as one short question.
   A sentence of friction now beats a fabricated decision that future
   sessions will read as settled.
5. **Write for phone-triage.** The owner's instruction quality is a
   function of our output quality: lead with the result or the
   decision needed, keep it short, no pseudo-private jargon (glossary
   rule), scores always labelled. A wall of codenames upstream
   becomes a flawed instruction downstream.
6. **Use a small, stable emoji palette as visual anchors** (owner
   request, 2026-07-15): colored emoji render as scannable texture on
   a phone, letting the owner navigate giant scrolling blocks at
   flick-speed. Fixed meanings, applied sparingly (one marker per
   line that matters, never decoration): ✅ landed/gates green ·
   ❌ regression/gate failure · 🔴 blocker needing action ·
   🟡 in flight · 📊 score line · 🧭 decision needed from owner ·
   ⚠️ risk/caveat · 🧹 cleanup/hygiene. Owner messages may use emoji
   as markers too — treat them as tagging, not tone. Full register
   rules: `skills/markdown-style/SKILL.md`.
7. **Work tracking lives in GitHub issues, not session state** (owner
   correction, 2026-08-11, verbatim: "This is unacceptably shit for
   ios app users - you spew thousands of lines of blabber at us with
   no tooling to organize it. Use github properly."). Session-local
   task lists are invisible on mobile and die with the container.
   Every workstream gets a real issue; the one-page index is
   **#404 Active work tracker** (update it at every harvest cycle —
   staleness there is a bug). Status reports LINK issues instead of
   restating their content.
8. **Old steers decay — re-verify before acting on one.** "Protocols
   deprioritized" predated SPARQL Protocol reaching 56 pass, 0 fail
   (34 protocol + 19 graph-store + 3 service-description, both trees);
   citing a steer against a tree that has since moved is acting on
   stale data.

## Agent Work Strategy

Use subagents aggressively for parallelism — independent work
(verification + compile + test) runs concurrently. Top-level Claude
coordinates and never blocks the main loop. Use `run_in_background:
true` for long-running ops.

**Per anti-pattern #23/#24:** scope every subagent to a single
commit-sized goal; ship code sketches, not "figure it out". When
dispatching against the COTTAS backend or evaluator, the agent prompt
MUST forbid additions to `experimental_ocaml_glue/` other than the
rule-#11 acceptable forms.

**Every agent pushes its work off the machine after each step that passes**
(owner, 2026-11-01, verbatim: "I prefer main but any beanch is better than no
effing backup"): commit and push to `wip/<issue>-<topic>`, land on `main` by
PR when the gates pass. A brief never says "do not push"; it says "do not
merge". **No Lean build artifacts on the owner's laptop** (owner, same day:
"Don’t fill laptop with lean build artifacts!"): run Lean and wasm builds in
cloud sessions or `danbri/factoidal-builds`, and remove a worktree's
`formal/lean4/.lake` and `.wasm-work` once its commits are pushed. Cost: on
2026-10-29 two agents briefed "not pushed" stopped at the usage limit with
all work uncommitted and lost it; worktree build caches filled the laptop
(more than 200 GB). Rule 3 of `skills/subagent-prompting/SKILL.md`.

**Isolated Linux cloud proof checks (2026-12-14):** before sending a speculative
proof repair through hosted CI, use the exact `formal/lean4/lean-toolchain`
compiler in the isolated cloud checkout and compile the failing module. Verify
the official release checksum and `lean --version`; keep the explicit
`formal/lean4` working directory, timeout, memory cap and 4 GiB free-disk floor.
With Lean 4.33.1, the default 1 GiB per-thread stack reservation can make a
4 GiB virtual-memory cap fail at startup with `failed to create thread`.
Set `LEAN_STACK_SIZE_KB=65536` while retaining that cap. This controls later
threads; it does not resize the libuv thread created before shell options
are applied. `LEAN_NUM_THREADS=2` limits ordinary active Lake workers, not
all runtime threads; direct `lean` probes additionally use `-j2` because the
compiler frontend otherwise chooses hardware concurrency. A
focused command, with the pinned compiler on PATH and `formal/lean4` as cwd:
`ulimit -v 4194304`, then
`timeout 600 env LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=65536 lake build L4Factoidal.Math.Diff`.
The cap is per process, so serialize focused builds and reuse the same-toolchain
Lake cache. Record the tested source and actual axiom/compiler output. These
checks do not replace the exact-head hosted merge gates.

For several targets, also constrain each compiler subprocess. Lake 5 accepts
`--file <external-config.lean>`: copy the current lakefile outside the checkout,
change only `package l4factoidal` to a `where` block with
`weakLeanArgs := #["-j2", "-s65536"]`, and run Lake from `formal/lean4` with that
config. The package directory, compiler prefix and sources stay unchanged;
`weakLeanArgs` resource flags do not change the semantic build trace. Preserve
the cap and environment settings above. Do not alter compiler options affecting
proofs, optimisations, trust or gate outcomes to make a failing check pass.

For deeper kernel checks, the verified bounded profile is one worker with a
128 MiB thread stack: set the external config's
`weakLeanArgs := #["-j1", "-s131072"]` and the parent environment to
`LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=131072`, retaining the same 4 GiB
virtual-memory cap. The unchanged `JS.Str.decodeUnits_charUnits` failed with
`(kernel) deep recursion detected` under both two-worker and one-worker
64 MiB profiles despite its scoped `maxRecDepth 20000`; changing only the
one-worker stack to 128 MiB passed. The pinned kernel maps physical stack
exhaustion and recursion-counter exhaustion to that same diagnostic. This is
a compiler resource adjustment, not a reason to change a proof or recursion
limit. The TextClusters dependency build uses this profile in topological
batches of eight modules, with a 180-second timeout per batch and a recorded
command, source/log evidence and exit status. Keep focused builds serial and
the free-disk floor unchanged. Native stack-regression runs still use their
separate 512 KiB process stack; the compiler stack does not establish runtime
stack safety. Probe evidence and the unchanged source hash are recorded in
[the dated repair note](docs/20261214-ethereum-shared-recursion-repair.md#deeper-kernel-checks-under-the-same-memory-cap).

**Large browser module builds (2026-12-15):** the 128 MiB compiler-stack
profile is not universal. At source `7594d443`, the validated external
`weakLeanArgs` configurations select these exact modules:

| Compiler target | Arguments | Elaboration |
| --- | --- | --- |
| `L4Factoidal.JS.Interp` | `-j1 -s16384 -DElab.async=false` | Synchronous |
| `L4Factoidal.WebCodecs.Gamut` | `-j1 -s16384` | Default |
| `L4Factoidal.WasmVM.Hosts.Page` | `-j1 -s16384` | Default |
| Other dependency modules | `-j1 -s131072` | Default |

Keep Lake at `LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=16384`, with
`LEAN_MAIN_USE_THREAD` unset. Keep the toolchain, kernel checking, proof
limits, optimisations, allocator policy, budgets, **4 GiB per-process
address-space cap** and **4 GiB free-disk floor** unchanged. Validate the
source-header closure and source/configuration hashes; prebuild one module
at a time in topological order from explicit `formal/lean4` cwd. Bound each
target to 600 seconds and set an aggregate deadline before starting. Stop
on the first failure with its real exit status; no automatic retries.
Record compiler arguments, logs and output hashes, then replay the original
build command. Do not set synchronous elaboration globally. Its same-kernel
path, positive/negative controls, completed local results and still-running
hosted diagnostic are recorded in
[the browser build resource profile](docs/20261215-browser-build-resource-profile.md).
These checks do not replace the required exact-head hosted gates.

**Owner, 2026-12-07, verbatim: "Lean caching should allow lower weight worktrees but minor edits
could also share a worktree if it has a single dedicated coordinator subagent."** So: a new
worktree starts from the Lean build cache of a built tree of the same toolchain (copy
`formal/lean4/.lake` and `labs/demos/foafnaut/.build`, then an incremental build), not from a cold
build; and small edits go to one shared worktree that one coordinator subagent owns, which takes
the edits in turn and lands them. The count below is then a disk rule, not a limit on parallel work.

**Check `df -h /` before dispatching a worktree agent, cap concurrency at
three, and remove each worktree in the same turn you land its commit.**
Each worktree holds a 1.5-2.8 GB copy of the Lean build cache; seven live
at once filled the disk on 2026-09-03 and every tool call failed, including
the one that would have diagnosed it. Before deleting a worktree, check it
for unlanded commits (`git -C <path> log --oneline origin/main..HEAD`)
— that sweep rescued a 301-line design document written twelve days
earlier. Also check it for uncommitted files (`git -C <path> status --short`):
on 2026-12-07 a subagent ended while it waited for a build, with 14 files
of edits not committed; the coordinator checked only commits and started
`git worktree remove --force`, which was stopped before it reached that
worktree. Commit such edits to a `wip/` branch and push before removal. Full recovery procedure: hazard #36 in
`skills/workflow-gotchas-debugging`.

**Worktree agents start with `tools/ensure-test-env.sh`** — worktrees
inherit zero test submodules, and absent fixtures produce lying 0/0
scores and phantom ENOENT failures (hazard #15,
`skills/workflow-gotchas-debugging`). Never trust a suite number from
a checkout where that script exits 1. **Exception:** when a worktree's
`third_party/testing` entries are symlinks into the main checkout, never
run that script or any `git submodule` command there: git follows the
symlink and rewrites the main checkout's submodule `core.worktree`
(2026-10-12: 21 submodules pointed at a removed worktree and every `git
status` in the main checkout failed; hazard #40).

## Anti-patterns (one-line summaries)

Full text + war stories: [`docs/claude-rules/anti-patterns.md`](docs/claude-rules/anti-patterns.md).
Commit messages and inline comments reference these by number ("per
rule #17").

1. Writing OCaml parsers instead of F\* parsers.
2. Dismissing rdf-mt tests as "needing an inference engine."
3. Reporting misleading test scores (unlabelled numerators/denominators).
4. Building parallel OCaml toolkits instead of extending the F\* spec.
5. Symlinks/hacks for version mismatches (esp. z3) — fix the env.
6. Promoted-type blindness: handle `ER_Num`/`ER_Dec`/`ER_Dbl`/`ER_Bool`
   alongside `ER_Term(T_Literal _)` everywhere.
7. Parser/evaluator AST mismatch: grep `SPARQL11_Parser.ml` first.
8. `parse_to_scaled` before `parse_double_to_scaled` — try double-aware
   first; E-notation gets mis-parsed otherwise.
9. Recursive string-function base cases kill metadata — handle the
   single-element case explicitly to preserve lang tags + datatypes.
10. OCaml `Str` regex operates on bytes, not codepoints; unmatched
    group back-refs raise `Not_found`.
11. `build-ocaml.sh compile` does NOT apply `ocaml-patches.sh`. Use
    `extract` after a fresh extraction.
12. `(*` inside F\* comments silently swallows the file. Use `//`.
13. Never edit extracted `.ml` files in `ocaml-output/` directly —
    fix the `.fst` or add a patch.
14. Never `|| true` to swallow shell failures — capture exit code
    explicitly (`CMD_RC=0; cmd || CMD_RC=$?`).
15. Never sneak semantic logic into `ocaml-patches.sh` or `w3c_runner.ml`.
16. Never truncate command output with `tail -N` / `head -N` — use `tee`.
17. Never let ad-hoc parse / SPARQL runs hang — cap at 10 min
    (`timeout 600`). Kill and shrink input on cap trips.
18. Dump in-flight plan to `.claude-worklog.md` at checkpoints.
19. Long-running processes log to `.claude-runs/` with hard wall-clock cap.
20. Never burn clock foregrounding long parses/full builds — background them.
21. Never stall on parallel work in flight; pick the next item.
22. Subagent stall is a checkpoint, not a loss — check `git status`/log.
23. One subagent = one commit = one deliverable.
24. Subagent prompts ship code sketches + file:line + signatures.
25. Never write cryptic score strings. "972/59" without labels is
    banned — write "972 pass, 59 fail (out of 1031)".
26. **Three language bans** in prose AND code comments (owner
    correction, 2026-08-23). Rewrite table:
    `skills/markdown-style/SKILL.md`.
    (a) **Sycophantic adjectives**: `honest`, `genuine`, `important`,
    `critical`, `big-picture`, `headline`, `key insight`, `key
    finding`.
    (b) **Aphorisms** — a short balanced sentence written to sound
    like a maxim. Banned examples from this repo: "A vacuous truth is
    not an entailment", "a cap that hides which test it costs is a
    silent cap", "Withholding is sound; manufacturing emptiness is
    not". Write the rule as a rule. Also banned: "not X, but Y"
    contrast pairs, and telling the reader which of your points
    matters ("worth noting", "the point is", "this matters
    because"). These are named patterns in the published catalogue of
    Claude writing tics.
    (c) **Metaphor in any statement of a SEMANTIC RULE.** "A spelling
    difference is not a value difference" was metaphor AND factually
    wrong — `"colour"` and `"color"` ARE different `xsd:string`
    values. The actual rule is about whether a datatype's LEXICAL
    MAPPING is injective. Use the specification's own term from
    [`docs/w3c-glossary.md`](docs/w3c-glossary.md); if the term is
    missing, add it there first.
27. Landing an old-branch agent commit onto a much newer tip silently
    drops `build-ocaml.sh` module-list entries (auto-merge) and
    consumer `.ml` changes — the build exits 0 but the feature isn't
    built. Verify the module list + force ancestor-safe consumer files;
    prefer a dedicated landing agent. Full text: hazard #11 in
    `skills/workflow-gotchas-debugging/SKILL.md`.
28. An audit that finds nothing is evidence about the AUDIT's reach
    before it is evidence about the code. State the method next to the
    result, and pick one that can see the failure you are looking for.
    (2026-08-23: a squashed-module-name audit of the Lean port gap
    reported "no other false negative"; four modules, 1,298 F* lines,
    were already covered — the method cannot see a consolidation or a
    substantive rename, and its silence about exactly those was read as
    coverage. The reported figure was 120 of 220; the real one was 125.
    Full text: hazard #28 in `skills/workflow-gotchas-debugging`.)
29. A theorem whose hypothesis restates its conclusion type-checks
    and proves nothing. Before claiming a theorem discharges an
    obligation, unfold the conclusion and check no premise contains it;
    a proof body of `exact h` is the tell. Delete such a theorem, never
    weaken it -- it makes commit messages and design docs claim the
    obligation is met. (2026-08-23, `Cottas.PresenceWriter`: a
    `buildPresence_correct` under the heading "the producer-side
    obligation, closed" took `BuiltCorrectly` with re-indexed bounds as
    a hypothesis. Full text: hazard #29 in
    `skills/workflow-gotchas-debugging`.)
30. A measurement tool must derive its inputs from the repository on
    every run. A cached file list reports the cache, not the tree, and
    says nothing about being old. (2026-08-23:
    `tools/lean-port-gap.py` read its Lean module list from the
    session scratchpad and reported a module as not covered minutes
    after its Lean file landed; the same cache would have made the
    tool crash on a fresh container. Fail loudly on an empty walk, and
    write generated reports to a temp path. Full text: hazard #30 in
    `skills/workflow-gotchas-debugging`.)
31. Coverage is an explicit decision, never a name resemblance. A
    matching last name component is a suggestion to audit, not a
    result; and a lookup table whose misses fall through to a
    heuristic cannot report its own breakage. (2026-08-23: adding
    `HDT/Store.lean` made `SPARQL11.Store` — 1,452 lines, unported —
    vanish from the Lean port gap's not-covered list, because both end
    in `Store`. The audit found seven such false positives and two
    aliases pointing at a Lean module that does not exist, hidden
    because the leaf rule matched something else. The reported count
    had been over by five. A count that moves without a cause is a bug
    report: chase it before writing the number down. Full text: hazard
    #31 in `skills/workflow-gotchas-debugging`.)
32. A hub post's live cells run against the js/npm bundle, not the
    native binary. A docs landing that adds cells calling a new F\*
    feature is NOT docs-only — rebuild the bundle (the js build
    incrementally SKIPS npm-entry; force it) and gate on `node --test
    tests/hub/postNN` AND the headless-browser sweep
    `tests/web-demos/hub_browser_all.sh` — the node harness binds
    `fn` to the node package, so it cannot see browser-surface gaps
    (missing hub.njk wrappers, Turtle-vs-N-Quads calling-convention
    mismatches: two owner-reported live breakages, 2026-08-07/08).
    Full text: hazards #12 and #22 in the same skill.
33. A `.ml` under `ocaml-output/` captured between `fstar.exe --codegen
    OCaml` and `./ocaml-patches.sh` compiles and is missing every glue
    realisation. Three Lean-titled commits swept such files into git on
    2026-08-24; the shipping linux binary was rebuilt from them and lost
    the COTTAS on-disk companion chain, the SPARQL extension-function
    registry, the Parquet footer glue and the SHACL `sh:sparql` marker
    for two days, with `git status` clean and every suite green. Commit
    `.ml` only after a COMPLETE `extract`, stage it by explicit path,
    and never let a commit carry files its subject does not name. Full
    text: hazard #34 in `skills/workflow-gotchas-debugging`.
34. A routing change that moves query shapes from the reference evaluator
    to a backend runner must be gated by a query only the reference
    semantics decide (EXISTS/NOT EXISTS, MINUS, OPTIONAL+FILTER,
    sub-SELECT) on the path that changed. (2026-09-02: the WASM/CLI query
    op was routed through the physical-plan runners without
    `env.dataset`; FILTER NOT EXISTS answered zero rows for a day while
    `lake build`, native-smoke, the hub suite and CI were all green, none
    of which ran an EXISTS query through that path. Found by
    `tools/w3c-persisted-census.sh`. Full text: hazard #35 in
    `skills/workflow-gotchas-debugging`.)
    The same applies to a feature added to the reference evaluator: every
    path that bypasses it must refuse the feature until it implements it.
    (2026-10-12: `text:query` landed on `claude/core-split` while the SBM11
    id path, the qlvr reader, the planner and the COUNT fast path landed on
    `main`; three of the four would have answered `text:query` patterns
    from stored triples with all gates green. Hazard #41.)
35. A theorem file that no build root imports is never type-checked, and a
    record that calls its theorems proved has no build behind it. Run
    `python3 tools/lean-unbuilt-modules.py --gate` (exit 0) before writing
    "proved". (2026-10-13: `Storage.Sbm11.ParallelScanTheorems`, reported
    as proved for issue 799 stage 1, had never been built; two OWL and RDF
    theorem files from 2026-09-07 were in the same state. All three build;
    they are now imported from a root.)
36. A purity lint that scans only the server hosts says nothing about the
    rest of the JS. RDF, SPARQL, datatype and IRI decisions in any npm or
    hub `.mjs`/`.js` file are iron-rule-7 violations. (2026-10-21 audit:
    `tools/host-purity-lint.sh` passed 10 of 10 while `rdfjs.mjs` carried
    its own N-Quads parser and writer, `fn.js` its own isomorphism check,
    and `bin/ext.mjs` chose `xsd:integer` for `1e21`; each gave a wrong
    answer. Owner, verbatim: "The ja leak fix is p0 yop urgent. Get that
    shit into lean 4 and proven asap. We can't undermine whole project this
    way!" Fix and lint extension:
    https://github.com/danbri/factoidal/issues/894.)

37. A set-valued specification object (an RDF graph or dataset) needs an
    enforced invariant at every producer and a test of observable
    cardinality (count, `COUNT(*)`, serializer line count); membership
    theorems give the same answer for `[t]` and `[t, t]`. (2026-09-08: a
    Codex brief said to keep "the graph list's order and duplicate triples"
    on parse; npm review finding R02, 2026-10-21, found count 2 and
    `COUNT(*)` 2 for `<urn:s> <urn:p> "x", "x" .`; published in npm 0.11.0
    and 0.12.0. Fixed by PR 26 and the `CertifiedDataset` handle store.
    Full text: hazard #46 in `skills/workflow-gotchas-debugging`.)

## Skills (operational details, on-demand)

Skill files live at `skills/<name>/SKILL.md` in the
[agentskills.io](https://agentskills.io) format — a vendor-neutral
spec adopted by ~30 agent products (Claude Code, Cursor, Codex,
Gemini CLI, Goose, Copilot, OpenHands, Roo, …). `skills/` is the
single source of truth; `.claude/skills/` contains per-skill symlinks
so Claude Code discovers them natively (frontmatter preloaded at
session start). Other harnesses: point your skill discovery at
`skills/` or add your own symlink dir — do not fork the content.
Read the linked file the first time you touch that topic in a
session.

- [`session-economy`](skills/session-economy/SKILL.md) — fresh-session
  bootstrap contract, token prudence, subagent model/effort selection,
  and how to pick the next piece of work. **Read first in autonomous
  sessions.**
- [`session-cost-accounting`](skills/session-cost-accounting/SKILL.md)
  — measure a session's real cost incl. subagent children
  (`tools/session-cost.sh`, agentsview recipe + traps).
- [`skos-integrity`](skills/skos-integrity/SKILL.md) — check a SKOS
  vocabulary against the SKOS Reference integrity conditions using
  the SHACL validator, SPARQL property paths, and OWL-RL closure;
  ships shapes, queries, SKOS OWL axioms, and a valid/broken sample
  vocabulary pair.
- [`session-restore`](skills/session-restore/SKILL.md) — restore a
  fresh/recycled VM to working state in minutes: cache-branch
  inventory (toolchain-cache, checked-cache), what the hook restores
  automatically, skill-symlink regeneration, and the never-again
  rules from the 90-minutes-of-compiles incident.
- [`factoidal-lean-basics`](skills/factoidal-lean-basics/SKILL.md)
  — the Lean 4 side (formal/lean4/, L4Factoidal,
  https://github.com/danbri/factoidal/issues/466): toolchain,
  build/demo/test, the no-sorry/no-axiom policy + audit, the purity
  doctrine replacing `assume val`, lean-lsp-mcp + lemma search, and
  the paid-for Lean pitfalls.
- [`blockengine`](skills/blockengine/SKILL.md) — design, implement, and
  review the Lean-generated RDF block engine: landed Cottas/SPARQL reuse,
  term and graph IDs, block denotation, physical plans, PushIR, bitmap
  indexes, PostgreSQL/TiKV adapters, and refinement gates.
- [`lws-solid`](skills/lws-solid/SKILL.md) — the W3C Linked Web Storage
  Protocol 1.0 core and the Solid Protocol (server and client): the Lean
  modules, the wasm ABI the Node hosts call, `factoidal lws-serve` /
  `solid-serve` / `solid-client`, the three host test suites, the three
  community interop scripts with what makes each exit 2, the conformance
  ledger, and the authentication boundary.
- [`shardborough-storage`](skills/shardborough-storage/SKILL.md) — operate
  the Lean persisted store: pack → activate → query the collection root →
  update through the delta log → compact, the `l4block-*` CLI table, what a
  generation directory contains, the corpus ladder and census tools, and
  the rules for changing a format (encoder admission equals decoder
  admission; byte change means new wire version).
- [`qlvr`](skills/qlvr/SKILL.md) — Factoidal/qlvr, a QLever index read
  from Lean: rebuild the pinned QLever instance and its query oracle, the
  byte-level format record, the Python format probe, and the loop rule for
  the decoders (https://github.com/danbri/factoidal/issues/778).
- [`foafnaut`](skills/foafnaut/SKILL.md) — contribute to Foafnaut, the web
  browser with its own engine: code map, build, test, run and measure, the
  shared-machine rules, traps with their cost, how to land. Handoff:
  `docs/designissues/2026-11-09-foafnaut-handoff.md`.
- [`foafnaut-native-desktop`](skills/foafnaut-native-desktop/SKILL.md) —
  find the Deno-free desktop package built by cloud CI and run the Linux
  x86-64 binary on an Apple Silicon Mac with Docker or Podman.
- [`foafnaut-typescript-port`](skills/foafnaut-typescript-port/SKILL.md) —
  trace historical Deno cases into Lean and record their acceptance evidence.
- [`foafnaut-native-build-evidence`](skills/foafnaut-native-build-evidence/SKILL.md) —
  diagnose renderer, package and installed-probe results by exact source.
- [`foafnaut-ios`](skills/foafnaut-ios/SKILL.md) — set up Xcode Simulator,
  build the iOS UIKit probe, inspect generated engine C for Apple targets,
  and continue BubblePopView work without moving browser decisions into UIKit.
- [`foafnaut-android`](skills/foafnaut-android/SKILL.md) — build the Foafnaut engine for Android
  with the NDK and the iOS flag function, the JNI host over the shared view host, the APK with
  no Gradle; what has run in a Linux container and what has not.
- [`code-zones`](skills/code-zones/SKILL.md) — tag source files, inspect the dependency matrix and
  module crossings, and propose cross-zone theorems.
- [`theorem-pipeline`](skills/theorem-pipeline/SKILL.md) — the standing theorem list: statement first,
  an issue per item, engine-work checks, theorem names and axiom reports.
- [`capability-planner`](skills/capability-planner/SKILL.md) — the
  capability-aware, cost-based planner across SPARQL, SQL, REST, MCP,
  WebMCP, files, LLMs and Shardborough: the six questions, capabilities with
  access patterns and costs, structural and runtime planners, probing as
  costed work, Lean semantics (https://github.com/danbri/factoidal/issues/800).
- [`lean-proof`](third_party/skills/leanprover-skills/lean-proof/SKILL.md)
  and [`lean-mwe`](third_party/skills/leanprover-skills/lean-mwe/SKILL.md)
  — vendored unmodified from leanprover/skills (Apache-2.0, provenance in
  `third_party/skills/leanprover-skills/PROVENANCE.md`): the upstream
  one-tactic-at-a-time proof method and the minimal-example recipe for
  upstream bug reports. Local policy on top: nothing with `sorry` is
  committed.
- [`lean-review`](third_party/skills/lean-agent-skills/lean-review/SKILL.md)
  — vendored unmodified from gotrevor/lean-agent-skills (Apache-2.0): the
  diff-scoped trust and hygiene check registry for Lean changes
  (`maxHeartbeats`, `native_decide`, `axiom`, `sorry`, `unsafe`/`partial`,
  silenced linters), `#print axioms` as the authoritative check.
- [`lean-verify`](third_party/skills/hirosassa-lean-verify/lean-verify/SKILL.md)
  — vendored unmodified from hirosassa/lean-verify (MIT, provenance and local policy in
  `third_party/skills/hirosassa-lean-verify/PROVENANCE.md`): model one small function or rewrite
  rule from C, Rust or TypeScript in Lean core, find a counterexample (`bv_decide`, `#eval`) or
  prove equivalence in the model. On trial:
  https://github.com/danbri/factoidal-core/issues/1136.
- [`lean4-proof-patterns`](skills/lean4-proof-patterns/SKILL.md) — prove
  properties of fuel-bounded, match-heavy definitions without Mathlib:
  the theorem shape for fuel independence, nested-match splitting, the
  large-Nat-literal trap that hangs `split`/`generalize`, `rename_i`
  order, `omega` after `List.length_cons`, timed per-theorem compiles to
  bisect a hang. Read when a Lean proof stalls or before dispatching a
  proof subagent.
- [`lean4-performance`](skills/lean4-performance/SKILL.md) — improve
  performance-sensitive Lean 4 code while preserving total semantics,
  observable order, and the executable proof boundaries: parsers, block
  ingestion, data structures, recursion, hot paths. Measure first; not for
  unmeasured micro-optimisation.
- [`lean4-wasm-export`](skills/lean4-wasm-export/SKILL.md) — compile the
  Lean 4 port to ONE wasm module for browser + Node + Deno (#466): the
  toolchain route and the three rejected, rebuilding Lean's runtime and
  core library for wasm32 GMP-free, the C ABI + memory ownership, how to
  add an export, and the traps (silent `leanir`, the `-DNDEBUG` abort).
- [`npm-release`](skills/npm-release/SKILL.md) — release
  `@factoidal/core`: which artifacts `Wasm/build-wasm.sh` and
  `build-ocaml.sh npm` produce, the four byte-identical wasm mirrors,
  the three `version.json` files and their writers, trusted publishing
  through the OIDC workflow (the owner's npm account is
  security-key-only, so token and one-time-password publishing always
  fail), the gates with their current numbers, and the packaging traps.
- [`crypto-policy`](skills/crypto-policy/SKILL.md) — never roll our
  own crypto; HACL\* adoption order for the hash/signature
  `assume val`s (#63), and the wasm compatibility gate.
- [`aes-hardware-only`](skills/aes-hardware-only/SKILL.md) — HACL\* Vale and refusal rules for engine AES, with a narrow native rustls
  exception for BubbleWrap HTTPS and TLS; no table-based or hand-written AES.
  Theorems in `Crypto/AesGcmNative.lean`, gate `tools/aes-gate.py`.
- [`lean-risk-flags`](skills/lean-risk-flags/SKILL.md) — code resting on
  something unproved or unverified (our own crypto, a pure hash on data of
  unknown sensitivity, a silent fallback) takes a risk token, runs only
  behind `--dangerously-enable-…`, and is listed in the register of open risks.
- [`wpt-runs`](skills/wpt-runs/SKILL.md) — how the WPT score is measured and
  reported: full measured runs only, BubblePopJS, share with and without
  `encoding/`, validity rules, cloud runs on every release and four times a
  day, `runs.csv` and per-run metadata, one WPT run per machine.
- [`realpages-survey`](skills/realpages-survey/SKILL.md) — everyday pages measured on each
  Foafnaut release (`realpages.yml`): verdict, first frame, layout, GPU, idle CPU, script turns,
  scroll latency, memory, skips, crashes and layout similarity against Chrome; run it locally,
  add a page, read `realpages/trend.csv`. Offline on snapshots vendored in factoidal-builds
  (`third_party/realpages`; the gate) and live (drift); no page is committed to core.
- [`rendering-performance`](skills/rendering-performance/SKILL.md) — keep one frame inside its budget: the
  design questions, the checks before a change lands (scene size, invisible primitives, script turns,
  instructions for each render call, number conversions), the device checks, the traps of 2026-12-03.
- [`perceived-performance`](skills/perceived-performance/SKILL.md) — how fast Foafnaut feels: graded evidence,
  metrics mapped to perception, targets, and workflows for goals on tails and spread, not means.
- [`scope-and-sequencing`](skills/scope-and-sequencing/SKILL.md) — nothing is out of scope; deferred areas
  are order ("later", "not yet", "reported separately"), each with a plan issue; headline numbers count
  everything, secondary numbers beside them.
- [`i18n-layout-testing`](skills/i18n-layout-testing/SKILL.md) — testing text in scripts reviewers cannot
  read: Unicode conformance files, WPT text directories, HarfBuzz shaping differential, glyph-position and
  pixel comparison with Chrome and Firefox, and our own small per-script cases with stored references.
- [`cleanup-and-recovery`](skills/cleanup-and-recovery/SKILL.md) — after a session ends, a crash or a
  reboot: disk floor and safe freeing, saving unpushed work, restoring `/tmp` state, the weekly
  forgotten-branch audit (`tools/disk-audit.sh`, `tools/branch-audit.py`).
- [`node-crypto-haclstar-vc-wasm-build`](skills/node-crypto-haclstar-vc-wasm-build/SKILL.md)
  — the concrete build: VC Data-Integrity crypto running off-native
  (Node + browser) via HACL\*'s official wasm (#286). Three realisation
  paths, the throw-on-uninit safety contract, build-ocaml.sh wiring, npm
  ABI, provenance/licence, and the land-from-off-main recipe.
- [`fstar-env`](skills/fstar-env/SKILL.md) — F\* / opam / z3
  setup and repair.
- [`build-and-test`](skills/build-and-test/SKILL.md) — build,
  extract, compile, run W3C tests.
- [`fast-verify-extract`](skills/fast-verify-extract/SKILL.md) — make
  the verify→extract→compile→test loop fast: .checked cache
  semantics, targeted single-module rebuilds, safe parallelism
  (make -j, never concurrent ad-hoc fstar.exe), CI cache proposals.
  The loop speed is what keeps us validation-guided instead of
  flying dark.
- [`test-suites`](skills/test-suites/SKILL.md) — every suite (W3C,
  OWL, RDFC-1.0, parity, Jena probes, external-suite policy) and the
  score-reporting discipline. **Testing drives everything.**
- [`perf-benchmarking`](skills/perf-benchmarking/SKILL.md) — timing
  harnesses, baselines, observability, profiling policy. Speed is
  measured separately from correctness, always.
- [`proof-factory`](skills/proof-factory/SKILL.md) — run the
  rule-by-rule F\* proof program at scale: the closure-identity law,
  the guard-depth ≤3 rule, brief anatomy for first-attempt passes,
  spray-and-verify economics per model tier, the harvest pattern for
  stalled proof agents, and the findings discipline (six ledger
  drifts + one engine completeness gap caught by proofs). Read
  before dispatching any proof subagent or proving engine rules
  against the W3C tables.
- [`measuring-inference`](skills/measuring-inference/SKILL.md) — how to
  measure what a reasoning engine actually does: which phase the time is
  in, why synthetic shapes lie about real vocabularies, negative tests
  that pass by deriving nothing, theorems with unsatisfiable
  hypotheses, and silent caps. Read **before** optimising any closure
  or entailment path, or before a plausible mechanism becomes a work
  order. Every rule carries the wrong claim that paid for it.
- [`site-and-dashboard`](skills/site-and-dashboard/SKILL.md) — the
  11ty site, test-results dashboard, demos, Fly.io endpoint, and the
  registry of progress tables + who updates each.
- [`disk-storage-format`](skills/disk-storage-format/SKILL.md) — how
  data lands on disk: the COTTAS/Parquet base + its 10 sidecars, the
  durable-UPDATE delta log (framing, crash-safety, epoch guard), the
  symlink-current compaction layout, and the exact import/query/
  compact/serve CLI invocations.
- [`fstar-module-style`](skills/fstar-module-style/SKILL.md) — module
  organization (semantic core vs pragmatics), stratification roadmap,
  .fsti policy, syntax traps in full, KaRaMeL-compatible style.
- [`ocaml-boundary`](skills/ocaml-boundary/SKILL.md) — rule #11 in
  depth: the glue taxonomy, patch lifecycle, companion-file byte
  rules, vendoring policy, extraction-target status.
- [`github-and-prs`](skills/github-and-prs/SKILL.md) — gh CLI
  with `--repo danbri/factoidal`, branch + PR conventions.
- [`github-coauthor-policy`](skills/github-coauthor-policy/SKILL.md)
  — no Claude attribution in commit messages (iron rule #13).
- [`repo-tour`](skills/repo-tour/SKILL.md) — directory layout,
  "where does X live?".
- [`using-factoidal`](skills/using-factoidal/SKILL.md) — drive
  Factoidal from any external LLM/agent system: both engine flavours
  (F\* CLI + npm, Lean wasm + native), the capability matrix with
  measured scores, runnable examples per spec area, and the l4_call
  dispatch ABI. Self-contained for readers outside this repo.
- [`fstar-mcp`](skills/fstar-mcp/SKILL.md) — F\* MCP server for
  interactive proof / typecheck queries (replaces batch `fstar.exe`
  reruns for diagnostic work).
- [`mcp-setup-readme`](skills/mcp-setup-readme/SKILL.md) — how the
  repo's MCP wiring is configured (`.mcp.json`, bootstrap script,
  daemon manager, port, transport). Read when adding/debugging the
  MCP plumbing rather than using F* MCP for proofs.
- [`markdown-style`](skills/markdown-style/SKILL.md) — clickable-link
  rules, the no-sycophantic-adjectives rewrite list, and the
  aphorism/metaphor ban with its rewrite table (anti-pattern #26).
- [`choosing-models`](skills/choosing-models/SKILL.md) — model/effort
  selection per subagent. Core rule: for all coding tasks, judge an
  appropriate lower-power model and run it in a subagent; Fable-class
  sessions orchestrate, gate, and design — they don't type the code.
- [`codex-claude-interop`](skills/codex-claude-interop/SKILL.md) — how Claude
  sessions and Codex share work: the coordination log, files in `/tmp`, the Codex worker recipe
  (`/opt/homebrew/bin/codex`, quota check, `codex exec` from a worktree with `--add-dir`), the
  brief, and the actions only the owner can do. Codex itself reads `AGENTS.md`.
- [`subagent-prompting`](skills/subagent-prompting/SKILL.md) —
  worktree path discipline + post-condition checks.
- [`workflow-gotchas-debugging`](skills/workflow-gotchas-debugging/SKILL.md)
  — diagnostic playbook for the dev-loop hazards we've actually hit.
- [`autonomous-time-discipline`](skills/autonomous-time-discipline/SKILL.md)
  — wall-clock + Monitor + lock-cleanup pattern for long autonomous
  sessions. Read when kicking long background builds, when "the
  job has been silent for a while," or before a multi-hour solo run.
- [`danbri-function-precrime-checkers`](skills/danbri-function-precrime-checkers/SKILL.md)
  — catch a function's resource-scaling defects (stack, memory, time that
  grow with input) by measurement during the test run, before they crash on
  a large input in production: the static IR scan, the small-budget canary
  run, and the n/2n/4n scaling assertion. Read before adding a parser,
  decoder, serialiser or fold, or a stress test.
- [`counting-coverage`](skills/counting-coverage/SKILL.md) — how to
  count what a port or migration has covered without the number lying.
  **Read before writing any coverage number, before adding an alias-table
  entry, and whenever a count moves and you cannot name the commit that
  moved it.** Core rule: a name is a hint, coverage is a decision.
- [`issue-management`](skills/issue-management/SKILL.md) — **read
  before any status report, plan, or issue reference.** GitHub issues
  are the only durable work record; every issue reference is a full
  clickable URL (bare `#NNN` is dead text in rendered markdown);
  session-local labels and code names are forbidden in anything a
  reader sees later; technical Simple English with a banned-filler
  table ("load-bearing", "smoke test", ...).
- [`issue-hygiene`](skills/issue-hygiene/SKILL.md) — keep GitHub
  issues + checklists in sync as PRs land.
- [`jsoo-debug-bundle`](skills/jsoo-debug-bundle/SKILL.md) — build a
  source-mapped JS bundle so browser-only crashes show real OCaml
  stacks.
- [`jsonld-context-cache`](skills/jsonld-context-cache/SKILL.md) —
  resolve remote JSON-LD `@context` IRIs offline from
  `third_party/jsonld-context-cache/` (URL-keyed, content-addressed,
  versioned). Read when a JSON-LD/DID/VC document will not parse
  because its context is remote, when adding or refreshing a cached
  context, or when wiring a documentLoader (#275). Carries the
  per-URL licence rule and why an empty-context fallback is banned.

## Expanded docs (full reference)

- [`docs/claude-rules/anti-patterns.md`](docs/claude-rules/anti-patterns.md)
  — full anti-pattern text with war stories.
- [`docs/claude-rules/performance.md`](docs/claude-rules/performance.md)
  — perf status + history (current measured throughput; the 2026-04
  slow-Turtle root causes).
- [`docs/claude-rules/current-state.md`](docs/claude-rules/current-state.md)
  — F\* inventory, `assume val` table, W3C scores.
- [`docs/theorem-registry.md`](docs/theorem-registry.md) — the G1
  reviewable-core registry: every W3C rule id → spec predicate →
  engine function → proof status, plus the trust-surface enumeration.
  UPDATE WITH EVERY PROOF LANDING (hand-curated until generated).
- [`docs/designissues/2026-09-03-rdf-parsing-strategy.md`](docs/designissues/2026-09-03-rdf-parsing-strategy.md)
  — how each RDF syntax is parsed: the reference parser, the streaming
  execution for the shard packer, the theorems between them, costs paid
  and open. Update it when a parser layer changes.
- [`docs/designissues/2026-09-05-shard-pack-profile-and-memory.md`](docs/designissues/2026-09-05-shard-pack-profile-and-memory.md)
  — where the shard packer's time goes and how its peak memory grows: the
  `/usr/bin/sample` method with its blind spots, the two accidental costs it
  found and their repairs, the measured curve (time AND memory both linear;
  memory is 3.76 bytes of peak footprint per source byte, which puts YAGO at
  about 534 GB), what stays live to the end of a pack, and why a memory
  curve fitted without a point an order of magnitude above the others read
  as sublinear and was wrong.
- [`docs/designissues/2026-09-16-npm-usability-and-bundle-profiles.md`](docs/designissues/2026-09-16-npm-usability-and-bundle-profiles.md)
  — the six npm usability defects reported by the DAW session and what
  landed for each: strict parsing with positions, dataset handles, prefixes
  both ways, the bundler entry, the lite bundle profile; the measured sizes
  and query costs; the answer to the bundle-granularity question; the Valis
  licence record. Update it when a profile or the parse contract changes.
- [`docs/w3c-glossary.md`](docs/w3c-glossary.md) — the cross-spec
  architectural vocabulary: lexical space / value space / lexical
  mapping, entailment and models, open-world and no-unique-name,
  OWL 2 class expressions, tableau terms, conformance-testing terms,
  and the local vocabulary that is NOT specification language. Use
  these terms; do not paraphrase them.
- [`docs/code-name-glossary.md`](docs/code-name-glossary.md) — Yod6 /
  Tet3 / Lamed3 / etc. decoder. **No new short-codes** — use
  descriptive names per the recovery plan.
- [`docs/claude-rules/README.md`](docs/claude-rules/README.md) — index
  and the relationship between this file and the expanded docs.
- [`docs/fable-notes-xyz-20260706.md`](docs/fable-notes-xyz-20260706.md)
  — strategy + workflow handoff notes from the 2026-07-06 sessions
  (state of the project, impact ranking, landing discipline, gaps,
  sequencing). Read early in a fresh autonomous session.

## Recovery + planning docs

- [`docs/designissues/2026-05-07-query-planning-fstar-recovery.md`](docs/designissues/2026-05-07-query-planning-fstar-recovery.md)
  — F\*-only recovery roadmap; replaces the OCaml shadow logic
  (Yod6/Tet3/Lamed3/Mem5/Pe5/Bet7/Tav5/Heth3) with proper F\*
  modules.
- [`docs/designissues/2026-05-07-io-verification-and-third-party.md`](docs/designissues/2026-05-07-io-verification-and-third-party.md)
  — hash-based round-trip verification pattern; HACL\* / EverParse
  vendoring policy; corrected boundary-audit taxonomy.
- [`docs/designissues/2026-05-07-c-build-and-roaring-plan.md`](docs/designissues/2026-05-07-c-build-and-roaring-plan.md)
  — KaRaMeL C-build pilot + Roaring continuation tracks.
