---
name: subagent-prompting
description: How to write subagent prompts for the Factoidal repo so the agent's work actually lands cleanly. Use whenever you dispatch a subagent with the Agent tool, especially with `isolation: "worktree"`. Three load-bearing rules. (1) Path discipline — agents must use only paths under their worktree, not absolute paths from your prompt context. (2) Post-condition checks — agent must verify its main-worktree footprint is zero before reporting back. (3) COMMIT-FIRST — an F* agent's deliverable is VERIFIED SOURCE, not a binary; the agent pushes the verified `.fst` to a branch the moment it verifies clean, BEFORE building, so stalls / container recycles / stray self-builds are non-events and the orchestrator merges+builds+gates. Also carries MANDATORY brief inclusions for build-list edits (only while `.build-running` is absent), the F*/OCaml comment-nesting trap, and iron rule #11 (no hand-editing extracted `.ml`) — plus the one-agent-one-commit and ship-code-sketches rules. Pairs with workflow-gotchas-debugging (which catalogues recovery steps when these rules are violated).
---

# Subagent prompting for Factoidal

This repo runs many parallel subagents, each in its own git worktree
under `.claude/worktrees/agent-<id>/`. The Agent tool's `isolation:
"worktree"` setting is supposed to keep their work isolated — but the
isolation can be silently bypassed if the agent uses absolute paths
from your prompt instead of paths under its own worktree.

When that happens, the agent's edits land in your **main** worktree,
not in its isolated copy. Your `git status` shows uncommitted changes
you didn't make. The agent's branch has nothing to push. Recovery
takes 10-30 minutes per incident.

This skill exists because we hit this hazard 3+ times in one session
(2026-05-07; see `skills/workflow-gotchas-debugging/SKILL.md` for the
full incident report).

## The two rules every agent prompt must include

### Rule 1 — path discipline preamble

Every agent prompt MUST start with this block (copy-paste, then fill in
the worktree path placeholder if you know it; the agent figures it out
from `pwd` if you don't):

```
## Path discipline (MANDATORY)

Your worktree is at $WORKTREE_PATH (run `pwd` to confirm). All file
operations — Read, Edit, Write, Bash commands — MUST use paths under
that root.

If this prompt mentions paths like `/home/user/factoidal/formal/...`,
those refer to the MAIN worktree. Translate them to your worktree by
substituting the prefix:

  /home/user/factoidal/<rest>
  → $WORKTREE_PATH/<rest>

Do NOT edit files under /home/user/factoidal/ directly. That is a
different working tree; your edits will not appear on your branch and
will pollute the main tree's git status.

Verify before each Edit/Write:
  - `pwd` returns a path under $WORKTREE_PATH
  - The file path you're about to edit also starts with $WORKTREE_PATH

If you find yourself about to use an absolute path that doesn't start
with $WORKTREE_PATH, STOP and translate it.
```

### Rule 2 — post-condition self-check before pushing

## Rule 3 — COMMIT-FIRST: push VERIFIED source before building (load-bearing)

**This rule applies to EVERY agent: Lean, F\*, JavaScript, docs.** Owner,
2026-11-01, verbatim: "I thought naively you’d have got an off-laptop copy of
the work. I prefer main but any beanch is better than no effing backup." and
"Don’t fill laptop with lean build artifacts!"

Every brief says: after each step that passes its own check, commit and
`git push -u origin wip/<issue>-<topic>`. Never write "do not push" in a
brief; write "do not merge". Prefer landing on `main` (through a PR) as soon
as the gates pass.

Cost of not having this for Lean and JavaScript agents: on 2026-10-29 two
agents (issues 1125 with 1128, and 1126) were briefed "one commit, not
pushed". Both stopped at the weekly usage limit before their first commit,
and their worktrees were gone afterwards: all their work was lost. The same
weeks, worktrees with their own Lean build caches filled the owner's laptop
(more than 200 GB in one folder) until it was unusable. Run Lean and wasm
builds in cloud sessions or in `danbri/factoidal-builds`, not in laptop
worktrees; remove `formal/lean4/.lake` and `.wasm-work` of a worktree as soon
as its commits are pushed.

**When the check of a step is a long build, the source is pushed before the
build starts.** "After each step that passes" leaves the source uncommitted
for the whole build when the build is the check. Every brief with a build of
more than a few minutes says: commit the source as a WIP commit (message:
"WIP, not built"), push it to the `wip/` branch, then start the build; the
commit after the build says what passed. Cost: on 2026-12-03 the cloud
container restarted while three worktree agents waited for Lean builds. All
three had uncommitted source (11 changed files and 5 new files in total: frame
budget tools, the iOS host turn request, the layer count). The worktrees were
still on disk after this restart, so the coordinator committed and pushed
them; a restart that gives a new disk loses that work.

**Cloud container: two heavy builds at a time, through `tools/buildslot.sh`.**
The container of a cloud session had 4 cores and 15 GB of memory on
2026-12-03. Three agents that each run `lake build` or `build-web-render.sh`
share them. Briefs for agents that build say: run a heavy build as
`tools/buildslot.sh [-w SECONDS] [-p N] <command>`. It holds one of two lock files
while the command runs, gives the command `COMPILE_JOBS=2` and
`CARGO_BUILD_JOBS=2` unless they are set, and exits with the command's code
(75 when no slot was free in time). Slot 1 is
`/tmp/factoidal-lean-build.lock`, so a build started with
`flock -w 5400 /tmp/factoidal-lean-build.lock <command>` counts as slot 1.

**A build has a priority: `tools/buildslot.sh -p N`.** A waiting build does
not take a free slot while a waiter with a lower number is registered. The
brief gives the number: 1 for the build of an open speed win on the device,
5 (the default) for other engine work, 8 for a tool, a record or a new
surface. Owner, 2026-12-03: work on a tool, a record or a new surface never
takes the build of the largest open speed win (CLAUDE.md). Cost of not having
it: at 17:35 UTC on 2026-12-03 four builds waited for two slots with no
order, and the build of the WebDriver endpoint could take a slot before the
build that decides the GPU layers work. Test: `bash tools/test_buildslot.sh`.
Do not write over a script that a running shell executes (bash reads a script
by position): replace a shared copy with `mv`, not `cp`.

Cost of the first rule (one build at a time, written the same day with no
measurement): at 17:10 UTC four builds of 25 to 45 minutes waited in one
queue, the layers build among them, while 3 of the 4 cores were idle. The
measurement that the rule needed: the Lean part of a lab build is one `lean`
process at 99% of one core with 0.7 GB resident, and 14 GB were available.
Measure the resource before you write a rule that limits it. The cause of the
restart of 2026-12-03 is still not known.

A build that runs changes the time of a measurement run on the same machine.
A time that goes into a record is measured at a load under 2 (`uptime`), or
the record gives the load. Counts (layouts, instructions, render calls,
pixels) do not depend on the load.

**A design assumption about the cause of a slow part is checked by a count
before the fix is ordered.** On 2026-12-03 the coordinator told the owner two
times that the slow story part of the ident page came from "animated opacity
and script writes" and ordered the opacity paint slot with the touch fix as
the next step. A `MutationObserver` count on Linux then showed that the
page's scripts write nothing after the load: the layouts were ends of CSS
animations. The count took one run of an existing build. Briefs for a speed
fix name the count that shows the cause, and the agent makes that count
first.

**After a container restart:** the agents and their background commands are
stopped. For each worktree: `git -C <path> status --short`, commit and push
what is there, then send each agent a message (a message to its id resumes it
from its transcript) that names the WIP commit, says that the builds are lost
and that a half-written build output is possible.

The F\*-specific text below is the original form of this rule (2026-07).

The single highest-leverage agent-orchestration discipline, learned over
~25 agent dispatches in one multi-day session. **An F\* agent's deliverable
is VERIFIED SOURCE, not a built binary.** Full builds take 15-25 min;
agents routinely stall, get killed by container recycles, or (despite
explicit instructions) kick their own long build and then dead-wait on a
completion event that never reaches them. Every one of those is a total
loss IF the verified source is still sitting uncommitted in the agent's
worktree.

The fix makes all of it a non-event. Every F\*-editing agent brief MUST say:

> The MOMENT your F\* source verifies clean (`fstar.exe --z3version 4.13.3
> --cache_checked_modules <Module>.fst`, no `--lax`/admits), IMMEDIATELY
> `git checkout -b <branch>`, commit the verified `.fst`, and
> `git push -u origin <branch>` — BEFORE attempting any build, and before
> anything else. Then, if you find a further verified improvement, commit
> and push it too. Never sit on verified source.

Then the orchestrator — not the agent — merges the branch into main,
builds ONCE under the disciplined-build recipe (see
`autonomous-time-discipline`), and gates. Consequences that follow:

- An agent killed mid-build loses nothing — its verified source is on
  origin. You salvage by merging the branch, not by reconstructing work.
- "The agent kicked its own build again" stops mattering — kill the stray
  worktree build (by `/proc/<pid>/cwd` matching the worktree, never by
  name) and build in main yourself. Agents WILL do this; plan for it
  rather than fighting it.
- ALWAYS check the returned worktree for a 2nd/3rd uncommitted verified
  fix the agent made after its commit-first push (`git -C <worktree>
  status` filtered to `*.fst`); commit+push it to capture full value.
- The agent's F\* verify is the gate for LANDING the source; your build +
  suite run is the gate for MEASURING it. Keep the two separate.

## Step 0 in every worktree brief (MANDATORY): restore test fixtures

`git worktree add` populates ZERO of the 14 `third_party/testing/*`
submodules, so a fresh agent worktree cannot run most suites — scores
read 0/0 and hub/npm tests fail with fixture ENOENT that agents misread
as engine regressions (hazard #15 in `workflow-gotchas-debugging`).
Every worktree-agent brief must include, before any build or test step:

    tools/ensure-test-env.sh    # idempotent: inits all testing
                                # submodules + verifies per-suite
                                # sentinels; exit 1 = scores will lie.
                                # Since 2026-10-09 it also runs
                                # tools/fetch-builds.sh, which installs
                                # bin/<platform>/ from a factoidal-builds
                                # release (binaries are not committed)

If the worktree is offline and init fails, the fallback is copying the
named fixture dirs from the main checkout — but the agent must say so
in its report; never present a result from a checkout where the script
exits 1.

## Wasm builds in a worktree (MANDATORY)

A worktree agent that runs `formal/lean4/Wasm/build-wasm.sh` sets its own
work directory: `L4_WASM_WORK=$PWD/.wasm-work bash formal/lean4/Wasm/build-wasm.sh`.
The default `/tmp/l4wasm-build` is shared by every checkout on the machine.
2026-10-28: an agent's objects from an older base were kept by the main
checkout's next build, and that wasm carried code the source had removed
(three npm tests failed; trap 11 of `skills/lean4-wasm-export`).

## Iteration-loop briefs (MANDATORY): ship the fast loop, not the full pipeline

Any brief whose task is an edit-verify-test **loop** (suite burn-down,
proof repair, feature with fixture iteration) MUST include the fast-loop
recipe from [fast-verify-extract](../fast-verify-extract/SKILL.md) and
this rule: **iterate with targeted verify + targeted extract +
`./ocaml-patches.sh` + linking ONLY the binary under test; run the full
`./build-ocaml.sh extract && compile` exactly once, on the final pass,
before floors + commit.** `compile` relinks all ~23 binaries (~700 s
measured 2026-07-10) because shared modules front every binary — paying
that per iteration turns a 2-3 min loop into a 15 min loop and a
2-hour task into an all-day one. Learned the slow way on the JSON-LD
compact dispatch (2026-07-10): the dispatcher read the skill when
writing it, then briefed an agent without it. The brief is where the
knowledge has to live — agents don't browse skills they weren't
pointed at.

## Feature-landing briefs (MANDATORY): the obsolescence sweep

Any brief that lands new capability or moves a score MUST instruct the
agent, before its single commit: run
`tools/obsolescence-sweep.sh <feature keywords>` and correct every
statement the landing falsifies (docs, hub posts, skills, .fst header
comments, `.github/test-suites/*.yaml` gap lists, ledger, dashboard
prose) in the same commit. Full procedure + lexicon:
[obsolescence-sweep](../obsolescence-sweep/SKILL.md). Born of
2026-07-10: three stale "we don't have X" claims shipped on the public
dashboard while X sat in the tree.

Every agent prompt MUST end with this block:

```
## Before you push (MANDATORY post-condition check)

After your final commit but BEFORE running `git push`, run this check:

  cd $WORKTREE_PATH && git status -s
  # Expected: empty. Anything here means a commit was missed.

  cd /home/user/factoidal && git status -s
  # Expected: empty (or unchanged from your start). Anything here that
  # you don't recognise from the parent session means you leaked into
  # the main worktree.

If the second check shows files YOU edited, you have leaked. Recovery:
  1. Stash them in MAIN (not your worktree):
     cd /home/user/factoidal && git stash push -m "agent-<your-id>-leakage" <files>
  2. In your worktree, copy the stashed content via:
     git -C /home/user/factoidal stash show -p stash@{0} | git apply
  3. Re-commit in your worktree.
  4. Then push.

Report both `git status` outputs in your final response so the parent
can verify.
```

## Other patterns

### Build-list edits respect the build lock

`formal/fstar/build-ocaml.sh` module lists are BUILD INPUTS. An agent
that adds its new module to the lists while `.build-running` exists
poisons the running cycle: compile reads the updated list but the
already-started extract never generated the new `.ml` ("Unbound
module" failures, hit live 2026-07-04, cycle 7). Briefs must say:
treat editing build-ocaml.sh / build-ocaml-serializer.sh exactly like
running fstar.exe - only while `.build-running` is ABSENT. Writing
the new `.fst` itself is always safe.

### Parallel Lean agents on one laptop share one build lock

`lake` has no option to limit its jobs: each `lake build` starts about one
`lean` process per core. On 2026-10-24 four worktree agents each ran
`lake build` on the owner's 8-core, 16 GB laptop: 19 `lean` processes,
load average 88, about 90 MB of RAM free, and the owner asked whether the
machine was broken. Every brief that can run `lake build` on a shared
machine must include this lock and must name build targets:

```bash
L=<scratchpad>/lake.lock; until mkdir "$L" 2>/dev/null; do sleep 20; done
nice -n 20 timeout 3600 lake build <targets> > <log> 2>&1; RC=$?; rmdir "$L"
```

A full `lake build` with no targets runs in CI on the PR, not in the agent.
Clone the Lean cache into a new worktree with `cp -c -R` (APFS clone, no
copy) and check `df -h /` first: each worktree's `.lake` grows to about
2 GB when it builds.

### Agents do not dispatch factoidal-builds runs

The `build-factoidal` concurrency group of danbri/factoidal-builds keeps
ONE pending run; a new dispatch (or the hourly schedule, or a push to the
workflow) cancels the pending one. On 2026-10-24 an agent's dispatch
cancelled the coordinator's pending build of PR 57 without notice. Briefs
say: report the head SHA; the coordinator dispatches builds one at a time.
Give `core_ref` as a SHA read from `git rev-parse`, never typed from
memory (the same night a dispatch went out with an invented SHA tail).

### Landing several worker commits: stop at the first failure

When the orchestrator lands a worker's branch by cherry-picking its commits in a loop, the loop
must end the whole command on the first failed pick, and the worktree is removed only after the
landing is pushed:

```
for c in $(git rev-list --reverse origin/main..origin/BRANCH); do
  git cherry-pick "$c" || { echo "pick $c failed"; exit 1; }
done    # run this in a subshell or a script, so `exit 1` ends it
```

A `break` in the loop returns status 0, so a `&&` chain after the loop goes on. Cost: on
2026-11-26 a pick conflicted in `WebAudio.lean`; the build, the plan edit and the removal of the
worker's worktree ran on the half-applied tree. Nothing was lost only because the worker had
pushed its branch (the conflict was inside a comment, so the build passed too).

### Before the push to `main`: the CI gates, not only the build

A worker's `lake build` passing is not the CI verdict. Before pushing landed commits to `main`,
run `tools/premerge.sh` (the cheap CI checks, about a minute: generated files, the FOUNDATION
gates, the dataflow inventory line, `Std` in the Wasm engine) and, for a change to Lean code, the
tail-recursion gate on a finished build of the changed modules
(`python3 tools/lean-tail-recursion-audit.py --gate`; not while a build writes `.lake/build/ir`,
which makes the audit read a deleted file and crash), or `tools/premerge.sh --with-lean`. A new
recursive definition over input-proportional data is a loop (CLAUDE.md, "Loops yes, new partial
def no"); a recursion that is bounded or used only in theorems and `#guard`s gets an allow-list
row with its reason in `tools/lean-tail-recursion-allow.txt`. Put the same two commands in every
worker brief that ends in a landing. Cost: on 2026-11-26 the WebAudio landings (issue 1169) failed
the tail-recursion gate and the dataflow inventory check of `build.yml` on `main`; another session
repaired them (c105a71cc, and issue 1172 for `Automation.insertAfterEqual`).

### Before a branch that changes a Lean definition is reported ready (2026-12-04)

Do these three steps, in this order, before you report the branch ready:

1. Run the lab build through the build lock:
   `tools/buildslot.sh -p 5 labs/demos/foafnaut/build-web-render.sh --native` (use the priority
   that `tools/buildslot.sh` gives for the work).
2. From `formal/lean4`, run
   `lake build +L4Factoidal.FrameCost L4Factoidal.FrameCost.ScrollPlan +L4Factoidal.WebAudio +L4Factoidal.WasmVM`.
3. Run `python3 tools/lean-tail-recursion-audit.py --gate`. It also runs
   `tools/lean-csimp-reach.py --gate`. Both read the compiled C, so step 1 must be complete first.

Put the three steps in every worker brief that changes a Lean definition. Cost: on 2026-12-04 the
host branch (1a39affab) was reported ready with a broken proof (`Api.withSamples_eq_acquire`, after
17ced60bb changed `withSamples`) and a csimp finding (`jsMod` and `jsModFast` of fd9fb3953). The
merge build of phone build 14 stopped on each of them. Each stop cost about 25 minutes.

### A test count in a report comes from a run after the last edit (2026-12-04)

A worker runs each test that it reports again after its last change to a file that the test reads,
and gives the time of that run. The coordinator runs the tool tests of every changed data file
again before it merges. Cost: on 2026-12-04 the worker that froze phone build 14 reported
`tools/test_frame_budget.py` as 39 pass, 0 fail (out of 39). That run was 15 minutes before its
edit of `tools/frame-budget/budgets.json`. On the committed file the test gave 38 pass, 1 fail: the
new `finding` texts had lost a phrase that the test requires. The coordinator found it only because
it ran the test again for a change of its own.

### Comment-trap warning in every .fst / .ml brief

Any brief that asks the agent to WRITE F\* or OCaml must include this
block verbatim — a subagent hit it in production on 2026-07-04
(`jsonld_runner.ml`: the sequence "F" + star + close-paren inside a
block comment ended the comment early; syntax error pointed 70 lines
away):

```
## Comment syntax (MANDATORY)
- F* files: use // line comments ONLY for all new comments.
- OCaml files: block comments nest. Never write *), (*, or the
  F-star name as letter-F-then-star inside a comment - spell it
  F-star. Same for quoting patterns like construct(*): reword.
```

### Forbid hand-written .ml in `formal/fstar/ocaml-output/`

Any agent task that involves "make this OCaml side faster / fix this
behavior" should explicitly forbid editing extracted `.ml` files
directly:

```
## Iron rule #11 (MANDATORY)

Inside the verified library boundary, OCaml is `assume val`
realisations only. Do NOT hand-edit any extracted file under
$WORKTREE_PATH/formal/fstar/ocaml-output/*.ml — fix the .fst source
or add a patch script under
$WORKTREE_PATH/formal/fstar/experimental_ocaml_glue/ or
$WORKTREE_PATH/formal/fstar/minimal_regrettable_glue_code_each_with_an_open_issue/

Consumer-side .ml (w3c_runner.ml, owl_runner.ml, factoidal_*.ml,
rdfc10_runner.ml, cottas_ondisk_smoketest.ml) are hand-written
runners, NOT extracted. They are exempt from rule #13 but still
subject to rule #15 ("no semantic logic in test runners"). If you
find yourself adding logic to a runner, ask whether that logic
belongs in the F* spec instead.
```

### One agent = one commit-sized goal

Per anti-pattern #23 in CLAUDE.md. Don't dispatch "fix all of OWL DL";
dispatch "land prp-key (Cluster B) + report numerical impact". An
agent that doesn't know when to stop ships sprawl.

### Ship code sketches, not narrow instructions

Per anti-pattern #24. The prompt should include:
- Concrete file paths with line numbers
- The function names and signatures involved
- A code sketch of the proposed change
- The specific test or score that should move

Not just "make Tableau better."

## When to forgo `isolation: "worktree"`

For read-only research tasks, use the `Explore` subagent instead — no
worktree, no leakage hazard, no merge to coordinate.

For tasks that must commit + push code, always use `isolation:
"worktree"`. The leakage hazard is real but Rule 1 + Rule 2 manage it.

## Skill cross-refs

- `workflow-gotchas-debugging` — what to do when the rules above
  weren't followed and leakage already happened.
- `github-and-prs` — how the agent should branch + push.
- `build-and-test` — how the agent should run `build-ocaml.sh` (and
  the new `flock` lock that prevents extract races).
- `markdown-style` — agent commit messages and PR bodies.
- `choosing-models` — which model/effort tier to dispatch the agent
  on; this skill is only about what the prompt must say, not who runs
  it.
- `session-economy` — when to fan out to a subagent at all and how to
  keep the parent session's context small; this skill is the prompt
  template, not the fan-out policy.

## Proof-agent briefs (the licensing fan-out pattern, 2026-08-04)

Six licensing/preservation lemmas landed in one day via scoped
worktree agents, one rule per agent; two more taught the failure
modes. The brief shape that worked:

- **Step 0 of a proof or definition brief: search the tree** with
  `python3 -I tools/lean-lemma-index.py WORDS` (https://github.com/danbri/factoidal-core/issues/1187)
  and name the lemmas to reuse in the brief. Duplicate code is a cost: two sessions wrote the same
  `escapeString` fast form on 2026-10-13.
- **Ship the full proof sketch, not the goal.** Every green agent got
  the exact lemma statements, the witness chain spelled out, the
  template section to mirror (file + construct names), and the known
  soft spots ranked. Agents deviate from a sketch when verification
  demands it and say so; they do not reliably invent the sketch.
- **Name the verbatim-lambda constraint explicitly** (proof-shape
  trap #1 in `fstar-module-style`) or the agent will "clean up" the
  step function into a top-level definition and burn cycles on the
  failing assert_norm.
- **Include a two-attempt stop rule for anything near a known-hard
  shape.** The prp-inv agent lacked one and spent 318k tokens / 125
  tool calls circling an undischargeable goal (proof-shape trap #3).
  After the rule was added to briefs, the eq-trans agent on the
  neighbouring shape finished normally.
- **Agents deliver SECTIONS; the orchestrator owns the file.** Agents
  work on a stale branch point by construction — tell them not to
  renumber or reconcile, and graft their section onto the live file
  yourself (renumber the header, re-verify the combined module,
  commit). Landing conflicts between two agents editing the same
  file dissolve when neither agent commits.
- **Verify-before-trust stays mandatory**: re-run the full module
  verification in the MAIN tree before committing an agent section,
  even when the agent reports PASS — its worktree deps and branch
  point differ from yours.
- **Agents may end their turn "waiting on a monitor" while their
  verify still runs.** That final message is not a report; check
  their worktree directly (file present? fstar.exe running?) before
  resuming them — a resume costs tokens and may be unnecessary.

## The extract-without-compile stall (cost three cycles, 2026-07-13)

Agents that run `./build-ocaml.sh extract` (or whose last background
build was extract-only) and then measure with `bin/<platform>/*`
measure a STALE binary — extract regenerates `.ml` but does not relink.
Three separate overnight agents hit this on one night. Brief inclusion
for any agent that builds then measures: "if your last build step was
`extract`, run `./build-ocaml.sh compile` before measuring; verify
`stat -c '%y' bin/linux-x86_64/factoidal` is NEWER than your last
source edit." The orchestrator-side tell: BUILD_STATUS=OK from an
extract log + a binary mtime older than the newest `.ml`.


## Rule: agents must NEVER end a turn to "wait for a background build" (five occurrences, 2026-08-14..17)

The single most repeated agent failure of the #443..#448 work week:
an agent starts a long build with `run_in_background`, arms a Monitor
or says "the notification will resume me", and ENDS ITS TURN. Nothing
resumes it. Subagents are not woken by their own monitors or task
notifications — those go to the ORCHESTRATOR. The agent is simply
stopped, and the orchestrator pays a detection round + a resume prompt
every time. Five agents did this in four days, several twice.

MANDATORY brief inclusion for any agent that builds:

> Never end your turn to wait for a build. Poll in the foreground and
> continue in the SAME turn:
>   while kill -0 <BUILD_PID> 2>/dev/null; do sleep 20; done
> If you did not keep the PID, match the LAUNCHER string
> (`pgrep -f "bash ./build-ocaml.sh"`), NEVER the bare script name —
> `pgrep -f "build-ocaml.sh"` matches your own polling shell and
> loops forever (workflow-gotchas hazard #17 + addendum).

The orchestrator-side tell that an agent has done this anyway: its
task-notification "result" is a sentence about waiting, not a report.
Resume it immediately with the poll instruction; do not wait for it.

## Worktree agents cannot see UNTRACKED locally-built binaries (2026-08-22)

A brief said "re-measure the F\* side live — `bin/darwin-arm64/shacl_runner`
exists". In the main checkout it does. In the agent's worktree it does
not, and the agent correctly reported it could not meet that gate.

Cause: most `bin/darwin-arm64/*` runners are **untracked** — built
locally by `build-ocaml.sh`, never committed (only 7 of ~30 darwin
binaries are tracked; the untracked remainder is 263 MB, which is why
they were not committed casually). `git worktree add` materialises
tracked content only, so every locally-built runner is invisible there.
The orchestrator's APFS clone pass does not help: it iterates
`git ls-files bin`, i.e. tracked paths only.

Rules:

1. **Never promise an agent a binary without checking it is tracked.**
   `git ls-files bin/<platform>/<name>` must print the path. If it does
   not, the agent cannot run it.
2. When a live F\* comparison genuinely matters, either (a) run the F\*
   binary yourself in the main checkout and paste the verbatim score
   line into the brief, or (b) give the agent the absolute main-checkout
   path explicitly AND say it is read-only — never let it `cd` there.
3. An agent that reports "the gate binary does not exist" has done the
   right thing. Check trackedness before treating it as agent error.
4. Same trap for anything else built but not committed:
   `formal/fstar/ocaml-output/*.byte`, `docs/fstar-extracted/*` when
   regenerated, `.lake/build/` (cloned separately, on purpose).
5. Since 2026-10-09 NO binary is tracked in `danbri/factoidal-core`
   (iron rule 9), so rule 1 fails for every binary. A worktree gets
   `bin/<platform>/` only from `tools/fetch-builds.sh` (run by
   `tools/ensure-test-env.sh`, Step 0 above), and only when a
   `danbri/factoidal-builds` release exists for a commit in the
   worktree's history. Check that `bin/<platform>/<name>` exists in the
   worktree after Step 0 before the brief promises it; otherwise the
   brief tells the agent to build it.

## Parallel agents in one Lean namespace: build the combined tree before landing (2026-10-28)

Two agents that each add a file under the same Lean namespace can each
build green alone and still fail together: the umbrella import refuses a
name that both files declare. On 2026-10-28 the SPARQL-RL proof agents
(`SPARQLRL/BgpAgreement.lean`, `SPARQLRL/SemiNaiveTheorems.lean`, for
https://github.com/danbri/factoidal-core/pull/163) both declared
`L4Factoidal.SPARQLRL.matchTerm_ext`; the merged branch failed `lake build`
at `L4Factoidal.lean` ("environment already contains"), and the landing
cost one more full build cycle.

Rules:
1. A brief that runs agents in parallel in one namespace gives each a name
   prefix for helper lemmas, or a sub-namespace (`SPARQLRL.Bgp`,
   `SPARQLRL.SemiNaive`).
2. The coordinator merges all agent branches, then runs the full
   `lake build` once on the merged tree before any push. A green build of
   each branch alone is not evidence about the merge.
3. A worktree that copies `.lake` from another checkout carries C files of
   modules that branch may not have; the tail-recursion gate then reports
   them. Delete IR whose `.lean` source is absent before the gate.
