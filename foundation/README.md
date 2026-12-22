# The FOUNDATION layer (version 0)

For the independent W3C readings start with
[`L4Factoidal.Spec`](../formal/lean4/L4Factoidal/Spec.lean). For OWL
alone import `L4Factoidal.OWL.Spec`. The [review guide](../docs/20261213-specification-boundary.md)
explains how definitions, refinement theorems and test results relate.

The [manifest](manifest.toml) records three roles under
`formal/lean4/L4Factoidal/`. The roles are separate from dependency levels.

| Role | What it means |
|---|---|
| `specification` | Definitions and mathematical consequences reachable from `L4Factoidal.Spec`. These can import each other at the same or lower level, plus Lean, Init and Std. No import exceptions apply. |
| `client` | A procedure, representation or proof that depends on an implementation. This includes the tableau, the finite graph index and modules that depend on them. |
| `legacy` | The default for older entries awaiting review. These can depend on other legacy entries and the independent specifications. |

The [version 0 inventory](https://github.com/danbri/factoidal/issues/975)
contains both executable and mathematical modules. A standards citation
identifies the topic of an entry. The role records its relationship to
the independent definitions. Many implementations, including the bounded
OWL witness search, live outside the inventory.

**This is version 0.** The module choice and the citations were made on
2026-10-24 by reading the Lean sources. They are not owner decisions and
they are not reviewed by W3C experts. Owner steer, 2026-10-24, verbatim:
"the details matter less than that we can do it, and that the human experts
can refine it later." The full steer is in the header of `manifest.toml`.

## Levels

| Level | Contents |
|---|---|
| 0 | The RDF and RDFS model: terms, IRIs and IRI resolution, literals and the XSD datatypes that RDF uses, graphs, datasets with named graphs, RDF Semantics and entailment. |
| 1 | SPARQL 1.1 (algebra, semantics, update, entailment regimes, the extension functions text and geo), the XPath functions and operators, OWL 2 (RL, RDF-Based, Direct), RIF, SHACL, ShEx, RDFC-1.0, and the evidence (FPP0) and stage-contract types. |
| 2 | Concrete syntaxes: XML, XPath 1.0, JSON, the RDF syntaxes, the SPARQL grammar and result formats, the OWL, RIF and ShEx syntaxes. |
| 3 | Mapping languages built on levels 0 to 2: CSVW, RML, JSON-LD. |

Level k permits dependencies on modules at level k and below, subject
to the role restrictions above. Existing exceptions for clients and
legacy entries are tracked separately.

## The gate

```
python3 -I tools/foundation-gate.py            # the gate on this tree
python3 -I tests/foundation/test_foundation_gate.py   # the gate's own tests
```

Both run in `tests/dataflow/run.sh`. The gate reads the manifest and the
leading `import` lines of every `.lean` file on every run (no Lean build is
needed). It fails when:

1. a module in the manifest has no file;
2. a foundation module imports a module outside the foundation (`impl`);
3. a level-k module imports a module of a higher level (`level`);
4. a violation is not in `allow-imports.txt`;
5. `allow-imports.txt` has an entry that is no longer a violation, an
   entry with no reason, or a number of entries different from its
   `# max-entries: N` header;
6. the walk finds no `.lean` files,
7. a specification imports anything outside its permitted dependencies,
   or a legacy entry imports a client,
8. a specified module is unreachable from `specification_root`.

From `formal/lean4`, run `lake build L4Factoidal.SemanticsImports`
to check the actual import edges recorded by Lean. This independent check
also covers the separately scoped atomic graph semantics.

Each violation prints as `file:line: kind: FROM -> TO`.
`--verbose` also prints the allowed violations.

## The ratchet

`allow-imports.txt` lists today's violations, one per line, each with a
reason:

```
L4Factoidal.SPARQL.Query -> L4Factoidal.SPARQL.ExistsIndex  # impl: EXISTS fast path ...; split
```

The list may only shrink. When you remove a violation from the Lean source,
remove its line and lower `max-entries` in the same commit; the gate fails
on a stale line. Do not add a line to make a new import pass. If a new
edge is necessary, the PR must say why, and the reviewer sees the change to
`max-entries`.

## Adding a module

1. For an independent definition, add its name to a `[[specification]]`
   group with the relevant level and citation. Connect it to the entry
   point and update `SemanticsImports`. An individual `[[module]]` entry
   instead takes `name`, `role`, `level` and `spec`. Use the role that
   reflects the actual dependencies.
2. Run the gate. Every L4Factoidal import of the new module must be a
   foundation module of the same or a lower level. If it is not, move the
   dependency into the foundation (when it is a specification), or split
   the module so that the specification part does not import the
   implementation.
3. Adding a module can make an allow-list line stale (its target is now
   in the foundation). Remove that line and lower `max-entries`.

Removing a module from the manifest is a refinement of version 0; state the
reason in the PR.

## Entry points (issue 975, item 3)

`tools/entrypoint-gate.py` enumerates, from the tree on every run, every
shipped entry point:

- `npm:<subpath>#<name>`: each named export of each `exports` subpath of
  `npm/factoidal/package.json` (ES module `export` forms and CommonJS
  `module.exports`); `npm:<subpath>` for a subpath that is not a script.
- `wasm:<op>`: each op name of the Lean dispatch (the `...OpNames` lists of
  `formal/lean4/Wasm/*.lean` and `Wasm/Ops/*.lean`, and the `| "op" =>`
  arms of `Wasm/Dispatch.lean` and `Wasm/CoreDispatch.lean`).
- `cli:<command>`: each key of `COMMANDS` in `npm/factoidal/bin/factoidal.mjs`.

Each entry point must be one of:

1. an `[[entry]]` of `entrypoints.toml`: `stages` names registry stages
   (from `docs/dataflow-inventory.md`, the `stage` cell, or the `area` cell
   when the registry entry has no declaration), none with status `missing`;
   `covers` is `whole` or `part` (the entry also runs steps no stage
   covers; the `note` names them and the file where the op body is);
2. a `[[nonstage]]` of `entrypoints.toml` with a reason (reflection ops,
   version strings, metadata files);
3. a literal constant or an `Error` subclass (the gate finds these);
4. a line of `unbound-entrypoints.txt`.

`unbound-entrypoints.txt` is a ratchet like `allow-imports.txt`: the gate
fails when a new entry point is not mapped, when a line names an entry that
no longer exists or is now mapped, or when the count differs from
`max-entries`. When you bind an entry point, move it from the unbound list to
`entrypoints.toml` and lower `max-entries` in the same commit.

The bound status of an entry is the weakest status of its stages
(`tested` < `assumed` < `proved`).

## The assumption gate

`tools/assumption-gate.py` (issue 975, item 4) counts named assumptions and
pins proved stages. No Lean build is needed; it reads
`docs/dataflow-inventory.md` (generated from the Lean registry, drift-checked
before the gate runs) and the `.lean` sources.

- `io:<Name>`: each name in the "IO assumptions" column of the inventory.
- `field:<Module>.<Struct>.<name>`: each structure or class field whose name
  starts with `assumed_`. **Naming rule for interface types** (`LawfulStore`,
  `LawfulEvaluator`, `RdfWriter`, `SoundReasoner`, `LawfulValidator`,
  `SoundChecker`): a contract field that is not proved is named
  `assumed_<what>`. This is the one regex-based input (the registry does not
  export interface-type fields); it strips comments and takes the nearest
  preceding `structure` or `class` as the owner.

Each counted assumption needs a line `id  # reason` in `assumptions.txt`;
`# max-entries: N` must equal the line count. `proved-stages.txt` pins the
registry stages with status `proved` (`--pin` rewrites it). A pinned stage
that is no longer proved fails the gate unless `assumptions.txt` has
`demoted:<stage>  # reason`. A newly proved stage is only reported as
"not pinned"; run `--pin` to add it.

`name:<Ctor>  uses=N` lines: the data-access interface (`LawfulStore`,
`LawfulDataset`, `Dataflow/Store.lean`) has the field
`assumed_contracts : List Assumption`; each `Assumption` has a name from
`inductive AssumptionName`. The file has one `name:` line per constructor,
with `uses=N` (the places in `formal/lean4` that build an assumption of that
name). The gate fails when a count in the tree differs from its line. It also
fails when a file under `formal/lean4/Wasm` or `formal/lean4/Harness` calls the
backend evaluator over a bare `DatasetBackend` (`runSelectQueryBackendDataset`,
`runAskQueryBackendDataset`, `evalPatternBackend`, `evalBgpBackend`,
`indexedDatasetBackend`): consumers go through `LawfulDataset.runSelect` /
`runAsk` or `LawfulStore`. A new use of an assumption therefore changes
`assumptions.txt` in the same PR, with a reason.

```
python3 -I tools/assumption-gate.py --list               # the gate on this tree
python3 -I tests/foundation/test_assumption_gate.py      # the gate's own tests
```

## Claims register (`claims.toml`)

https://github.com/danbri/factoidal-core/issues/1178 (P1) and
https://github.com/danbri/factoidal-core/issues/1179 (P2). The public claims of
Factoidal: each entry names a Lean theorem, the function it is about, what it
says, what it does not say, and its assumptions. A release note, hub page or
README says "proved" only for an entry here. The owner reviews this file, not
the proofs.

`tools/claims-gate.py` fails when a named theorem is missing, private, or in a
module no build root reaches, and when the statement of a theorem (or the text
of a definition in `spec_defs`) no longer has the recorded SHA-256. A change of
a statement therefore changes the register in the same commit. Proofs are free
to change. In CI (`verify-lean4.yml`) the gate also runs `#print axioms` for
each claim and fails on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

```
python3 -I tools/claims-gate.py                  # the gate on this tree
python3 -I tools/claims-gate.py --show ID        # statement and hashes of one claim
python3 -I tools/claims-gate.py --record ID      # record new hashes after review
python3 -I tests/foundation/test_claims_gate.py  # the gate's own tests
```
