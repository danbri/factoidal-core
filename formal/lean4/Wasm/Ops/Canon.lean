/-
Wasm.Ops.Canon — canonicalizeToNQuads.

Envelope matches `bin/npm-entry/entry_jsoo.ml`:

  canonicalizeToNQuads(nquads)
    -> {"ok":true,"nquads":"…"} | {"ok":false,"error":"…"}

RDFC-1.0 canonical labels + code-point sort, via
`L4Factoidal.RDF.Canonical.canonicalize` (SHA-256, the default the
spec's §4.4 note 2 names). A run that hits the §4.4 excessive-calls
abort returns the error envelope — never the un-canonicalised
fallback dressed up as an answer.

Targeted imports only — never the L4Factoidal umbrella (see
`Wasm/Abi.lean`'s import note).
-/
import Wasm.Ops.Support
import L4Factoidal.Dataflow.Reader
import L4Factoidal.Syntax.NQuads
import L4Factoidal.RDF.Canonical
import L4Factoidal.Syntax.NQuadsFast
import Wasm.Ops.FromDataset
import L4Factoidal.RDF.Rdf11Terms

namespace L4Wasm.Ops

open L4Factoidal.RDF
open L4Factoidal.Syntax
open L4Factoidal.JSON

/-! ### The limit (https://github.com/danbri/factoidal-core/issues/1565)

Every shipped canonicalize surface stops after
`Canonical.shippedHndqLimit` (1,000) calls of Hash N-Degree Quads unless the
caller gives a limit: the optional last argument of the ops
(`canonicalizeToNQuads`, `datasetCanonicalize`, `datasetCanonicalHash`), the
npm option `maxHndqCalls`, the CLI option `--max-hndq-calls`. Owner,
2026-12-09: "Low default limit". Before this change the surfaces used
`defaultHndqBudget` (1,000,000) and the W3C poison clique (`test074`) ran
25 s and was answered. -/

/-- The refusal when the limit is spent: names the limit, the reason and how
to raise it. -/
def canonLimitRefusal (op : String) (limit : Nat) : String :=
  s!"{op}: RDFC-1.0 section 4.4: stopped after {limit} calls of Hash N-Degree Quads "
  ++ "(the limit); the input may be a poison graph. To canonicalise a graph that "
  ++ "needs more, raise the limit: npm option maxHndqCalls, CLI option "
  ++ "--max-hndq-calls N, or the last argument of the op"

/-- The optional limit argument: no argument or an empty string is the default
limit; otherwise decimal digits for a number of at least 1. Any other text is
an error, never a silent default. -/
def canonLimitArg (s : String) : Except String Nat :=
  if s.isEmpty then .ok L4Factoidal.RDF.Canonical.shippedHndqLimit
  else if s.all Char.isDigit then
    match s.toNat? with
    | some n => if n ≥ 1 then .ok n else .error "the limit of Hash N-Degree Quads calls must be at least 1"
    | none => .error s!"limit '{s}' is not a whole number"
  else .error s!"limit '{s}' is not a whole number"

#guard canonLimitArg "" == .ok 1000
#guard canonLimitArg "5000" == .ok 5000
#guard (canonLimitArg "0").toOption == none
#guard (canonLimitArg "-3").toOption == none
#guard (canonLimitArg "1e6").toOption == none

/-- The `canonicalizeToNQuads` envelope over an ALREADY-PARSED dataset, under
`limit` calls of Hash N-Degree Quads. -/
def canonicalizeParsedWith (limit : Nat) (ds : Dataset) : String :=
  let r := L4Factoidal.RDF.Canonical.canonicalizeBudget ds .sha256 limit
  if r.aborted then
    errJson (canonLimitRefusal "canonicalizeToNQuads" limit)
  else
    okWith [("nquads", .string r.nquads)]

/-- `canonicalizeParsedWith` at the default limit. -/
def canonicalizeParsed (ds : Dataset) : String :=
  canonicalizeParsedWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

/-- The refusal for a dataset with an RDF 1.2 term
(https://github.com/danbri/factoidal/issues/957). RDFC-1.0 (W3C
Recommendation, 21 May 2024) is stated on RDF 1.1 datasets (§1, §4); its
hashing algorithms (§4.6 Hash First Degree Quads, §4.8 Hash N-Degree Quads)
have no rule for a blank node inside a triple term, and the W3C rdf-canon
test suite (`tests/manifest.ttl`, 86 rdfc10 cases) has no case with a triple
term. Design record:
`docs/designissues/2026-10-18-rdf12-terms-canon-and-closures.md`. -/
def canonRdf12Refusal : String :=
  "canonicalizeToNQuads: the input holds an RDF 1.2 triple term or directional "
  ++ "language-tagged string; RDFC-1.0 (W3C Recommendation 2024, sections 4.6 "
  ++ "and 4.8) defines canonical labels for RDF 1.1 datasets only and has no rule "
  ++ "for these terms (https://github.com/danbri/factoidal/issues/957)"

/-- Canonicalise an RDF 1.1 dataset; refuse a dataset with an RDF 1.2 term
with the message that names the missing rule. -/
def canonicalizeCheckedWith (limit : Nat) (ds : Dataset) : String :=
  if ds.isRdf11 then canonicalizeParsedWith limit ds else errJson canonRdf12Refusal

/-- `canonicalizeCheckedWith` at the default limit. -/
def canonicalizeChecked (ds : Dataset) : String :=
  canonicalizeCheckedWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

/-- `canonicalizeToNQuads(nquads[, limit])` under `limit`. The text is read in
RDF 1.2 mode so that an RDF 1.2 term gives the refusal above, not a parse
error. -/
def canonicalizeToNQuadsWith (limit : Nat) (nq : String) : String :=
  match L4Factoidal.Dataflow.readNQuadsText .rdf12 nq with
  | .error e => errJson (fmtParseError e)
  | .ok ds => canonicalizeCheckedWith limit ds

/-- `canonicalizeToNQuads(nquads)`: the default limit. -/
def canonicalizeToNQuads (nq : String) : String :=
  canonicalizeToNQuadsWith L4Factoidal.RDF.Canonical.shippedHndqLimit nq

/-- The op `canonicalizeToNQuads(nquads, limit)`: the limit text is
`canonLimitArg`'s. -/
def canonicalizeToNQuadsArg (nq limitText : String) : String :=
  match canonLimitArg limitText with
  | .ok n => canonicalizeToNQuadsWith n nq
  | .error e => errJson s!"canonicalizeToNQuads: {e}"

/-- `canonicalizeToNQuadsWith` over a dataset the caller parsed
(`FromDataset.lean`, issue 724): the envelope the text op answers on the
dataset's canonical N-Quads, for every dataset. -/
def canonicalizeOfWith (limit : Nat) (ds : Dataset) : String :=
  withOpsDataset .rdf12 ds (canonicalizeCheckedWith limit)

/-- `canonicalizeOfWith` at the default limit. -/
def canonicalizeOf (ds : Dataset) : String :=
  canonicalizeOfWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

theorem canonicalizeOfWith_eq (limit : Nat) (ds : Dataset) :
    canonicalizeOfWith limit ds =
      canonicalizeToNQuadsWith limit (Dataset.toCanonicalNQuads ds) := by
  unfold canonicalizeOfWith canonicalizeToNQuadsWith
  rw [withOpsDataset_eq]
  rw [L4Factoidal.Dataflow.readNQuadsText_eq]
  cases parseNQuadsFast (Dataset.toCanonicalNQuads ds) .rdf12 <;> rfl

theorem canonicalizeOf_eq (ds : Dataset) :
    canonicalizeOf ds = canonicalizeToNQuads (Dataset.toCanonicalNQuads ds) :=
  canonicalizeOfWith_eq _ ds

/-! ### RDF 1.2 input (https://github.com/danbri/factoidal/issues/873)

A triple term, with or without a blank node inside it, gives the refusal; an
RDF 1.1 dataset is canonicalised as before. -/

#guard canonicalizeToNQuads "<http://example.com/a> <http://example.com/says> <<( <http://example.com/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.com/C> )>> .\n<http://example.com/C> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.com/D> .\n<http://example.com/x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.com/C> .\n" == errJson canonRdf12Refusal
#guard canonicalizeToNQuads "<http://example.com/a> <http://example.com/says> <<( _:b1 <http://example.com/p> <http://example.com/o> )>> .\n" == errJson canonRdf12Refusal
#guard (canonicalizeToNQuads "_:x <http://example.com/p> <http://example.com/o> .\n").startsWith
  "{\"ok\":true"

/-! ### The canonical hash (https://github.com/danbri/factoidal/issues/1040)

The SHA-256 of the RDFC-1.0 canonical N-Quads document, as lowercase hex:
`Dataset.canonicalHash` of `RDF/Canonical.lean`, the `canonicalHash` of the
rdf-canonize implementations. The digest is computed in Lean
(`Crypto.hashHex`), never by the host. The same two refusals as
`canonicalizeChecked` apply: the §4.4 excessive-calls abort and an RDF 1.2
term. -/

/-- The `{"ok":true,"hash":…,"algorithm":"sha256"}` envelope over an
ALREADY-PARSED dataset, under `limit` calls of Hash N-Degree Quads. -/
def canonicalHashParsedWith (limit : Nat) (ds : Dataset) : String :=
  let r := L4Factoidal.RDF.Canonical.canonicalizeBudget ds .sha256 limit
  if r.aborted then
    errJson (canonLimitRefusal "datasetCanonicalHash" limit)
  else
    okWith [("hash", .string (L4Factoidal.Crypto.hashHex .sha256 r.nquads)),
            ("algorithm", .string "sha256")]

/-- `canonicalHashParsedWith` at the default limit. -/
def canonicalHashParsed (ds : Dataset) : String :=
  canonicalHashParsedWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

/-- When the run under `limit` does not abort, the hash is the SHA-256 of the
canonical N-Quads that the same run wrote. -/
theorem canonicalHashParsedWith_eq (limit : Nat) (ds : Dataset)
    (h : (L4Factoidal.RDF.Canonical.canonicalizeBudget ds .sha256 limit).aborted = false) :
    canonicalHashParsedWith limit ds =
      okWith [("hash", .string (L4Factoidal.Crypto.hashHex .sha256
                (L4Factoidal.RDF.Canonical.canonicalizeBudget ds .sha256 limit).nquads)),
              ("algorithm", .string "sha256")] := by
  simp [canonicalHashParsedWith, h]

/-- At `defaultHndqBudget`, when the run does not abort, the hash is
`Dataset.canonicalHash`. Says: the op and `Dataset.canonicalHash` agree at
that budget. Does not say: they agree at `shippedHndqLimit`; that needs the
theorem that a run which does not abort gives the same result under any
larger budget, which is not proved. -/
theorem canonicalHashParsedWith_default_eq (ds : Dataset)
    (h : (L4Factoidal.RDF.Canonical.canonicalize ds).aborted = false) :
    canonicalHashParsedWith L4Factoidal.RDF.Canonical.defaultHndqBudget ds =
      okWith [("hash", .string (ds.canonicalHash .sha256)), ("algorithm", .string "sha256")] := by
  rw [L4Factoidal.RDF.Canonical.canonicalize_eq_budget] at h
  simp [canonicalHashParsedWith, h, Dataset.canonicalHash, Dataset.canonicalNQuads,
        L4Factoidal.RDF.Canonical.canonicalize_eq_budget]

/-- The canonical hash of an RDF 1.1 dataset; the RDF 1.2 refusal otherwise. -/
def canonicalHashCheckedWith (limit : Nat) (ds : Dataset) : String :=
  if ds.isRdf11 then canonicalHashParsedWith limit ds else errJson canonRdf12Refusal

/-- `canonicalHashCheckedWith` at the default limit. -/
def canonicalHashChecked (ds : Dataset) : String :=
  canonicalHashCheckedWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

/-- The canonical hash over a dataset the caller holds, read through its
canonical N-Quads as `canonicalizeOf` reads it, so the hash is the SHA-256
of the text `canonicalizeOf` answers. -/
def canonicalHashOfWith (limit : Nat) (ds : Dataset) : String :=
  withOpsDataset .rdf12 ds (canonicalHashCheckedWith limit)

/-- `canonicalHashOfWith` at the default limit. -/
def canonicalHashOf (ds : Dataset) : String :=
  canonicalHashOfWith L4Factoidal.RDF.Canonical.shippedHndqLimit ds

-- Two blank nodes, one edge. RDFC-1.0 labels the object `_:c14n0`, so the
-- canonical document is
-- `_:c14n1 <http://example.org/vocab#p> _:c14n0 .\n`; the digest is pinned from
-- `printf '_:c14n1 <http://example.org/vocab#p> _:c14n0 .\n' | shasum -a 256`,
-- outside Lean, so this also checks `Crypto.hashHex`.
#guard match L4Factoidal.Dataflow.readNQuadsText .rdf12 "_:b0 <http://example.org/vocab#p> _:b1 .\n" with
  | .ok ds => canonicalHashParsed ds ==
      okWith [("hash", .string "cb9ef7ede80f8b417cbd81fd6e6c63f88db6973087b4f638e69e94d8891b6e25"),
              ("algorithm", .string "sha256")]
  | .error _ => false

/-! ### The limit, tested

A 6-node clique of blank nodes (every node linked to every other) needs more
than 1,000 calls; a limit of 1,000,000 canonicalises it. The refusal names the
limit and the way to raise it. -/

/-- A clique of `n` blank nodes: `_:bi <p> _:bj` for every `i ≠ j`. -/
private def cliqueText (n : Nat) : String :=
  String.join ((List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i == j then none else some s!"_:b{i} <http://example.org/p> _:b{j} .\n")

#guard canonicalizeToNQuads (cliqueText 6) ==
  errJson (canonLimitRefusal "canonicalizeToNQuads" 1000)
#guard (canonicalizeToNQuadsArg (cliqueText 6) "1000000").startsWith "{\"ok\":true"
#guard canonicalizeToNQuadsArg (cliqueText 6) "x" ==
  errJson "canonicalizeToNQuads: limit 'x' is not a whole number"
-- A small input is answered under the default limit, as before.
#guard (canonicalizeToNQuads (cliqueText 2)).startsWith "{\"ok\":true"
#guard (canonLimitRefusal "canonicalizeToNQuads" 1000).contains "--max-hndq-calls"

end L4Wasm.Ops
