/-
Wasm.Ops.ReasonDl — checked OWL consistency and OWL entailment.
Consistency reads the original default graph and answers only with a checked
model or a checked refutation. Entailment answers `false` only with a checked
countermodel. Each `true` answer requires a structural derivation or a checked
refutation of the premise.

Envelopes match `bin/npm-entry/entry_jsoo.ml`:

  owlIsConsistent(nquads, optsJson)
      -> {"ok":true,"consistent":true|false|null,"reason"?:"…"}
  owlEntails(premiseNquads, conclusionNquads, optsJson)
      -> {"ok":true,"entailed":true|false|null,
          "via":"closure"|"refutation","reason"?:"…"}

These two ops were in `Wasm/Ops/Reason.lean` until 2026-10-10. They moved
to their own module so that the core dispatch (`Wasm/CoreDispatch.lean`,
https://github.com/danbri/factoidal/issues/713 stage 4) serves the RDFS and
OWL 2 RL closures without importing the tableau refuter; only the full
dispatch (`Wasm/Dispatch.lean`) imports this module.

Targeted imports only — never the L4Factoidal umbrella (see
`Wasm/Abi.lean`'s import note).
-/
import Wasm.Ops.Support
import L4Factoidal.Dataflow.Reader
import Wasm.Ops.ReasonDlCertified
import L4Factoidal.Syntax.NQuadsFast
import L4Factoidal.OWL.AtomicEntailment
import L4Factoidal.OWL.AtomicGraphRefinement
import L4Factoidal.OWL.DirectProfile
import Wasm.Ops.FromDataset
import L4Factoidal.RDF.Rdf11Terms

namespace L4Wasm.Ops

open L4Factoidal.RDF
open L4Factoidal.Syntax
open L4Factoidal.JSON
open L4Factoidal.OWL

/-! ## Separate consistency and entailment assurance

Consistency uses the restricted AtomicDirect reader, the model checker
(`AtomicModel.checkModel_sound`) and the certificate checker
(`DirectCert.checkCertFuel_sound`) through ReasonDlCertified. Unsupported
syntax returns unknown with no unchecked fallback.

Entailment uses AtomicEntailment.assess for both answers. The JSON
theorem relates the actual field to AtomicModel.EntailmentMeaning.
Records: `docs/20261021-owl-public-boundary.md`,
https://github.com/danbri/factoidal/issues/960. -/

/-- The refutation budget: `optsJson` is `""` or `{"fuel":"<nat>"}`
(fuel a decimal STRING — a large budget can exceed JS's safe-integer
range, so it crosses the ABI as text, same as the F* entry). Default
20000, matching `entry_jsoo.ml`'s `owl_refute_fuel_of_opts`; any
unreadable opts document or fuel string falls back to the default. -/
def owlRefuteFuelOfOpts (optsJson : String) : Nat :=
  let defaultFuel := 20000
  if optsJson == "" then defaultFuel
  else
    match parseJson optsJson with
    | .error _ => defaultFuel
    | .ok root =>
      match root.getString? "fuel" with
      | some s => (s.toNat?).getD defaultFuel
      | none   => defaultFuel

/-- The refusal for a dataset with an RDF 1.2 term
(https://github.com/danbri/factoidal/issues/958). The verdicts below are OWL 2
Direct Semantics verdicts. The RDF graph is read as an OWL 2 ontology by OWL 2
Mapping to RDF Graphs (§3, Mapping from RDF Graphs to the Structural
Specification), which is stated on RDF 1.1 graphs and has no rule for a
triple term; the OWL 2 Direct Semantics has no interpretation of one. Design
record: `docs/designissues/2026-10-18-rdf12-terms-canon-and-closures.md`. -/
def owlDlRdf12Refusal (op : String) : String :=
  s!"{op}: the input holds an RDF 1.2 triple term or directional language-tagged "
  ++ "string; OWL 2 Mapping to RDF Graphs (section 3) and the OWL 2 Direct "
  ++ "Semantics define no rule for these terms "
  ++ "(https://github.com/danbri/factoidal/issues/958)"

def owlDlPunningReason : String :=
  "unsupported-punning: a class or property IRI is also used as an individual; "
  ++ "this combination is outside the public Direct Semantics profile "
  ++ "(indeterminate)"

/-- Checked consistency over the original default graph. Unsupported syntax,
rejected certificates and exhausted fuel return null. `opts.fuel` bounds the
model search and the certificate checker. -/
def owlIsConsistentParsed (ds : Dataset) (optsJson : String) : String :=
  (owlConsistencyJson ds (owlRefuteFuelOfOpts optsJson)).toString

/-- The actual string producer serializes a JSON object whose definitive
field satisfies the original-default-graph contract. JSON serialization and
external parsing remain separate artifact-test boundaries. -/
theorem owlIsConsistentParsed_certified (ds : Dataset) (optsJson : String) :
    ∃ response : Json,
      owlIsConsistentParsed ds optsJson = response.toString ∧
      L4Factoidal.OWL.AtomicDirect.Meaning ds.default (response.getBool? "consistent") := by
  exact ⟨owlConsistencyJson ds (owlRefuteFuelOfOpts optsJson), rfl,
    owlConsistencyJson_sound ds (owlRefuteFuelOfOpts optsJson)⟩

/-- `owlIsConsistent(nquads, optsJson)`. -/
def owlIsConsistent (nq optsJson : String) : String :=
  match L4Factoidal.Dataflow.readNQuadsText .rdf12 nq with
  | .error e => errJson (fmtParseError e)
  | .ok ds => owlIsConsistentParsed ds optsJson

/-- Conditional on the actual parser returning ds, the text entry point
serializes a justified verdict about ds.default. This is not a theorem
that the parser implements the complete N-Quads standard. -/
theorem owlIsConsistent_certified (nq optsJson : String) (ds : Dataset)
    (parsed : parseNQuadsFast nq .rdf12 = .ok ds) :
    ∃ response : Json,
      owlIsConsistent nq optsJson = response.toString ∧
      L4Factoidal.OWL.AtomicDirect.Meaning ds.default (response.getBool? "consistent") := by
  simpa only [owlIsConsistent, L4Factoidal.Dataflow.readNQuadsText_eq, parsed] using
    owlIsConsistentParsed_certified ds optsJson

#print axioms owlIsConsistentParsed_certified
#print axioms owlIsConsistent_certified

private def unknownEntailment (fuel : Nat) : CertifiedDecision.UnknownReason → String
  | .unsupported =>
      "incomplete-search: unsupported syntax in the premise or conclusion (indeterminate)"
  | .budgetExhausted =>
      s!"budget-out: entailment search exhausted fuel {fuel} (indeterminate)"
  | .certificateRejected =>
      "incomplete-search: no checked derivation or countermodel (indeterminate)"

/-- The public Direct Semantics path uses one regime for both answers.
Only the two original default graphs contribute logical premises. -/
def owlEntailsJson (dsP dsC : Dataset) (optsJson : String) : Json :=
  if !(dsP.isRdf11 && dsC.isRdf11) then
    .object [("ok", .bool false), ("error", .string (owlDlRdf12Refusal "owlEntails"))]
  else if DirectProfile.hasUnsupportedPunning (dsP.default ++ dsC.default) then
    .object [("ok", .bool true), ("entailed", .null), ("via", .string "closure"),
            ("reason", .string owlDlPunningReason)]
  else
    let fuel := owlRefuteFuelOfOpts optsJson
    match AtomicEntailment.assess dsP.default dsC.default fuel with
    | .closure _ _ _ =>
        .object [("ok", .bool true), ("entailed", .bool true), ("via", .string "closure")]
    | .contradiction _ _ _ =>
        .object [("ok", .bool true), ("entailed", .bool true), ("via", .string "refutation")]
    | .counterexample _ _ _ =>
        .object [("ok", .bool true), ("entailed", .bool false), ("via", .string "refutation"),
                ("reason", .string
                  ("countermodel: a checked finite model of the premise is not a model "
                   ++ "of the conclusion (OWL 2 Direct Semantics, admitted fragment)"))]
    | .unknown reason =>
        .object [("ok", .bool true), ("entailed", .null), ("via", .string "refutation"),
                ("reason", .string (unknownEntailment fuel reason))]

/-- Conformance to the admitted Direct fragment.
Says: a definite JSON field entails admission of both inputs and the
semantic judgement for that polarity.
Does not say: the fragment covers all OWL ontologies. -/
theorem owlEntailsJson_sound (dsP dsC : Dataset) (optsJson : String) :
    AtomicModel.EntailmentMeaning dsP.default dsC.default
      ((owlEntailsJson dsP dsC optsJson).getBool? "entailed") := by
  unfold owlEntailsJson
  split
  · exact True.intro
  split
  · exact True.intro
  dsimp only
  split
  · rename_i p c yes _
    exact ⟨p, c, yes⟩
  · rename_i p c contradiction _
    exact ⟨p, c, fun δ i σ model => False.elim (contradiction ⟨δ, i, σ, model⟩)⟩
  · rename_i p c no _
    exact ⟨p, c, no⟩
  · exact True.intro

/-- Conformance.
Says: a positive field requires admission and Direct entailment.
Does not say: every valid entailment receives a positive field. -/
theorem owlEntailsJson_true_sound (dsP dsC : Dataset) (optsJson : String)
    (reported : (owlEntailsJson dsP dsC optsJson).getBool? "entailed" = some true) :
    AtomicDirect.Accepted dsP.default ∧ AtomicDirect.Accepted dsC.default ∧
      AtomicModel.Entails dsP.default dsC.default := by
  have h := owlEntailsJson_sound dsP dsC optsJson
  rw [reported] at h
  exact h

/-- Conformance.
Says: a negative field requires admission and a failure of Direct entailment.
Does not say: the checker finds every countermodel. -/
theorem owlEntailsJson_false_sound (dsP dsC : Dataset) (optsJson : String)
    (reported : (owlEntailsJson dsP dsC optsJson).getBool? "entailed" = some false) :
    AtomicDirect.Accepted dsP.default ∧ AtomicDirect.Accepted dsC.default ∧
      ¬ AtomicModel.Entails dsP.default dsC.default := by
  have h := owlEntailsJson_sound dsP dsC optsJson
  rw [reported] at h
  exact h

/-- A definite field refers to the set of triples in the original
default graph. Admission remains a condition on the supplied document. -/
theorem owlConsistencyJson_graph (ds : Dataset) (fuel : Nat) {b : Bool}
    (reported : (owlConsistencyJson ds fuel).getBool? "consistent" = some b) :
    AtomicDirect.Accepted ds.default ∧
      (b = true ↔ AtomicGraph.Satisfiable (.ofList ds.default)) := by
  have h := owlConsistencyJson_sound ds fuel
  rw [reported] at h
  exact AtomicGraph.consistency_answer h

/-- Both polarities of a definite entailment field have a set-level
meaning, for the admitted fragment. A null field makes no claim. -/
theorem owlEntailsJson_graph (dsP dsC : Dataset) (optsJson : String) {b : Bool}
    (reported : (owlEntailsJson dsP dsC optsJson).getBool? "entailed" = some b) :
    AtomicDirect.Accepted dsP.default ∧ AtomicDirect.Accepted dsC.default ∧
      (b = true ↔ AtomicGraph.Entails (.ofList dsP.default) (.ofList dsC.default)) := by
  have h := owlEntailsJson_sound dsP dsC optsJson
  rw [reported] at h
  exact AtomicGraph.entailment_answer h

/-- Refinement of a definite result to the ontology-level specification.
The restricted RDF mapping and the admission condition are explicit.
The specification itself has no notion of inputs, fuel or JSON. -/
theorem owlConsistencyJson_direct (ds : Dataset) (fuel : Nat) {b : Bool}
    (reported : (owlConsistencyJson ds fuel).getBool? "consistent" = some b) :
    AtomicDirect.Accepted ds.default ∧
      (b = true ↔ Direct.Satisfiable (AtomicGraph.ontology (.ofList ds.default))) := by
  rw [← AtomicGraph.satisfiable_iff_direct]
  exact owlConsistencyJson_graph ds fuel reported

theorem owlEntailsJson_direct (dsP dsC : Dataset) (optsJson : String) {b : Bool}
    (reported : (owlEntailsJson dsP dsC optsJson).getBool? "entailed" = some b) :
    AtomicDirect.Accepted dsP.default ∧ AtomicDirect.Accepted dsC.default ∧
      (b = true ↔ Direct.Entails (AtomicGraph.ontology (.ofList dsP.default))
        (AtomicGraph.ontology (.ofList dsC.default))) := by
  rw [← AtomicGraph.entails_iff_direct]
  exact owlEntailsJson_graph dsP dsC optsJson reported

#print axioms owlConsistencyJson_direct
#print axioms owlEntailsJson_direct
#print axioms owlConsistencyJson_graph
#print axioms owlEntailsJson_graph
#print axioms owlEntailsJson_sound
#print axioms owlEntailsJson_true_sound
#print axioms owlEntailsJson_false_sound

def owlEntailsParsed (dsP dsC : Dataset) (optsJson : String) : String :=
  (owlEntailsJson dsP dsC optsJson).toString

/-- `owlEntails(premiseNquads, conclusionNquads, optsJson)`. -/
def owlEntails (premiseNq conclusionNq optsJson : String) : String :=
  match L4Factoidal.Dataflow.readNQuadsText .rdf12 premiseNq with
  | .error e => errJson (fmtParseError e)
  | .ok dsP =>
    match L4Factoidal.Dataflow.readNQuadsText .rdf12 conclusionNq with
    | .error e => errJson (fmtParseError e)
    | .ok dsC => owlEntailsParsed dsP dsC optsJson

/-- Refinement.
Says: the text operation serialises a checked verdict for the default
graphs of exactly the two datasets supplied by the parser.
Does not say: the N-Quads parser or external JSON decoder is correct. -/
theorem owlEntails_certified (premiseNq conclusionNq optsJson : String) (dsP dsC : Dataset)
    (p : parseNQuadsFast premiseNq .rdf12 = .ok dsP)
    (c : parseNQuadsFast conclusionNq .rdf12 = .ok dsC) :
    ∃ response : Json,
      owlEntails premiseNq conclusionNq optsJson = response.toString ∧
      AtomicModel.EntailmentMeaning dsP.default dsC.default (response.getBool? "entailed") := by
  refine ⟨owlEntailsJson dsP dsC optsJson, ?_, owlEntailsJson_sound dsP dsC optsJson⟩
  simp only [owlEntails, L4Factoidal.Dataflow.readNQuadsText_eq, p, c, owlEntailsParsed]

#print axioms owlEntails_certified

/-! ### The same ops over datasets the caller parsed (`FromDataset.lean`)

The command line's entries (issue 724). Each answers the envelope the text op
answers on the canonical N-Quads of its datasets, for every dataset. -/

def owlIsConsistentOf (ds : Dataset) (optsJson : String) : String :=
  withOpsDataset .rdf12 ds (fun d => owlIsConsistentParsed d optsJson)

theorem owlIsConsistentOf_eq (ds : Dataset) (optsJson : String) :
    owlIsConsistentOf ds optsJson = owlIsConsistent (Dataset.toCanonicalNQuads ds) optsJson := by
  unfold owlIsConsistentOf owlIsConsistent
  rw [withOpsDataset_eq]
  rw [L4Factoidal.Dataflow.readNQuadsText_eq]
  cases parseNQuadsFast (Dataset.toCanonicalNQuads ds) .rdf12 <;> rfl

def owlEntailsOf (dsP dsC : Dataset) (optsJson : String) : String :=
  withOpsDataset .rdf12 dsP (fun p => withOpsDataset .rdf12 dsC (fun c => owlEntailsParsed p c optsJson))

theorem owlEntailsOf_eq (dsP dsC : Dataset) (optsJson : String) :
    owlEntailsOf dsP dsC optsJson =
      owlEntails (Dataset.toCanonicalNQuads dsP) (Dataset.toCanonicalNQuads dsC) optsJson := by
  unfold owlEntailsOf owlEntails
  rw [withOpsDataset_eq]
  rw [L4Factoidal.Dataflow.readNQuadsText_eq]
  cases parseNQuadsFast (Dataset.toCanonicalNQuads dsP) .rdf12 with
  | error e => rfl
  | ok p =>
      simp only [withOpsDataset_eq, L4Factoidal.Dataflow.readNQuadsText_eq]
      cases parseNQuadsFast (Dataset.toCanonicalNQuads dsC) .rdf12 <;> rfl

/-! ### RDF 1.2 input (https://github.com/danbri/factoidal/issues/873) -/

#guard owlIsConsistent "<http://example.com/a> <http://example.com/says> <<( <http://example.com/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.com/C> )>> .\n<http://example.com/C> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.com/D> .\n<http://example.com/x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.com/C> .\n" "" == errJson (owlDlRdf12Refusal "owlIsConsistent")
#guard owlEntails "<http://example.com/a> <http://example.com/says> <<( _:b1 <http://example.com/p> <http://example.com/o> )>> .\n" "<http://example.com/a> <http://example.com/says> <<( _:b1 <http://example.com/p> <http://example.com/o> )>> .\n" "" == errJson (owlDlRdf12Refusal "owlEntails")
#guard owlIsConsistent "<http://example.com/x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.com/C> .\n" "" ==
  "{\"ok\":true,\"consistent\":true}"

/-! ### Public verdict regressions (npm 0.11.0 audit R10)
These are executable examples, not universal Direct Semantics proofs. -/

private def sameNq (a b : String) : String :=
  s!"<urn:{a}> <http://www.w3.org/2002/07/owl#sameAs> <urn:{b}> .\n"

private def differentNq (a b : String) : String :=
  s!"<urn:{a}> <http://www.w3.org/2002/07/owl#differentFrom> <urn:{b}> .\n"

#guard (owlIsConsistent (sameNq "a" "b" ++ differentNq "a" "b") "").startsWith
  "{\"ok\":true,\"consistent\":false"
#guard (owlIsConsistent (sameNq "a" "b" ++ differentNq "b" "a") "").startsWith
  "{\"ok\":true,\"consistent\":false"
#guard (owlIsConsistent (differentNq "a" "a") "").startsWith
  "{\"ok\":true,\"consistent\":false"
#guard (owlIsConsistent (sameNq "a" "b" ++ sameNq "b" "c" ++ differentNq "a" "c") "").startsWith
  "{\"ok\":true,\"consistent\":false"
#guard owlIsConsistent (sameNq "a" "b") "" == "{\"ok\":true,\"consistent\":true}"
#guard owlIsConsistent (differentNq "a" "b") "" == "{\"ok\":true,\"consistent\":true}"

private def punningNq : String :=
  "<urn:C> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n" ++
  "<urn:D> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n" ++
  sameNq "C" "D" ++
  "<urn:C> <http://www.w3.org/2002/07/owl#disjointWith> <urn:D> .\n" ++
  "<urn:x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <urn:C> .\n"

#guard (owlIsConsistent punningNq "").startsWith
  "{\"ok\":true,\"consistent\":null"
#guard (owlEntails punningNq "<urn:x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <urn:D> .\n" "").startsWith
  "{\"ok\":true,\"entailed\":null"
#guard (owlEntails "" "<urn:a> <urn:p> \"value\" .\n" "").startsWith
  "{\"ok\":true,\"entailed\":null"

/-! Annotation domains carry no Direct Semantics class assertion. An
additional assertion outside the reader's fragment must never cause the
producer to switch to RDF-Based reasoning. -/

private def typeNq (a c : String) : String :=
  s!"<urn:{a}> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <{c}> .\n"

private def subNq (c d : String) : String :=
  s!"<urn:{c}> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:{d}> .\n"

private def annotationNq : String :=
  "_:o <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Ontology> .\n" ++
  typeNq "a" "http://www.w3.org/2002/07/owl#NamedIndividual" ++
  typeNq "C" "http://www.w3.org/2002/07/owl#Class" ++
  typeNq "ann" "http://www.w3.org/2002/07/owl#AnnotationProperty" ++
  typeNq "p" "http://www.w3.org/2002/07/owl#ObjectProperty" ++
  "<urn:ann> <http://www.w3.org/2000/01/rdf-schema#domain> <urn:C> .\n" ++
  "<urn:a> <urn:ann> \"note\" .\n"

#guard (owlEntails annotationNq (typeNq "a" "urn:C") "").startsWith
  "{\"ok\":true,\"entailed\":false,\"via\":\"refutation\",\"reason\":\"countermodel:"
#guard (owlEntails (annotationNq ++ "<urn:a> <urn:p> <urn:a> .\n") (typeNq "a" "urn:C") "").startsWith
  "{\"ok\":true,\"entailed\":null"
#guard owlEntails (subNq "B" "C" ++ subNq "A" "B" ++ typeNq "a" "urn:A")
    (typeNq "a" "urn:C" ++ subNq "A" "C") "" ==
  "{\"ok\":true,\"entailed\":true,\"via\":\"closure\"}"
#guard (owlEntails (typeNq "a" "urn:A" ++ subNq "A" "B")
    (typeNq "a" "urn:B" ++ typeNq "a" "urn:C") "").startsWith
  "{\"ok\":true,\"entailed\":false"
#guard owlEntails (sameNq "a" "b" ++ differentNq "a" "b") (typeNq "x" "urn:C") "" ==
  "{\"ok\":true,\"entailed\":true,\"via\":\"refutation\"}"
#guard (owlEntails (sameNq "a" "b" ++ differentNq "a" "b") "<urn:x> <urn:p> <urn:y> .\n" "").startsWith
  "{\"ok\":true,\"entailed\":null"

/-! OWL 2 Direct Semantics §§2.2, 2.3.1, 2.3.6. Check both directions of
identity across assertions. Distinct names alone give no inequality. -/
namespace IdentityTests

private def aliases := sameNq "b" "a" ++ sameNq "c" "b"

private def yes (premise goal : String) : Bool :=
  (owlEntails premise goal "").startsWith "{\"ok\":true,\"entailed\":true"
private def no (premise goal : String) : Bool :=
  (owlEntails premise goal "").startsWith "{\"ok\":true,\"entailed\":false"

#guard yes aliases (sameNq "a" "c")
#guard yes (aliases ++ aliases) (sameNq "c" "a")
#guard yes (aliases ++ differentNq "a" "d") (differentNq "d" "c")
#guard yes (aliases ++ typeNq "a" "urn:A" ++ subNq "A" "B") (typeNq "c" "urn:B")
#guard no "" (sameNq "x" "y")
#guard no "" (differentNq "x" "y")
#guard no aliases (differentNq "a" "c")
#guard no (typeNq "a" "urn:A" ++ typeNq "b" "urn:B") (differentNq "a" "b")
#guard no (differentNq "a" "b" ++ differentNq "b" "c") (differentNq "a" "c")
#guard no aliases (sameNq "a" "c" ++ sameNq "c" "d")
#guard yes "" "<http://www.w3.org/2002/07/owl#Nothing> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:C> .\n"

private def restrictedNq (a p c : String) (inst : Bool) : String :=
  let rel := if inst then "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
             else "http://www.w3.org/2000/01/rdf-schema#subClassOf"
  s!"<urn:{a}> <{rel}> _:r .\n" ++
  "_:r <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Restriction> .\n" ++
  s!"_:r <http://www.w3.org/2002/07/owl#onProperty> <urn:{p}> .\n" ++
  s!"_:r <http://www.w3.org/2002/07/owl#someValuesFrom> <urn:{c}> .\n"

private def incl := subNq "B" "A" ++ restrictedNq "A" "p" "C" false ++ subNq "C" "D"
#guard yes incl (restrictedNq "B" "p" "D" false)
#guard yes (incl ++ aliases ++ typeNq "a" "urn:B") (restrictedNq "c" "p" "D" true)
#guard yes (aliases ++ restrictedNq "a" "p" "C" true ++ subNq "C" "D")
  (restrictedNq "c" "p" "D" true)
#guard no (incl ++ typeNq "a" "urn:B") (restrictedNq "a" "q" "D" true)

private def eqvNq (a b : String) : String :=
  s!"<urn:{a}> <http://www.w3.org/2002/07/owl#equivalentClass> <urn:{b}> .\n"

private def equiv := eqvNq "A" "B" ++ eqvNq "B" "C"

#guard yes equiv (eqvNq "C" "A")
#guard yes (subNq "A" "B" ++ subNq "B" "A") (eqvNq "A" "B")
#guard yes equiv (subNq "A" "C" ++ subNq "C" "A")
#guard yes (typeNq "x" "urn:C" ++ equiv) (typeNq "x" "urn:A")
#guard no (subNq "A" "B" ++ typeNq "x" "urn:B") (eqvNq "A" "B")
#guard owlIsConsistent equiv "" == "{\"ok\":true,\"consistent\":true}"
#guard (owlIsConsistent (equiv ++ typeNq "x" "urn:C" ++
    "<urn:A> <http://www.w3.org/2002/07/owl#equivalentClass> <http://www.w3.org/2002/07/owl#Nothing> .\n")
    "").startsWith "{\"ok\":true,\"consistent\":false"
#guard (owlIsConsistent "<urn:A> <http://www.w3.org/2002/07/owl#equivalentClass> _:x .\n"
    "").startsWith "{\"ok\":true,\"consistent\":null"

end IdentityTests

end L4Wasm.Ops
