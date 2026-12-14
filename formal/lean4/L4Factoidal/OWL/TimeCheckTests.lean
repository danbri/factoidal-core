/-
Executable controls for the time checks on structural OWL 2 axioms.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

A successful model or clash check supplies evidence for its own
conclusion. Neither check is required to settle every input.
-/
import L4Factoidal.OWL.TimeCheck

namespace L4Factoidal.OWL.TimeCheck.Tests
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Time

private def date (s : String) : WfLiteral := ⟨⟨s, dateTime, none, none⟩, rfl⟩
private def stamp (s : String) : WfLiteral := ⟨⟨s, dateTimeStamp, none, none⟩, rfl⟩
private def lo : WfIri := ⟨xsd "minInclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxInclusive", rfl⟩
private def above : WfIri := ⟨xsd "minExclusive", rfl⟩
private def below : WfIri := ⟨xsd "maxExclusive", rfl⟩
private def bound (g : WfIri) (b : WfLiteral) : DataRange := .restriction dateTime [(g,b)]
private def birth : WfIri := ⟨"urn:birthDate", rfl⟩
private def peter : Individual := .named ⟨"urn:Peter", rfl⟩
private def fact := Axiom.dataPropertyAssertion [] birth peter
private def functional := Axiom.functionalDataProperty [] birth
private def allIn (r : DataRange) := Axiom.classAssertion [] (.dataAllValuesFrom [birth] r) peter
private def someIn (r : DataRange) := Axiom.classAssertion [] (.dataSomeValuesFrom [birth] r) peter

/-! ## OWL 2 §4.7. Identity versus comparison -/

private def est := date "1956-06-25T04:00:00-05:00"
private def cet := date "1956-06-25T10:00:00+01:00"
private def birthDates := [functional, fact est, fact cet]

-- One instant with two offsets violates functionality. DataOneOf
-- uses the same value identity as functionality.
#guard clash birthDates
#guard !model birthDates
#guard !clash [fact est, fact cet]
#guard test est (.oneOf [cet]) == some false
#guard test est (bound lo cet) == some true
#guard test est (bound hi cet) == some true
#guard test est (bound above cet) == some false
#guard test est (bound below cet) == some false
#guard model [functional, fact est, allIn (.restriction dateTime [(lo,cet),(hi,cet)])]

private def january := bound lo (date "1956-01-01T04:00:00-05:00")
#guard test est january == some true
#guard test cet january == some true
#guard test (date "1956-01-01T10:00:00Z") january == some true
#guard test (date "1956-01-01T10:00:00") january == some false
#guard clash [fact (date "1956-01-01T10:00:00"), .dataPropertyRange [] birth january]

/-! ## Missing timezone at the exact fourteen-hour boundary -/

private def wall := date "2000-01-01T00:00:00"
private def early := date "1999-12-31T10:00:00Z"
private def late := date "2000-01-01T14:00:00Z"
private def earlier := date "1999-12-31T09:59:59.9999999999Z"
private def later := date "2000-01-01T14:00:00.0000000001Z"

-- Equality under one imputation does not suffice for an inclusive
-- bound. A strict inequality under both imputations suffices.
#guard test wall (bound lo early) == some false
#guard test wall (bound hi late) == some false
#guard test early (bound hi wall) == some false
#guard test late (bound lo wall) == some false
#guard test wall (bound above earlier) == some true
#guard test wall (bound below later) == some true
#guard test earlier (bound below wall) == some true
#guard test later (bound above wall) == some true
#guard test wall (bound lo wall) == some true
#guard test wall (bound hi wall) == some true

/-! ## dateTimeStamp shares offset-bearing dateTime values -/

private def utc := stamp "2000-01-01T00:00:00Z"
private def rolled := date "1999-12-31T24:00:00.000-00:00"
#guard test utc (.datatype dateTime) == some true
#guard test rolled (.datatype dateTimeStamp) == some true
#guard test wall (.datatype dateTimeStamp) == some false
#guard test wall (.datatype dateTime) == some true
#guard test utc (.oneOf [rolled]) == some true
#guard test utc (.oneOf [wall]) == some false
#guard test utc (.restriction dateTimeStamp [(lo,rolled)]) == some true
#guard model [functional, fact utc, fact rolled]
#guard !clash [functional, fact utc, fact rolled]
#guard clash [fact wall, allIn (.datatype dateTimeStamp)]
#guard model [someIn (.oneOf [wall,utc]), allIn (.datatype dateTimeStamp)]
#guard !clash [someIn (.oneOf [wall,utc]), allIn (.datatype dateTimeStamp)]

/-! ## Invalid constraints and unsupported inputs -/

private def integer : WfLiteral := ⟨⟨"1", xsdInteger, none, none⟩, rfl⟩
private def patternFacet : WfIri := ⟨xsd "pattern", rfl⟩
private def invalid := date "1900-02-29T00:00:00Z"
private def mixed := DataRange.restriction dateTime [(lo,early),(hi,integer)]
#guard (test invalid (.datatype dateTime)).isNone
#guard (test (stamp "2000-01-01T00:00:00") (.datatype dateTime)).isNone
#guard (test integer (.datatype dateTime)).isNone
#guard (test utc (.datatype xsdInteger)).isNone
#guard (test utc (.oneOf [utc,integer])).isNone
#guard (test utc mixed).isNone
#guard (test utc (bound lo invalid)).isNone
#guard (test utc (bound patternFacet early)).isNone
#guard (test utc (.restriction dateTimeStamp [(hi,wall)])).isNone
#guard !clash [fact utc, allIn mixed]
#guard !model [fact utc, allIn mixed]

/-! ## Existence versus universal restrictions -/

private def emptyRange := DataRange.restriction dateTime [(above,utc),(hi,utc)]
#guard model [allIn emptyRange]
#guard !clash [allIn emptyRange]
#guard !model [someIn emptyRange]
#guard !model [fact utc, allIn emptyRange]
#guard clash [fact utc, allIn emptyRange]
#guard !clash [.classAssertion [] (.dataMinCard 0 birth (some (.oneOf [utc]))) peter,
  allIn emptyRange]
#guard clash [.classAssertion [] (.dataMinCard 1 birth (some (.oneOf [utc]))) peter,
  allIn emptyRange]

/-! ## Date-time restriction cases in the OWL 2 test suite -/

private def person := ClassExpr.cls ⟨"urn:Person", rfl⟩
private def member := Axiom.classAssertion [] person peter
private def requires := Axiom.subClassOf [] person
private def limit := date "2008-10-08T20:44:11.656+01:00"
private def consistent := [member,
  requires (.dataSomeValuesFrom [birth] (bound lo limit)),
  requires (.dataAllValuesFrom [birth] (bound hi limit))]
private def contradictory := [member,
  requires (.dataHasValue birth (date "2007-10-08T20:44:11.656+01:00")),
  requires (.dataAllValuesFrom [birth] (.restriction dateTime
    [(lo,date "2008-07-08T20:44:11.656+01:00"), (hi,limit)]))]

#guard model consistent
#guard !clash consistent
#guard !model contradictory
#guard clash contradictory
#guard !clash contradictory.tail

/-! ## Direct Semantics conclusions, checked by kernel reduction

Each statement quantifies over every vocabulary whose datatype map
agrees with the specified interpretation of the two time datatypes.
-/
variable {V : Type} {D : DS.DatatypeMap V} {e : Value → V}
    (v : DS.Vocabulary D) (laws : Agrees D e)
include laws

theorem birthDates_inconsistent : ¬ DS.Satisfiable v (fun a => a ∈ birthDates) :=
  clash_sound v laws (by decide +kernel)

theorem inclusive_witness : DS.Satisfiable v (fun a => a ∈ consistent) :=
  model_sound v laws (by decide +kernel)

theorem incompatible_bounds : ¬ DS.Satisfiable v (fun a => a ∈ contradictory) :=
  clash_sound v laws (by decide +kernel)

#print axioms birthDates_inconsistent
#print axioms inclusive_witness
#print axioms incompatible_bounds

end L4Factoidal.OWL.TimeCheck.Tests
