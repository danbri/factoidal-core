/-
Seven Functional-Style Syntax premises using DatatypeRestriction from
third_party/testing/owl/all.rdf. These transcriptions preserve the order
of the axioms, facet pairs and DataOneOf operands. The written prefix
declarations are checked separately from the structural objects.
-/
import L4Factoidal.OWL.MappingForwardInputs
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.PatternSemantics
import L4Factoidal.OWL.TimeLexical

namespace L4Factoidal.OWL.Mapping.ForwardFacetInputs
open L4Factoidal.RDF Struct ForwardData.Examples
open DS.Numeric (minInclusive maxInclusive)

def dp1 := ex "dp1"
def dp2 := ex "dp2"
def time (s : String) : WfLiteral := ⟨⟨s,DS.Time.dateTime,none,none⟩,rfl⟩

private def declareClass : Axiom := .declaration [] .cls c
private def member : Axiom := .classAssertion [] (.cls c) (.named a)
private def someValues (q : WfIri) (r : DataRange) : Axiom :=
  .subClassOf [] (.cls c) (.dataSomeValuesFrom [q] r)
private def allValues (q : WfIri) (r : DataRange) : Axiom :=
  .subClassOf [] (.cls c) (.dataAllValuesFrom [q] r)

def bounds (q dt : WfIri) (lo hi : WfLiteral) : Ontology := input a dp [
  declareClass,
  someValues dp (.restriction dt [(minInclusive,lo)]),
  allValues q (.restriction dt [(maxInclusive,hi)]),
  member]

-- datatype-restriction-min-max-inconsistency
def minMax : Ontology := bounds dp xsdInteger (integer "18") (integer "10")

-- Consistent-dateTime
def consistentDate : Ontology :=
  let endpoint := time "2008-10-08T20:44:11.656+01:00"
  bounds dp DS.Time.dateTime endpoint endpoint

def dates (q : WfIri) (value lo hi : WfLiteral) : Ontology := input a dp [
  declareClass,
  .subClassOf [] (.cls c) (.dataHasValue dp value),
  allValues q (.restriction DS.Time.dateTime [(minInclusive,lo),(maxInclusive,hi)]),
  member]

-- Contradicting-dateTime-restrictions
def contradictingDate : Ontology :=
  dates dp (time "2007-10-08T20:44:11.656+01:00") (time "2008-07-08T20:44:11.656+01:00")
    (time "2008-10-08T20:44:11.656+01:00")

def lists (q : WfIri) (lo : WfLiteral) : Ontology := input a dp [
  declareClass,
  allValues dp (.oneOf [integer "3",integer "4"]),
  allValues dp (.oneOf [integer "2",integer "3"]),
  someValues q (.restriction xsdInteger [(minInclusive,lo)]),
  member]

-- Contradicting datatype Restrictions
def contradictingLists : Ontology := lists dp (integer "4")

def disjoint (q dt : WfIri) (values : List WfLiteral)
    (facets : List (WfIri × WfLiteral)) : Ontology :=
  input a dp1 ([.declaration [] .dataProperty dp2,declareClass,
    .disjointDataProperties [] [dp1,dp2]] ++
    values.map (fun w => .dataPropertyAssertion [] dp1 (.named a) w) ++
    [someValues q (.restriction dt facets),member])

-- consistent-dataproperty-disjointness
def consistentDisjoint : Ontology := disjoint dp2 xsdInteger [integer "10"]
  [(minInclusive,integer "18"),(maxInclusive,integer "18")]

-- Inconsistent Disjoint Dataproperties
def inconsistentDisjoint : Ontology := disjoint dp2 xsdInteger [integer "10"]
  [(minInclusive,integer "10"),(maxInclusive,integer "10")]

-- Inconsistent String Pattern with Disjoint Dataproperties
def patternDisjoint : Ontology :=
  disjoint dp2 xsdString [Literal.string "ab",Literal.string "ac"]
    [(DS.Pattern.iri,Literal.string "a(b|c)")]

end L4Factoidal.OWL.Mapping.ForwardFacetInputs
