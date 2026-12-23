/-
Four Functional-Style Syntax premises from third_party/testing/owl/all.rdf.
Only the structural trees are transcribed. The prefix declarations and
their admissibility are separate questions. DataOneOf operands retain
the written order and the original literal datatypes.
-/
import L4Factoidal.OWL.MappingForwardInputs
import L4Factoidal.OWL.NumericSpaces
import L4Factoidal.OWL.Vocabulary

namespace L4Factoidal.OWL.Mapping.ForwardLists.Examples
open L4Factoidal.RDF Struct ForwardData.Examples

def unsignedInt (s : String) : WfLiteral := ⟨⟨s,RL.xsdUnsignedInt,none,none⟩,rfl⟩
def int (s : String) : WfLiteral := ⟨⟨s,RL.xsdIntIri,none,none⟩,rfl⟩
def short (s : String) : WfLiteral := ⟨⟨s,RL.xsdShort,none,none⟩,rfl⟩

private def premise (axs : List Axiom) : Ontology :=
  input a dp (.declaration [] .cls c :: axs)

private def allValues (range : DataRange) : Axiom :=
  .subClassOf [] (.cls c) (.dataAllValuesFrom [dp] range)

private def member : Axiom := .classAssertion [] (.cls c) (.named a)

def filler (q : WfIri) (w : WfLiteral) : Ontology := premise [
  allValues (.datatype RL.xsdByte),
  member,
  .classAssertion [] (.dataSomeValuesFrom [q] (.oneOf [w])) (.named a)]

-- Inconsistent Byte Filler
def byteFiller : Ontology := filler dp (integer "6542145")

def alternatives (q : WfIri) (values : List WfLiteral) (blocked : WfLiteral) : Ontology :=
  premise [
    allValues (.datatype DS.Numeric.realIRI),
    .subClassOf [] (.cls c) (.dataSomeValuesFrom [dp] (.oneOf values)),
    member,
    .negativeDataPropertyAssertion [] q (.named a) blocked]

-- Minus Infinity is not in owl:real
def infinities : Ontology :=
  alternatives dp [single "-INF",integer "-0"] (unsignedInt "0")

def overlap (q : WfIri) (left right blocked : List WfLiteral) : Ontology :=
  premise [
    allValues (.oneOf left),
    allValues (.oneOf right),
    member,
    .classAssertion [] (.dataSomeValuesFrom [q] (.complement (.oneOf blocked))) (.named a)]

-- true  — Different types in Datatype Restrictions and Complement
-- false — Inconsistent Data Complement with the Restrictions
def excluded (mixed : Bool) : Ontology :=
  overlap dp [integer "3",if mixed then int "4" else integer "4"]
    [if mixed then short "2" else integer "2",integer "3"] [integer "3"]

end L4Factoidal.OWL.Mapping.ForwardLists.Examples
