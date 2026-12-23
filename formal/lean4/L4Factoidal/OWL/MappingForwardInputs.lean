/-
The five unannotated Functional Syntax premises used by the forward
mapping proofs. Only the structural trees are transcribed. See
third_party/testing/owl/all.rdf for the original documents.
-/
import L4Factoidal.OWL.Structure
import L4Factoidal.OWL.FloatingValues

namespace L4Factoidal.OWL.Mapping.ForwardData.Examples
open L4Factoidal.RDF Struct

def ex (s : String) : WfIri :=
  ⟨"http://example.org/" ++ s,by simp [isIri,String.isEmpty]⟩

def a := ex "a"
def p := ex "hasAge"
def dp := ex "dp"
def c := ex "A"
def ageClass := ex "Eighteen"
def meg := ex "Meg"
def children := ex "numberOfChildren"

def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
def single (s : String) : WfLiteral := ⟨⟨s,DS.Floating.Format.single.iri,none,none⟩,rfl⟩

def input (x q : WfIri) (axs : List Axiom) : Ontology where
  axioms := .declaration [] .namedIndividual x :: .declaration [] .dataProperty q :: axs

def age (w : WfLiteral) : Axiom := .classAssertion [] (.dataHasValue p w) (.named a)

def ages := input a p [.functionalDataProperty [] p,age (integer "18"),age (integer "19")]

def zeros (lit : String → WfLiteral) (s t : String) := input meg children
  [.dataPropertyAssertion [] children (.named meg) (lit s),
   .dataPropertyAssertion [] children (.named meg) (lit t),
   .functionalDataProperty [] children]

def wrongRange := input a p [.dataPropertyRange [] p (.datatype xsdInteger),
  age (Literal.string "aString")]

def exclusion (dest : WfIri) := input a p [.declaration [] .cls ageClass,
  .subClassOf [] (.dataHasValue p (integer "18")) (.cls ageClass),
  age (integer "18"),.classAssertion [] (.complement (.cls dest)) (.named a)]

def restrictions (q : WfIri) := input a dp [.declaration [] .cls c,
  .subClassOf [] (.cls c) (.dataAllValuesFrom [dp] (.datatype xsdString)),
  .subClassOf [] (.cls c) (.dataSomeValuesFrom [q] (.datatype xsdInteger)),
  .classAssertion [] (.cls c) (.named a)]

end L4Factoidal.OWL.Mapping.ForwardData.Examples
