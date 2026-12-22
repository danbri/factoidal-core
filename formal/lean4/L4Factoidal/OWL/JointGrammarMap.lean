/-
An explicit interpretation of the OWL 2 datatype parameters. The
pattern and XML languages are fragments. The contracts also allow
larger interpretations. The BCP 47 edition and the two RFC 4647
filtering policies are independent choices.
-/
import L4Factoidal.OWL.DirectLanguageTag
import L4Factoidal.OWL.DirectXmlContent
import L4Factoidal.OWL.JointXsdPattern

namespace L4Factoidal.OWL.JointFragments
open L4Factoidal.RDF DS RdfBased.JointDatatypes

/-- Local contracts on the external specifications. A more complete
interpretation can admit additional XML and pattern syntax. -/
structure Laws (o : Options) : Prop where
  content : XmlLiteral.Content.Included o.xml
  start : XmlLiteral.CanonicalStart o.xml
  expressions : XsdPattern.Interprets o.patterns.legal o.patterns.accepts

/-- One simultaneous witness. This does not implement either standard
in full. Tags and language filtering remain separate parameters. -/
def witness (o : Options) : Options :=
  { o with xml := XmlLiteral.Content.fragment, patterns := JointXsdPattern.witness }

theorem witness_laws (o : Options) : Laws (witness o) :=
  ⟨fun _ h => h,XmlLiteral.Content.canonical_start,XsdPattern.interprets⟩

variable {o : Options}

theorem Laws.supports (h : Laws o) : Supports o.patterns :=
  JointXsdPattern.supports h.expressions

/-- Instantiate all four fields. Use .rfc4646 for the September 2006
reference and .extended for the table in rdf:PlainLiteral §3. The
basic mode corresponds to the alternative illustrated in its example. -/
def parameters (v : Bcp47.Edition) (mode : PlainFacets.Filtering) : Options where
  tags := Strings.bcp47 v
  filtering := mode
  patterns := JointXsdPattern.witness
  xml := XmlLiteral.Content.fragment

theorem parameters_laws (v : Bcp47.Edition) (mode : PlainFacets.Filtering) :
    Laws (parameters v mode) :=
  witness_laws (parameters v mode)

theorem parameters_agree (mode : PlainFacets.Filtering) :
    parameters .rfc4646 mode = parameters .rfc5646 mode := by
  simp only [parameters,Strings.same_tags]

theorem realised : ∃ p : Options, Laws p :=
  ⟨parameters .rfc4646 .extended,parameters_laws _ _⟩

#print axioms witness_laws
#print axioms Laws.supports
#print axioms parameters_laws
#print axioms parameters_agree
#print axioms realised
end L4Factoidal.OWL.JointFragments
