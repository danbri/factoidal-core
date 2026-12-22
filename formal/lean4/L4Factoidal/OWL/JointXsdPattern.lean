/-
OWL 2 Structural Specification §§4.3, 4.6 and XSD 1.1 Part 2 Appendix G.
The joint datatype map may have any XSD pattern language extending the
grammar in DirectXsdPattern. This bridge uses no pattern reader.
-/
import L4Factoidal.OWL.DirectXsdPattern
import L4Factoidal.OWL.RdfBased.JointPatterns

namespace L4Factoidal.OWL.JointXsdPattern
open DS RdfBased.JointDatatypes

/-- Every interpretation of the grammar supports all legal forms
required by the OWL pattern client. -/
theorem supports {p : AnyUri.Patterns} (h : XsdPattern.Interprets p.legal p.accepts) :
    Supports p where
  legal _ ok := (h (XsdPattern.translate ok)).1
  agreement _ ok := (h (XsdPattern.translate ok)).2

/-- A witness based on the grammar alone. It deliberately leaves
numeric quantities, backslash escapes and bracketed classes outside
its domain. -/
def witness : AnyUri.Patterns where
  legal := XsdPattern.Legal
  accepts := XsdPattern.Matches
  text := by
    rintro _ ⟨_,d⟩
    exact d.xml
  inhabited := ⟨"",_,.single .empty⟩

theorem witness_supports : Supports witness :=
  supports XsdPattern.interprets

/-- This discharges the pattern component of the Direct Semantics
datatype map for any extension of the grammar. -/
noncomputable def laws (o : Options)
    (h : XsdPattern.Interprets o.patterns.legal o.patterns.accepts) :
    Pattern.Laws (direct o) :=
  patterns o (supports h)

#print axioms supports
#print axioms witness_supports
#print axioms laws
end L4Factoidal.OWL.JointXsdPattern
