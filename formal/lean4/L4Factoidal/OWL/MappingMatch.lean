/-
Finite pattern proposals for OWL 2 Mapping to RDF Graphs §3.
The subtype certifies the production and the triples required by it.
The caller separately checks their presence in the current graph.
-/
import L4Factoidal.OWL.MappingExpressions

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct

abbrev ClassMatch (a : Assignments) (b : BNodeId) :=
  Σ c : ClassExpr, {ts : List Triple // ClassRule a b c (.ofList ts)}

abbrev DataMatch (a : Assignments) (b : BNodeId) (xs : List Triple) :=
  Σ d : DataRange, {ts : List Triple // DataRule a b d (.ofList ts) (.ofList xs)}

/-- Only proposes an operand. A competing value must still be
accounted for before the mapping can succeed. -/
def first (xs : List Triple) (s : Subject) (p : WfIri) : Option Term :=
  (xs.find? fun t => t.s == s && t.p == p).map Triple.o

def subject (xs : List Triple) (s : Subject) (p : WfIri) : Option Subject :=
  (first xs s p).bind Term.toSubject?

theorem ofList_cons (t : Triple) (ts : List Triple) :
    GraphDen.ofList (t :: ts) = {t} ∪ GraphDen.ofList ts :=
  GraphDen.ext fun _ => List.mem_cons

theorem ofList_one (t : Triple) : GraphDen.ofList [t] = {t} := by
  apply GraphDen.ext
  intro u
  simp

end L4Factoidal.OWL.Mapping.Match
