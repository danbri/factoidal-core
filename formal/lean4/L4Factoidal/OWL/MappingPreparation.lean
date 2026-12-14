/-
OWL 2 Mapping to RDF Graphs §3.1.2 and §§3.2.1–3.2.3, Tables 4–10.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The graph is supplied after §3.1.1 includes, with a single blank-node
scope. The imported declarations are the union from all directly and
indirectly imported documents, as in Structural §3.6, CP 3.1.
-/
import L4Factoidal.OWL.MappingHeader
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.MappingAnnotations

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

/-- The header is removed before OWL 1 compatibility rewrites. Table 7
declarations, Table 8 reification nodes and Table 9 assignments use that
rewritten graph. Table 10 consumes triples and records annotations.
A run can still leave triples that no later mapping rule accepts. -/
structure Prepared (g : GraphDen) (imported : Declarations) (h : Header) (t : ANN.State) : Prop where
  unique : Header.Unique g h
  compatible : Compatible (AllDecl (declarationResidual (h.residual g)) imported)
  run : ANN.Run (AllDecl (declarationResidual (h.residual g)) imported .annotationProperty)
    (ANN.start (declarationResidual (h.residual g))) t

namespace Prepared
variable {g : GraphDen} {imported : Declarations} {h : Header} {t : ANN.State}

theorem assignments (ok : Prepared g imported h t) :
    (initial (AllDecl (declarationResidual (h.residual g)) imported)).valid :=
  (initial_valid_iff _).mpr ok.compatible

theorem subset (ok : Prepared g imported h t) :
    t.graph ⊆ declarationResidual (h.residual g) :=
  ok.run.subset

theorem exhausted (ok : Prepared g imported h t) :
    ANN.Exhausted (AllDecl (declarationResidual (h.residual g)) imported .annotationProperty)
      t.graph :=
  ok.run.exhausted

/-- Table 4 has a unique match even if Table 10 can proceed in
more than one order. No confluence assumption on annotation runs. -/
theorem same_header {h' t'} (left : Prepared g imported h t)
    (right : Prepared g imported h' t') : h = h' :=
  right.unique.2 h left.unique.1

#print axioms assignments
#print axioms subset
#print axioms exhausted
#print axioms same_header

end Prepared
end L4Factoidal.OWL.Mapping
