/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4 and 4.5, with
RDF Semantics (2004), §4.1, rdfs:subClassOf.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#rdfs_interp

A sufficient condition for ground type entailment over an arbitrary
collection. The path is an inductive relation, with neither a graph
enumeration nor a depth limit. The converse requires restrictions.
-/
import L4Factoidal.OWL.RdfBased.GraphCollections

namespace L4Factoidal.OWL.RdfBased.Rdf2004
open L4Factoidal.RDF Spec2004 RL

inductive TypePath (gs : Collection) (x : WfIri) : WfIri → Prop where
  | fact {g : Graph2004} {c : WfIri} (mem : gs g)
      (decl : g ⟨.iri x,rdfType,.iri c⟩) : TypePath gs x c
  | step {g : Graph2004} {c u : WfIri} (prev : TypePath gs x c) (mem : gs g)
      (edge : g ⟨.iri c,rdfsSubClassOf,.iri u⟩) : TypePath gs x u

variable {gs hs : Collection} {x c : WfIri}

theorem TypePath.more (path : TypePath gs x c) (incl : ∀ g, gs g → hs g) :
    TypePath hs x c := by
  induction path with
  | fact mem decl => exact .fact (incl _ mem) decl
  | step _ mem edge ih => exact .step ih (incl _ mem) edge

theorem TypePath.entails {A : Type} {d : Specification A} {multiple : Bool}
    (path : TypePath gs x c) :
    Entails d multiple gs (· = Graph2004.singleton ⟨.iri x,rdfType,.iri c⟩) := by
  induction path with
  | fact mem decl => exact .statement mem decl
  | step _ mem edge ih => exact ih.inherit_type mem edge

/-- Any merge of the available documents has the same consequence. -/
theorem TypePath.in_merge {A : Type} {d : Specification A} {multiple : Bool}
    {g : Graph2004} (path : TypePath gs x c) (merge : Merges gs g) :
    Entails d multiple (· = g) (· = Graph2004.singleton ⟨.iri x,rdfType,.iri c⟩) :=
  merge.premise.mpr path.entails

#print axioms TypePath.more
#print axioms TypePath.entails
#print axioms TypePath.in_merge
end L4Factoidal.OWL.RdfBased.Rdf2004
