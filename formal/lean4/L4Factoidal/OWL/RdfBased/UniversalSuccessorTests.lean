/-
WebOnt-allValuesFrom-002 in third_party/testing/owl/all.rdf.
The RDF/XML transcriptions include both anonymous ontology declarations.
The premise has ten statements, including the implicit type r from
the typed node element first:r. In the seven-statement nonconclusion,
premises002#i, premises002#p and premises002#c resolve against the
nonconclusion base to the same three IRIs as in the premise.
-/
import L4Factoidal.OWL.RdfBased.UniversalSuccessor

namespace L4Factoidal.OWL.RdfBased.UniversalSuccessor.AllValuesFrom002
open L4Factoidal.RDF Spec2004 RL

def r : WfIri := ⟨"http://www.w3.org/2002/03owlt/allValuesFrom/premises002#r",rfl⟩
def q : WfIri := ⟨"http://www.w3.org/2002/03owlt/allValuesFrom/premises002#p",rfl⟩
def c : WfIri := ⟨"http://www.w3.org/2002/03owlt/allValuesFrom/premises002#c",rfl⟩
def x : WfIri := ⟨"http://www.w3.org/2002/03owlt/allValuesFrom/premises002#i",rfl⟩

def m : Labels := ⟨"ontology","restriction",by decide +kernel⟩
def n : Labels := ⟨"ontology","o",by decide +kernel⟩

def source : Graph2004 := premise m r q c x owlAllValuesFrom
def goal : Graph2004 := conclusion n q c x

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {e : A → i.idom}

/-- Interpretation criterion.
Says: the goal holds exactly when i has a p-successor in this premise model.
Does not say: the premise contains an explicit p assertion. -/
theorem witness_iff (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l source) :
    Spec2004.Satisfies v l goal ↔ ∃ y, i.iext (i.iIri q) (i.iIri x) y :=
  UniversalSuccessor.witness_iff m n r q c x sem sat

/-- Entailment criterion.
Says: all premise models must have a p-successor of i for the goal to follow.
Does not say: all such models agree about the existence of a successor. -/
theorem criterion :
    Rdf2004.Entails D multiple (· = source) (· = goal) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple v l p e source →
          ∃ y, i.iext (i.iIri q) (i.iIri x) y :=
  entails_iff m n r q c x

/-- Conditional non-entailment.
Says: one model with no p-successor of i refutes the entailment.
Does not say: the property must be empty on other individuals. -/
theorem no_successor (sat : Rdf2004.Satisfies D multiple v l p e source)
    (absent : ∀ y, ¬ i.iext (i.iIri q) (i.iIri x) y) :
    ¬ Rdf2004.Entails D multiple (· = source) (· = goal) := by
  intro ent
  obtain ⟨y,edge⟩ := criterion.mp ent v i l p e sat
  exact absent y edge

/-- Semantic consequence for a changed premise.
Says: using owl:someValuesFrom instead entails all seven statements.
Does not say: this is the published premise. -/
theorem with_some_values :
    Rdf2004.Entails D multiple (· = premise m r q c x owlSomeValuesFrom) (· = goal) :=
  some_entails m n r q c x

#print axioms witness_iff
#print axioms criterion
#print axioms no_successor
#print axioms with_some_values
end L4Factoidal.OWL.RdfBased.UniversalSuccessor.AllValuesFrom002
