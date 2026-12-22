/-
Regression controls for the resource-only existential search. Failure
of this proof search leaves entailment undecided.
-/
import L4Factoidal.OWL.RdfBased.ExistentialCheck

namespace L4Factoidal.OWL.RdfBased.ExistentialCheck.Tests
open L4Factoidal.RDF RL

private def parent : WfIri := ⟨"urn:parent",rfl⟩
private def other : WfIri := ⟨"urn:other",rfl⟩
private def person : WfIri := ⟨"urn:Person",rfl⟩
private def adult : WfIri := ⟨"urn:Adult",rfl⟩
private def root : Subject := .iri ⟨"urn:fred",rfl⟩
private def known : Subject := .iri ⟨"urn:kate",rfl⟩
private def r : Subject := .bnode "b1"
private def typed (x : Subject) (c : WfIri) : Triple := ⟨x,rdfType,.iri c⟩
private def edge (x : Subject) (b : BNodeId) : Triple := ⟨x,parent,.bnode b⟩
private def ontology := typed (.bnode "b0") VocabularyTables.owlOntology
private def prop := typed (.iri parent) owlObjectProperty
private def restriction := typed r owlRestriction
private def onParent : Triple := ⟨r,owlOnProperty,.iri parent⟩
private def somePerson : Triple := ⟨r,owlSomeValuesFrom,.iri person⟩
private def direct : Triple := ⟨root,rdfType,r.toTerm⟩
private def witness := edge root "b1"
private def anonymous := [ontology,prop,direct,restriction,onParent,
  (⟨r,owlSomeValuesFrom,.iri owlThing⟩ : Triple)]

-- somevaluesfrom2bnode. The same syntactic label plays the role of
-- restriction in the premise and existential successor in the goal.
#guard check anonymous [ontology,prop,witness]
#guard check anonymous [ontology,prop,edge root "new"]
#guard !check anonymous [ontology,prop,witness,restriction]
#guard !check anonymous [ontology,prop,edge root "b0"]
#guard !check anonymous [⟨root,other,.bnode "b1"⟩]
#guard !check [direct,somePerson] [witness]
#guard !check [direct,onParent] [witness]

-- WebOnt-someValuesFrom-001. A subclass link suffices. Reversing it
-- cannot justify the same existential.
private def sub : Triple := ⟨.iri adult,rdfsSubClassOf,r.toTerm⟩
private def prem := [typed root adult,onParent,somePerson,restriction,prop]
private def goal := [witness,typed r person]
#guard check (sub :: prem) goal
#guard check (sub :: prem) [edge root "y",typed (.bnode "y") person]
#guard !check (⟨r,rdfsSubClassOf,.iri adult⟩ :: prem) goal
#guard !check (sub :: prem) [witness,typed r adult]

-- WebOnt-someValuesFrom-002. A known successor need not be the
-- existential witness. The constraint persists in a mixed goal.
private def named : Triple := ⟨root,parent,known.toTerm⟩
#guard !check (named :: sub :: prem) [typed known person]
#guard !check (named :: sub :: prem) (typed known person :: goal)
#guard check (named :: sub :: prem) (named :: goal)

-- WebOnt-someValuesFrom-003. Each parent has a parent. The two
-- successor labels may co-denote, but a cycle cannot be required.
private def equivalent : Triple := ⟨.iri person,owlEquivalentClass,r.toTerm⟩
private def recursivePrem :=
  [ontology,prop,onParent,somePerson,restriction,typed root person]
private def chain := [ontology,prop,typed root owlThing,witness,typed r owlThing,
  edge r "b2",typed (.bnode "b2") owlThing]
#guard check (equivalent :: recursivePrem) chain
#guard check (⟨r,owlEquivalentClass,.iri person⟩ :: recursivePrem) chain
#guard check (equivalent :: recursivePrem) (typed (.bnode "b2") person :: chain)
#guard check (equivalent :: recursivePrem) (edge (.bnode "b2") "b3" :: chain.reverse)
#guard check (equivalent :: recursivePrem) [witness,edge root "b2"]
#guard !check (equivalent :: recursivePrem) [witness,edge r "b1"]
#guard !check (equivalent :: recursivePrem) (edge (.bnode "b2") "b1" :: chain)
#guard !check (equivalent :: recursivePrem) [witness,edge (.bnode "b2") "b3"]
#guard !check (equivalent :: recursivePrem) (typed known owlThing :: chain)
#guard !check (equivalent :: recursivePrem) (⟨r,parent,.literal (Literal.string "v")⟩ :: chain)

-- Premise blanks for fillers have independent scope as well. An
-- unchanged filler label may be copied. Identifying it with the
-- generated successor would require extra evidence.
private def expr : Triple := ⟨r,owlSomeValuesFrom,.bnode "class"⟩
#guard check [direct,onParent,expr] [witness,⟨r,rdfType,.bnode "class"⟩]
#guard !check [direct,onParent,expr]
  [edge root "class",⟨.bnode "class",rdfType,.bnode "class"⟩]

theorem same_graph (xs ys : List Triple) :
    check (xs ++ xs.reverse) (ys.reverse ++ ys) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

#print axioms same_graph
end L4Factoidal.OWL.RdfBased.ExistentialCheck.Tests
