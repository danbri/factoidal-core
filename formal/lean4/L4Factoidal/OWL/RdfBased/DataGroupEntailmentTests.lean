/-
The complete graphs of New-Feature-DisjointDataProperties-002 as
transcribed from third_party/testing/owl/all.rdf. Each spelling of
"Peter Griffin" has no language tag and no datatype in RDF/XML.
The RDF 2004 statement therefore uses a plain literal. These proofs
do not rely on a parser or on the catalogue's expected answer.
-/
import L4Factoidal.OWL.RdfBased.DataGroupEntailment

namespace L4Factoidal.OWL.RdfBased.DataGroupEntailment.DisjointDataProperties002
open L4Factoidal.RDF Spec2004 RL Comprehension

def name : WfIri := ⟨"http://example.org/hasName",rfl⟩
def address : WfIri := ⟨"http://example.org/hasAddress",rfl⟩
def zip : WfIri := ⟨"http://example.org/hasZip",rfl⟩
def peter : WfIri := ⟨"http://example.org/Peter",rfl⟩
def griffin : WfIri := ⟨"http://example.org/Peter_Griffin",rfl⟩
def petre : WfIri := ⟨"http://example.org/Petre",rfl⟩
def value : Object := .plain ⟨"Peter Griffin",none⟩

/-- Reusing labels in the conclusion tests independent graph scopes. -/
def labels : GroupGraph.Labels :=
  ⟨"ontology","group","head","middle","last",by decide +kernel⟩

def source : Graph2004 := premise labels name address zip peter griffin petre value
def goal : Graph2004 := GroupEntailment.differentConclusion labels peter griffin petre

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i} {e : A → i.idom}

/-- Semantic consequence.
Says: the three subjects are pairwise different in each premise model.
Does not say: their names have to be interpreted injectively in general. -/
theorem apart (sem : Rdf2004.Interpretation D multiple v l p e)
    (sat : Spec2004.Satisfies v l source) :
    i.iext (i.iIri owlDifferentFrom) (i.iIri peter) (i.iIri griffin) ∧
    i.iext (i.iIri owlDifferentFrom) (i.iIri peter) (i.iIri petre) ∧
    i.iext (i.iIri owlDifferentFrom) (i.iIri griffin) (i.iIri petre) := by
  have nd := (facts labels name address zip peter griffin petre value sem sat).2
  have diff : i.iIri peter ≠ i.iIri griffin ∧ i.iIri peter ≠ i.iIri petre ∧
      i.iIri griffin ≠ i.iIri petre := by
    simpa [List.nodup_cons,and_assoc] using nd
  have h := sem.tables.relations.differentFrom
  exact ⟨(h _ _).mpr diff.1,(h _ _).mpr diff.2.1,(h _ _).mpr diff.2.2⟩

/-- Entailment criterion.
Says: the nine conclusion statements require exactly the ordered subject reading.
Does not say: a consistency witness or countermodel has been constructed. -/
theorem criterion :
    Rdf2004.Entails D multiple (· = source) (· = goal) ↔
      ∀ v (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple v l p e source →
          ∃ t, SeqIs i t [i.iIri peter,i.iIri griffin,i.iIri petre] :=
  entails_iff labels labels name address zip peter griffin petre value

/-- Conditional consequence.
Says: a missing first cell in a premise model refutes the entailment.
Does not say: a triple missing in the input excludes all possible cells. -/
theorem no_first (sat : Rdf2004.Satisfies D multiple v l p e source)
    (missing : ∀ t, ¬ i.iext (i.iIri rdfFirst) t (i.iIri peter)) :
    ¬ Rdf2004.Entails D multiple (· = source) (· = goal) := by
  intro ent
  obtain ⟨t,_,edge,_⟩ := criterion.mp ent v i l p e sat
  exact missing t edge

/-- Conditional consequence.
Says: adding just sequence comprehension gives the expected positive entailment.
Does not say: all of the informative appendix can be imposed simultaneously. -/
theorem with_sequence_comprehension :
    EntailsWith (· = .sequences) D multiple (· = source) (· = goal) :=
  with_sequences labels labels name address zip peter griffin petre value rfl

#print axioms apart
#print axioms criterion
#print axioms no_first
#print axioms with_sequence_comprehension
end L4Factoidal.OWL.RdfBased.DataGroupEntailment.DisjointDataProperties002
