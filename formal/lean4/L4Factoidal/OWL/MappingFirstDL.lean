/-
OWL 2 Structural Specification §3.6 (CP 1–6) and Conformance §2.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

A standalone mapping under either Table 5 reading can be completed by
checking the written source and the structural identities of its axioms.
The RDF/XML syntax judgement and the meanings of the reference datatype
map are external to the graph mapping.
-/
import L4Factoidal.OWL.MappingFirstStandalone
import L4Factoidal.OWL.MappingFirstConformance

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports Struct.Structural

variable {Id V : Type} {r : FirstReading} {d : RdfInput Id} {s : DL.Source}
  {standard : DS.DatatypeMap V}

/-- CP 6 for the *same* populated ontology that supplies the axioms to
Direct Semantics. The entire axiom closure is identified here. -/
def AdmitsSource (r : FirstReading) (d : RdfInput Id) (standard : DS.DatatypeMap V)
    (s : DL.Source) : Prop :=
  r.admits d fun S root =>
    S.Conditions standard root ∧ S.doc root = s ∧ S.axiomSet root = s.axioms

theorem AdmitsSource.dl (h : r.AdmitsSource d standard s) (syntaxOk : d.xml) :
    (r.document d standard).inLanguage .dl := by
  obtain ⟨F,root,S,res,pop,links,conditions,_⟩ := h
  exact ⟨syntaxOk,F,root,S,res,pop,links,conditions⟩

/-- The resolver need not be empty. A root without imports cannot gain
extra declarations or axioms from unrelated retrievable documents. -/
theorem admitsSource_of_reads (read : r.Reads d (Index.project s))
    (empty : ∀ i, ¬ s.imports i)
    (names : standard.names = DL.StandardDatatype)
    (source : DL.SourceConditions standard s)
    (closure : DL.ClosureConditions (image axiomId s.axioms)) :
    r.AdmitsSource d standard s := by
  obtain ⟨F,root,doc,res,⟨analyzed,parsed⟩,same⟩ := read
  have noImports : ∀ i, ¬ (F.header root).imports i := by
    obtain ⟨_,h,unique,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := parsed root .self
    have header := (analyzed.document _ .self).2.2.2.2 _ unique.1
    rw [← header]
    have hi := congrArg OntologyDen.imports (eq.trans same)
    change h.imports = s.imports at hi
    rw [hi]
    exact empty
  have alone {x} (path : Closure F.edge root x) : x = root := by
    induction path with
    | self => rfl
    | step _ edge ih =>
      rw [ih] at edge
      obtain ⟨i,h,_⟩ := edge
      exact (noImports i h).elim
  let S : DL.Family Id := {
    doc := fun x => {s with axioms := fun a => x = root ∧ s.axioms a}
    resolve := F.resolve
    apart := fun _ _ _ _ _ left right _ _ => left.1.trans right.1.symm }
  have docEq : S.doc root = s := by simp [S]
  have axioms : S.axiomSet root = s.axioms := by
    funext a
    exact propext ⟨fun ⟨_,_,_,h⟩ => h,fun h => ⟨root,.self,rfl,h⟩⟩
  refine ⟨F,root,S,res,⟨analyzed,?_⟩,fun _ _ _ _ => rfl,⟨names,?_⟩,docEq,axioms⟩
  · intro x path
    rw [alone path,Function.comp_apply,docEq,← same]
    exact parsed root .self
  · intro x path
    cases path with
    | step _ edge =>
      obtain ⟨i,h,_⟩ := edge
      exact (empty i h).elim
    | self =>
      refine ⟨fun i h => (empty i h).elim,docEq.symm ▸ source,?_⟩
      rw [DL.Family.identities,axioms]
      exact closure

#print axioms AdmitsSource.dl
#print axioms admitsSource_of_reads
end L4Factoidal.OWL.Mapping.FirstReading
