/-
Ground facts of a model for nonempty OWL enumerations, Table 5.5 of
OWL 2 RDF-Based Semantics (2012). At each list position the value
is rdf:nil, so one, two and three positions all enumerate the same
singleton. This is an existence proof for one candidate assignment.
-/
import L4Factoidal.OWL.RdfBased.EnumerationListCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes

namespace L4Factoidal.OWL.RdfBased.EnumerationListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => ClassList.interp lit

private theorem basic_holds : GraphDen.HoldsAll J a (.ofList basic) := by
  have h := (ClassList.vocabulary lit false).classes
  have empty := (ClassList.vocabulary lit false).properties.bottomObjectProperty
  have c := ClassList.isClass lit 8
  have r := Model.Expanded.relations lit
  intro t ht
  simp only [GraphDen.mem_ofList,basic,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.cls.2 _).mpr c
  · exact c
  · exact (classOf lit 8 Model.Expanded.nil).mpr
      (by change (Model.ext 8).testBit 45 = true; decide +kernel)
  · exact h.thing.2 _
  · exact h.thing.2 _
  · exact h.thing.2 _
  · exact (r.equivalentClass _ _).mpr ⟨c,c,fun _ => Iff.rfl⟩
  · exact (r.subClassOf _ _).mpr ⟨c,c,fun _ h => h⟩
  · exact (h.objectProperty.2 _).mpr empty.1
  · exact (r.domain _ _).mpr ⟨empty.1,c,fun x y h => (empty.2 x y h).elim⟩
  · exact (r.range _ _).mpr ⟨empty.1,c,fun x y h => (empty.2 x y h).elim⟩

private theorem cell_holds {s t : WfIri} (pair : (s,t) ∈ cells) :
    GraphDen.HoldsAll J a (.ofList (cellFacts s t)) := by
  have step : ((J).iIri s = cls 0 ∧ (J).iIri t = cls 1) ∨
      ((J).iIri s = cls 1 ∧ (J).iIri t = cls 2) ∨
      ((J).iIri s = cls 2 ∧ (J).iIri t = Model.Expanded.nil) := by
    simp only [cells,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at pair
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  have cell := step.imp And.left (fun h => h.imp And.left And.left)
  intro tr ht
  simp only [GraphDen.mem_ofList,cellFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ClassList.universal lit ((J).iIri s)
  · change (J).iext ((J).iIri rdfFirst) ((J).iIri s) Model.Expanded.nil
    rcases cell with eq | eq | eq <;> rw [eq]
    · exact ClassList.enum_first lit 0 (.inl rfl)
    · exact ClassList.enum_first lit 1 (.inr (.inl rfl))
    · exact ClassList.enum_first lit 2 (.inr (.inr rfl))
  · exact ClassList.enum_rest lit _ _ step
  · exact (prop_edge lit 16 (cls 8) ((J).iIri s)).mpr
      ((empty_link _ _).mpr (.inr ⟨rfl,cell⟩))

theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  intro tr ht
  rw [GraphDen.mem_ofList,facts,List.mem_append] at ht
  rcases ht with base | rest
  · exact basic_holds lit a tr base
  · obtain ⟨⟨s,t⟩,pair,mem⟩ := List.mem_flatMap.mp rest
    exact cell_holds lit a pair tr mem

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.EnumerationListCheck
