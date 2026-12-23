/-
Ground satisfaction and consistency for the singleton interpretation.
OWL 2 RDF-Based Semantics (2012), §§4–5. We use one interpretation
for the enumeration, property, restriction and individual assertions.
The chosen aliases give existence, without requiring name identity
in any other model.
-/
import L4Factoidal.OWL.RdfBased.SingletonCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonExistence

namespace L4Factoidal.OWL.RdfBased.SingletonCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open EnumerationListCheck (cellFacts)
open SingletonRole (loop link rest)
open JointDatatypes (rdf)

variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => SingletonRole.interp lit

private theorem basic_holds : GraphDen.HoldsAll J a (.ofList basic) := by
  have h := (SingletonRole.vocabulary lit false).classes
  have c := ClassList.isClass lit 8
  have r := SingletonRole.relations lit
  intro t ht
  simp only [GraphDen.mem_ofList,basic,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.cls.2 _).mpr (ClassList.isClass lit 4)
  · exact h.thing.2 _
  · exact (h.cls.2 _).mpr c
  · exact c
  · exact (r.equivalentClass _ _).mpr ⟨c,c,fun _ => Iff.rfl⟩
  · exact (link lit _ _).mpr ⟨rfl,rfl⟩
  · exact (r.subClassOf (cls 8) (cls 4)).mpr
      ⟨c,ClassList.isClass lit 4,fun x _ => ClassList.universal lit x⟩
  · exact (r.subClassOf (cls 8) (cls 8)).mpr ⟨c,c,fun _ h => h⟩
  · exact (ClassList.exactlyNil lit _).mpr rfl
  · exact h.thing.2 _
  · exact h.thing.2 _
  · exact h.thing.2 _
  · exact (loop lit _ _).mpr ⟨rfl,rfl⟩

private theorem role_holds : GraphDen.HoldsAll J a (.ofList roles) := by
  have v := (SingletonRole.vocabulary lit false).classes
  have p := ClassList.isProperty lit 31
  have c := ClassList.isClass lit 8
  have r := SingletonRole.relations lit
  have h := SingletonRole.properties lit
  have swap (x y : U M) : (J).iext (prop 31) x y ↔ (J).iext (prop 31) y x := by
    rw [loop,loop,and_comm]
  intro t ht
  simp only [GraphDen.mem_ofList,roles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (v.objectProperty.2 _).mpr p
  · exact (h.inverseFunctional (prop 31)).mpr ⟨p,fun x y z xz yz =>
      ((loop lit x z).mp xz).1.trans ((loop lit y z).mp yz).1.symm⟩
  · exact (h.functional (prop 31)).mpr ⟨p,fun x y z xy xz =>
      ((loop lit x y).mp xy).2.trans ((loop lit x z).mp xz).2.symm⟩
  · exact (h.symmetric (prop 31)).mpr ⟨p,fun x y => (swap x y).mp⟩
  · exact (h.transitive (prop 31)).mpr ⟨p,fun x y z xy yz =>
      (loop lit x z).mpr ⟨((loop lit x y).mp xy).1,((loop lit y z).mp yz).2⟩⟩
  · exact (h.inverse _ _).mpr ⟨p,p,swap⟩
  · exact (r.domain _ _).mpr ⟨p,c,fun x y xy =>
      (ClassList.exactlyNil lit x).mpr ((loop lit x y).mp xy).1⟩
  · exact (r.range _ _).mpr ⟨p,c,fun x y xy =>
      (ClassList.exactlyNil lit y).mpr ((loop lit x y).mp xy).2⟩

private theorem cell_holds {s t : WfIri} (pair : (s,t) ∈ cells) :
    GraphDen.HoldsAll J a (.ofList (cellFacts s t)) := by
  have step : (J).iext (prop 32) ((J).iIri s) ((J).iIri t) := by
    apply (rest lit _ _).mpr
    simp only [cells,EnumerationListCheck.cells,List.mem_cons,Prod.mk.injEq,
      List.not_mem_nil,or_false] at pair
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  have cell := ((rest lit _ _).mp step).imp And.left (fun h => h.imp And.left And.left)
  intro tr ht
  simp only [GraphDen.mem_ofList,cellFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ClassList.universal lit ((J).iIri s)
  · change (J).iext ((J).iIri rdfFirst) ((J).iIri s) Model.Expanded.nil
    rcases cell with eq | eq | eq <;> rw [eq]
    · exact ClassList.enum_first lit 0 (.inl rfl)
    · exact ClassList.enum_first lit 1 (.inr (.inl rfl))
    · exact ClassList.enum_first lit 2 (.inr (.inr rfl))
  · exact step
  · exact (prop_edge lit 16 (cls 8) ((J).iIri s)).mpr
      ((empty_link _ _).mpr (.inr ⟨rfl,cell⟩))

theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  intro tr ht
  rw [GraphDen.mem_ofList,facts,List.mem_append,List.mem_append] at ht
  rcases ht with (base | role) | path
  · exact basic_holds lit a tr base
  · exact role_holds lit a tr role
  · obtain ⟨⟨s,t⟩,pair,mem⟩ := List.mem_flatMap.mp path
    exact cell_holds lit a pair tr mem

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := SingletonRole.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := SingletonRole.interpretation _ b multiple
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
end L4Factoidal.OWL.RdfBased.SingletonCheck
