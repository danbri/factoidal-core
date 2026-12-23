/-
The two RDF/XML premises of WebOnt-miscellaneous-102 and -103 from
third_party/testing/owl/all.rdf. The blank labels are local to each
graph. Failure of this particular assignment leaves consistency open.
-/
import L4Factoidal.OWL.RdfBased.LinkedListModel
import L4Factoidal.OWL.RdfBased.IntersectionRestrictions

namespace L4Factoidal.OWL.RdfBased.LinkedListCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology owlTopObjectProperty)

private def ref (doc name : String) : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/miscellaneous/consistent" ++ doc ++ "#" ++ name,
    by simp [isIri,String.isEmpty]⟩

-- The graph for 102 contains just one declaration of p, despite the
-- two places describing the property in the original RDF/XML.
private def premise (doc second : String) : List Triple :=
  let x := ref doc
  [⟨.bnode "ont",rdfType,.iri owlOntology⟩,
   ⟨.iri (x "i"),rdfType,.iri owlThing⟩,
   ⟨.iri (x "i"),rdfType,.bnode "class"⟩,
   ⟨.bnode "class",rdfType,.iri owlClass⟩,
   ⟨.bnode "class",owlIntersectionOf,.bnode "head"⟩,
   ⟨.bnode "head",rdfFirst,.bnode "all"⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,
   ⟨.bnode "tail",rdfFirst,.bnode "some"⟩,
   ⟨.bnode "tail",rdfRest,.iri rdfNil⟩,
   ⟨.bnode "all",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "all",owlOnProperty,.iri (x "p")⟩,
   ⟨.bnode "all",owlAllValuesFrom,.iri (x "a")⟩,
   ⟨.bnode "some",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "some",owlOnProperty,.iri (x second)⟩,
   ⟨.bnode "some",owlSomeValuesFrom,.iri (x "s")⟩,
   ⟨.iri (x "a"),rdfType,.iri owlClass⟩,
   ⟨.iri (x "s"),rdfType,.iri owlClass⟩,
   ⟨.iri (x "p"),rdfType,.iri owlObjectProperty⟩] ++
    (if second == "p" then [] else [⟨.iri (x second),rdfType,.iri owlObjectProperty⟩])

def webOnt102 := premise "102" "p"
def webOnt103 := premise "103" "q"

#guard check webOnt102
#guard check webOnt103
#guard check (webOnt102.reverse ++ webOnt102)
#guard check (webOnt103.reverse ++ webOnt103)
#guard !ClassListCheck.check webOnt102
#guard !RestrictionModelCheck.check webOnt103
#guard !check ClassListCheck.facts
#guard !check RestrictionModelCheck.facts

-- A single plan must work for cell positions, properties, classes and
-- applications. Two property names may denote the same property.
private def p := ref "103" "p"
private def q := ref "103" "q"
#guard (plan webOnt103).names p == owlTopObjectProperty
#guard (plan webOnt103).names q == owlTopObjectProperty
#guard (plan webOnt103).names (ref "103" "a") == owlThing
#guard (plan webOnt103).blanks "head" == owlReflexiveProperty
#guard (plan webOnt103).blanks "tail" == owlIrreflexiveProperty
#guard check (⟨.iri (ref "103" "i"),q,.iri (ref "103" "s")⟩ :: webOnt103)
#guard !check (⟨.iri p,owlDifferentFrom,.iri q⟩ :: webOnt103)
#guard !check (⟨.iri q,rdfType,.iri owlClass⟩ :: webOnt103)
#guard !check (⟨.bnode "all",owlOnProperty,.bnode "tail"⟩ :: webOnt103)
#guard !check (⟨.bnode "tail",rdfRest,.bnode "head"⟩ :: webOnt102)
#guard !check (⟨.bnode "head",rdfFirst,.iri owlNothing⟩ :: webOnt102)
#guard !check (⟨.bnode "some",owlSomeValuesFrom,.iri owlNothing⟩ :: webOnt102)
#guard !check (⟨.bnode "all",owlHasValue,.literal (Literal.string "a")⟩ :: webOnt102)

-- With just one cell the restriction must still receive the universal
-- class alias. A separate IRI can act as the cell.
private def singleton : List Triple :=
  [⟨.bnode "c",owlIntersectionOf,.iri p⟩,
   ⟨.iri p,rdfFirst,.bnode "r"⟩,⟨.iri p,rdfRest,.iri rdfNil⟩,
   ⟨.bnode "r",owlOnProperty,.iri q⟩,⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩]
#guard check singleton
#guard !check (⟨.bnode "r",owlOnProperty,.iri p⟩ :: singleton)

open SharedRestrictionCheck (graph2004 resourceOnly)
open Model.Expanded (XmlPair)
open JointDatatypes (rdf)

private theorem checks : check webOnt102 = true ∧ check webOnt103 = true := by
  decide +kernel

/-- Both graphs have a model at the same map and in each tuple mode.
Says: the recovered resource graphs are consistent under the stated
parameters. The original syntax and blank-node labels are separate.
Does not say: the RDF/XML reader has a verified implementation. -/
theorem models {o : JointDatatypes.Options} (pair : XmlPair o) (tag : String → Prop)
    (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 webOnt102 (resource checks.1)) ∧
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 webOnt103 (resource checks.2)) :=
  ⟨consistent pair tag r multiple (resource checks.1) checks.1,
   consistent pair tag r multiple (resource checks.2) checks.2⟩

section
variable {i : RDF.Interp} {params : Parameters i} {f : BnodeAssignment i.idom}

private theorem shape {doc second : String}
    (sat : GraphDen.HoldsAll i f (.ofList (premise doc second))) :
    icext i (i.iIri (ref doc "i")) (f "class") ∧
    IntersectionRestrictions.Pair i (f "class") (f "head") [f "all",f "some"]
      (f "all") (f "some") (i.iIri (ref doc "p")) (i.iIri (ref doc second))
      (i.iIri (ref doc "a")) (i.iIri (ref doc "s")) := by
  simp only [GraphDen.HoldsAll,GraphDen.mem_ofList,premise,List.cons_append,
    List.nil_append,List.forall_mem_cons] at sat
  obtain ⟨_,_,mem,_,inter,first,rest,next,last,_,left,all,_,right,someV,_⟩ := sat
  exact ⟨mem,inter,⟨f "tail",first,rest,i.iIri rdfNil,next,last,rfl⟩,
    List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,left,all,right,someV⟩

/-- In 102, a common successor follows in *every* model, independently
of any alias used in our consistency witness. -/
theorem common102 (tables : SemanticTables i params)
    (sat : GraphDen.HoldsAll i f (.ofList webOnt102)) :
    ∃ y, i.iext (i.iIri (ref "102" "p")) (i.iIri (ref "102" "i")) y ∧
      icext i y (i.iIri (ref "102" "a")) ∧ icext i y (i.iIri (ref "102" "s")) := by
  obtain ⟨mem,d⟩ := shape (doc := "102") (second := "p") sat
  exact IntersectionRestrictions.common tables d mem (fun _ edge => edge)

/-- In 103, imposing disjointness of the fillers would require a
q-edge outside p and distinct property denotations. This extra axiom
is absent from the test. -/
theorem disjoint103 (tables : SemanticTables i params)
    (sat : GraphDen.HoldsAll i f (.ofList webOnt103))
    (apart : i.iext (i.iIri owlDisjointWith) (i.iIri (ref "103" "a")) (i.iIri (ref "103" "s"))) :
    i.iext (i.iIri owlDifferentFrom) (i.iIri q) (i.iIri p) ∧
      ¬ i.iext (i.iIri rdfsSubPropertyOf) (i.iIri q) (i.iIri p) := by
  obtain ⟨mem,d⟩ := shape (doc := "103") (second := "q") sat
  exact (IntersectionRestrictions.separate tables d mem apart).2
end

#print axioms models
#print axioms common102
#print axioms disjoint103
end L4Factoidal.OWL.RdfBased.LinkedListCheck.Tests
