import L4Factoidal.OWL.RdfBased.DistinctListModel
import L4Factoidal.OWL.RdfBased.LegacyTransfer
import L4Factoidal.OWL.RdfBased.TestInputs

/-! The three WebOnt test shapes AllDifferent-001, differentFrom-002
and distinctMembers-001, with short names. Only differentFrom-002
includes an ontology header on each side. Both directions of inequality
and both OWL membership properties are exercised. -/
namespace L4Factoidal.OWL.RdfBased.DistinctListCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004 resourceOnly project_resource compatible_resource)
open VocabularyTables (owlOntology)

private def person : WfIri := ⟨"urn:Person",rfl⟩
private def fred : WfIri := ⟨"urn:Fred",rfl⟩
private def wilma : WfIri := ⟨"urn:Wilma",rfl⟩
private def barney : WfIri := ⟨"urn:Barney",rfl⟩
private def betty : WfIri := ⟨"urn:Betty",rfl⟩

private def group (link : WfIri) (head : String) : List Triple :=
  [⟨.bnode "g",rdfType,.iri owlAllDifferent⟩,⟨.bnode "g",link,.bnode head⟩]

private def step (s : String) (x : WfIri) (t : Term) : List Triple :=
  [⟨.bnode s,rdfFirst,.iri x⟩,⟨.bnode s,rdfRest,t⟩,⟨.iri x,rdfType,.iri person⟩]

private def one := step "d" betty (.iri rdfNil)
private def two := step "c" barney (.bnode "d") ++ one
private def three := step "b" wilma (.bnode "c") ++ two
private def four := step "a" fred (.bnode "b") ++ three
private def premise := group owlDistinctMembers "a" ++ four

private def header (b : String) : Triple := ⟨.bnode b,rdfType,.iri owlOntology⟩
private def different (x y : WfIri) : Triple := ⟨.iri x,owlDifferentFrom,.iri y⟩

#guard check premise
#guard check (header "h" :: premise)
#guard check (group owlMembers "a" ++ four)
#guard check (group owlMembers "d" ++ one)
#guard check (group owlDistinctMembers "c" ++ two)
#guard check (group owlMembers "b" ++ three)
#guard check (group owlMembers "c" ++ premise)
#guard check (⟨.bnode "a",rdfType,.iri RDFS.rdfList⟩ :: premise)
#guard check (⟨.iri person,rdfType,.iri owlClass⟩ :: premise)
-- Duplicating a triple preserves the graph. Repeating a member at
-- two positions of an AllDifferent list has a different effect.
#guard check (premise.reverse ++ premise)
#guard !check (group owlDistinctMembers "a" ++ step "a" barney (.bnode "b") ++ three)
#guard !check (⟨.bnode "c",rdfFirst,.iri fred⟩ :: premise)
#guard !check (⟨.bnode "d",rdfRest,.bnode "a"⟩ :: premise)
#guard !check (⟨.bnode "b",rdfFirst,.literal (Literal.string "bad")⟩ :: premise)
#guard !check (⟨.iri barney,owlSameAs,.iri fred⟩ :: premise)
#guard !check four
-- A longer list is outside this search. No inconsistency follows.
#guard !check (group owlMembers "e" ++ step "e" ⟨"urn:extra",rfl⟩ (.bnode "a") ++ four)

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

#guard Legacy.check 1 premise [different barney fred]
#guard Legacy.check 1 premise [different fred barney]
#guard Legacy.check 1 (header "h" :: premise) [header "h",different barney wilma]

private theorem list_read : RL.Collection (.ofList premise) (.bnode "a")
    [.iri fred,.iri wilma,.iri barney,.iri betty] := by
  refine .cons (node := .bnode "a") ?_ ?_ (.cons (node := .bnode "b") ?_ ?_
    (.cons (node := .bnode "c") ?_ ?_ (.cons (node := .bnode "d") ?_ ?_ .nil)))
  all_goals rw [GraphDen.mem_ofList]; decide +kernel

private theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (hx : resourceOnly premise = true) (hy : resourceOnly [different barney fred] = true) :
    Rdf2004.Entails D multiple (· = graph2004 premise hx)
      (· = graph2004 [different barney fred] hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  refine ⟨Legacy.covered cover rdf sem.names ?_,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    decide +kernel
  rw [project_resource] at model ⊢
  obtain ⟨a,holds⟩ := model
  have read := collection_seqIs holds list_read
  have apart := (sem.tables.relations.distinctMembers _ _ read).mp
    ⟨a "g",holds ⟨.bnode "g",rdfType,.iri owlAllDifferent⟩ (by rw [GraphDen.mem_ofList]; decide +kernel),
      holds ⟨.bnode "g",owlDistinctMembers,.bnode "a"⟩ (by rw [GraphDen.mem_ofList]; decide +kernel)⟩
  refine ⟨a,?_⟩
  intro t ht
  rw [GraphDen.mem_ofList,List.mem_singleton] at ht
  subst t
  refine (sem.tables.relations.differentFrom (i.iIri barney) (i.iIri fred)).mpr ?_
  intro eq
  exact (List.nodup_cons.mp apart).1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq.symm)))

private theorem accepted : check premise = true := by decide +kernel

theorem positive {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple .positive
      (· = graph2004 premise (resource accepted))
      (· = graph2004 [different barney fred] (by decide +kernel)) := by
  exact Rdf2004.valid_positive_iff.mpr ⟨entails _ _ _ _,
    consistent xml tag r multiple _ accepted⟩

#print axioms same_graph
#print axioms entails
#print axioms accepted
#print axioms positive
end L4Factoidal.OWL.RdfBased.DistinctListCheck.Tests
