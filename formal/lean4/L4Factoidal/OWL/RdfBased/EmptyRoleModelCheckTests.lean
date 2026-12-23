import L4Factoidal.OWL.RdfBased.EmptyRoleModel

/-! Assignment controls for functional properties and hasValue
restrictions. Examples use fresh IRIs and the two premise shapes
of WebOnt-equivalentProperty-004 and -005. The checker examines a
single graph and makes no assertion about its consequences. -/
namespace L4Factoidal.OWL.RdfBased.EmptyRoleModelCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def edge (s pred o : WfIri) : Triple := ⟨.iri s,pred,.iri o⟩
private def properties := [edge p rdfType owlFunctionalProperty,edge q rdfType owlFunctionalProperty]

private def restriction (b : BNodeId) (u : WfIri) : List Triple :=
  [⟨.iri d,owlEquivalentClass,.bnode b⟩,⟨.bnode b,rdfType,.iri owlRestriction⟩,
   ⟨.bnode b,owlOnProperty,.iri u⟩,⟨.bnode b,owlHasValue,.iri v⟩]

private def separate : List Triple :=
  [⟨.bnode "head",rdfType,.iri VocabularyTables.owlOntology⟩,
    edge p rdfType owlObjectProperty,edge p rdfsDomain d,edge q rdfType owlObjectProperty,
    edge q rdfsDomain d,edge v rdfType owlThing,edge d rdfType owlClass] ++
    properties ++ restriction "rp" p ++ restriction "rq" q

private def shared : List Triple := properties ++
  [⟨.iri p,rdfsDomain,.bnode "d"⟩,⟨.iri q,rdfsDomain,.bnode "d"⟩,
   ⟨.bnode "d",rdfType,.iri owlRestriction⟩,⟨.bnode "d",owlOnProperty,.iri p⟩,
   ⟨.bnode "d",owlOnProperty,.iri q⟩,⟨.bnode "d",owlHasValue,.iri v⟩]

#guard check facts
#guard check separate
#guard check shared
#guard check (separate.reverse ++ separate)
#guard check (edge p rdfType owlInverseFunctionalProperty :: edge p rdfsRange d :: separate)
#guard check (edge p owlEquivalentProperty q :: shared)
#guard check (⟨.bnode "d",owlHasValue,.bnode "value"⟩ :: shared)

-- An empty property cannot satisfy an asserted edge or have a member
-- in this restriction. The same blank must keep its assignment.
#guard !check (edge v p v :: separate)
#guard !check (edge v rdfType d :: separate)
#guard !check (⟨.iri v,rdfType,.bnode "d"⟩ :: shared)
#guard !check (⟨.bnode "d",owlHasValue,.bnode "d"⟩ :: shared)
#guard !check (⟨.bnode "d",owlHasValue,.literal (Literal.string "value")⟩ :: shared)
#guard !check (⟨.bnode "d",owlHasValue,.iri rdfFirst⟩ :: shared)
#guard !check (⟨.bnode "d",owlHasValue,.iri ⟨"urn:invalid iri",rfl⟩⟩ :: shared)
#guard !check properties

theorem invariant (xs : List Triple) : check (xs.reverse ++ xs) = check xs :=
  check_congr (fun _ => by simp)

theorem inhabited {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 separate (by decide)) ∧
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 shared (by decide)) :=
  ⟨consistent pair tag r multiple _ (by decide +kernel),
   consistent pair tag r multiple _ (by decide +kernel)⟩

#print axioms invariant
#print axioms inhabited
end L4Factoidal.OWL.RdfBased.EmptyRoleModelCheck.Tests
