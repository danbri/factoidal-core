import L4Factoidal.OWL.RdfBased.ChainCheck

/-! Finite controls for Table 5.11. A negative search answer leaves
entailment open, including when a cycle admits a longer sequence. -/
namespace L4Factoidal.OWL.RdfBased.ChainCheck.Tests
open L4Factoidal.RDF RL SharedRestrictionCheck

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def r : WfIri := ⟨"urn:r",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def w : WfIri := ⟨"urn:w",rfl⟩
private def ax (u : WfIri) : Triple := ⟨.iri u,owlPropertyChainAxiom,.bnode "s"⟩
private def hd (s : String) (u : WfIri) : Triple := ⟨.bnode s,rdfFirst,.iri u⟩
private def tl (s t : String) : Triple := ⟨.bnode s,rdfRest,.bnode t⟩
private def last (s : String) : Triple := ⟨.bnode s,rdfRest,.iri rdfNil⟩
private def edge (a u b : WfIri) : Triple := ⟨.iri a,u,.iri b⟩
private def pair := [hd "s" p,tl "s" "t",hd "t" q,last "t"]
private def source := [ax r,edge x p y,edge y q z] ++ pair
private def goal := edge x r z

-- No property declarations or cell type triples are needed.
#guard check source [goal]
#guard check source [goal,edge x p y]
#guard check (source.reverse ++ source) [goal,goal]
#guard !check source [edge z r x]
#guard !check source [goal,edge z r x]
#guard !check ([ax r,edge x q y,edge y p z] ++ pair) [goal]
#guard !check ([ax r,edge x p w,edge y q z] ++ pair) [goal]
#guard !check (source.dropLast) [goal]
#guard !check (⟨.iri x,p,.literal (Literal.string "x")⟩ :: source) [goal]
#guard !check source [⟨.iri x,r,.literal (Literal.string "z")⟩]

-- The premise and conclusion ontology headers may have different
-- document-local labels. The chain still has to prove the named edge.
private def header (b : BNodeId) : Triple :=
  ⟨.bnode b,rdfType,.iri VocabularyTables.owlOntology⟩
private def premise := header "premise" :: source
private def conclusion := [header "conclusion",goal]
#guard check premise conclusion
#guard check (premise.reverse ++ premise) (conclusion ++ conclusion.reverse)
#guard !check premise [header "conclusion",edge z r x]
#guard !check source conclusion

-- Each fact has a witness on its own. The checker cannot substitute
-- two different premise terms for one goal blank. A failed search
-- leaves open whether those terms denote the same resource.
#guard check premise [header "conclusion",hd "cell" p,goal]
#guard !check premise [header "conclusion",hd "conclusion" p,goal]
#guard check (edge x q z :: source) [⟨.iri x,q,.bnode "v"⟩,⟨.iri x,r,.bnode "v"⟩]
#guard !check (edge x q w :: source) [⟨.iri x,q,.bnode "v"⟩,⟨.iri x,r,.bnode "v"⟩]

-- A different first value, a dead-end rest and a dead-end property
-- edge do not remove the valid reading or its path.
#guard check ([hd "s" q,tl "s" "dead",edge x p w] ++ source) [goal]
#guard check ([ax r,⟨.iri x,p,.bnode "y"⟩,⟨.bnode "y",q,.iri z⟩] ++ pair) [goal]

-- The property containing the chain can also be a member of it.
-- This does not make an arbitrary such property transitive.
private def trans := edge p rdfType owlTransitiveProperty
private def repeated := [hd "s" p,tl "s" "t",hd "t" p,last "t"]
private def mixed := [ax p,edge x p y,edge y q z] ++ pair
#guard check mixed [edge x p z]
#guard !check mixed [trans]
#guard check (ax p :: repeated) [trans]
#guard check (trans :: repeated) [ax p]
#guard !check [trans] [ax p]

-- An empty sequence entails reflexivity and identity edges on all
-- resources in scope. A new IRI is outside the vocabulary proof.
private def empty := edge p owlPropertyChainAxiom rdfNil
private def refl := edge p rdfType owlReflexiveProperty
#guard check [empty] [refl,edge p p p]
#guard check [refl] [empty]
#guard !check [empty] [edge x p x]
#guard !check [empty,edge x p y] [edge y p x]

private def single := [hd "s" q,last "s"]
private def sub := edge q rdfsSubPropertyOf p
#guard check (ax p :: single) [sub]
#guard check (sub :: single) [ax p]
#guard !check (ax p :: single) [edge p rdfsSubPropertyOf q]
#guard check ([ax p,edge x q y] ++ single) [edge x p y]

private def three := [ax r,hd "s" p,tl "s" "t",hd "t" q,tl "t" "u",hd "u" p,
  last "u",edge x p y,edge y q z,edge z p w]
#guard check three [edge x r w]
#guard !checkDepth 2 three [edge x r w]

-- Repeating a cell three times uses the same rest edge twice.
-- Duplicating the graph presentation cannot increase the limit.
private def cycle := [ax r,hd "s" p,tl "s" "s",last "s",edge x p y,edge y p z,edge z p w]
#guard !check (cycle ++ cycle) [edge x r w]
#guard checkDepth 3 cycle [edge x r w]

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys ++ ys.reverse) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

theorem two_steps {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 source (by decide))
      (· = graph2004 [goal] (by decide)) :=
  entails D multiple (xs := source) (ys := [goal]) (by decide +kernel) (by decide) (by decide)

/-- Soundness.
Says: the complete renamed conclusion follows with the supplied header
witness, for either tuple option and any supplied datatype map.
Does not say: the kernel ran the witness search or the XML parser. -/
theorem distinct_headers {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 premise (by decide))
      (· = graph2004 conclusion (by decide)) :=
  WitnessCheck.verified_entails D multiple (laws := [ChainLaws.composition 1])
    (σ := fun _ => .bnode "premise") (xs := premise) (ys := conclusion)
    (by decide +kernel) (by decide) (by decide)

#print axioms same_graph
#print axioms two_steps
#print axioms distinct_headers
end L4Factoidal.OWL.RdfBased.ChainCheck.Tests
