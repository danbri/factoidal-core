/-
OWL 2 Structural Specification §§2.1, 3.6, 8.1.1 and 9.1.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
Mapping to RDF Graphs §3 and Conformance §§2.1.1 and 2.2.1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

A structural obstruction can persist through every successful mapping.
The hypothesis describes the graph, independently of a parser or search
strategy. Success through CP 5 and failure at CP 6 are compatible.
-/
import L4Factoidal.OWL.ArityObstruction
import L4Factoidal.OWL.MappingEquivalenceEdge
import L4Factoidal.OWL.MappingRepeatedIntersection
import L4Factoidal.OWL.ProfileInputFailure

namespace L4Factoidal.OWL.Mapping.ArityFailure
open L4Factoidal.RDF Struct Struct.Structural EquivalenceEdge Profiles Profiles.Identification Conformance

def Repeated (g : GraphDen) (x : Subject) (b : BNodeId) : Prop :=
  x = .bnode b ∨ ∃ head tail arg, RepeatedIntersection.Shape g b head tail arg

/-- A sufficient graph condition. Declaration exclusions also account
for implicit declarations and Table 6 rewrites. -/
structure Failure (g : GraphDen) : Prop where
  noImports : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g
  lists : FirstReading.NoListType g
  annotation : ¬ AllDecl (table6 g) (fun _ _ => False) .annotationProperty owlEquivalentClass
  property : ¬ AllDecl (table6 g) (fun _ _ => False) .objectProperty owlEquivalentClass
  witness : ∃ x b, edge x b ∈ g ∧ Repeated g x b

variable {g : GraphDen} {Id V : Type} {d : RdfInput Id} {D : DS.DatatypeMap V}

private theorem onlyClass (bad : Failure g) {x : Subject} {b : BNodeId}
    (rep : Repeated g x b) : OnlyClass g (fun _ _ => False) x b := by
  refine ⟨bad.annotation,bad.property,?_⟩
  rcases rep with self | ⟨_,_,_,shape⟩
  · exact .inl ⟨b,self⟩
  right
  have absent {k : WfIri} (ne : k ≠ owlClass)
      (t : typeTriple (.bnode b) k ∈ table6 g) : False := by
    rcases shape.only _ _ (RepeatedIntersection.table6_blank t) with h | h
    · exact ne (Term.iri.inj h.2)
    · exact (by decide : rdfType ≠ owlIntersectionOf) h.1
  exact fun h => h.elim (absent (by decide)) (absent (by decide))

/-- Mandatory arity failure.
Says: every written representative of every mapped result violates
a lower bound on a set of structurally distinct expressions.
Does not say: a mapping exists or the mapped axioms lack a model. -/
theorem Failure.no_arity (bad : Failure g) {s : DL.Source}
    (parsed : Parses g (fun _ _ => False) (Index.project s)) : ¬ Arity.ontology s := by
  obtain ⟨der,eq⟩ := parsed
  obtain ⟨x,b,mem,rep⟩ := bad.witness
  obtain ⟨c,v,anns,ce,right,hit⟩ := forced der mem (onlyClass bad rep)
  rw [eq] at hit
  rcases rep with rfl | ⟨_,_,_,shape⟩
  · obtain rfl := Option.some.inj (ce.symm.trans right)
    exact ArityObstruction.self_equivalence (o := s) hit
  · obtain ⟨y,rfl⟩ := shape.forced der right
    exact ArityObstruction.intersection_right (o := s) hit

/-- Canonical parsing.
Says: every candidate family already fails the root arity condition
before checking scope, typing or any profile grammar.
Does not say: the mapping through CP 5 fails. -/
theorem Failure.candidate (bad : Failure g) (r : FirstReading) (read : d.fetch d.start = some g)
    {root : Id} {S : DL.Family Id} (cand : r.Candidate d root S) :
    ¬ Arity.ontology (S.doc root) := by
  obtain ⟨F,res,pop,_⟩ := cand
  have resolve := pop.1.entry
  rw [res] at resolve
  have parsed := (FirstReading.reads_no_imports r (o := Index.project (S.doc root))
    read resolve bad.noImports).mp ⟨F,root,_,res,pop,rfl⟩
  rw [FirstReading.no_imports r bad.noImports] at parsed
  refine bad.no_arity (s := S.doc root) ?_
  cases r with
  | iriOrBlank => exact FirstReading.parses_iriOrBlank.mp parsed
  | anyObject =>
    exact (FirstReading.parses_same (fun h _ => FirstReading.same_of_clean bad.lists.fixed h)).mp parsed

/-- DL exclusion.
Says: neither Table 5 reading can provide a DL source at this root,
even when unrelated documents are retrievable.
Does not say: the input fails RDF/XML syntax or CP 1–5. -/
theorem Failure.no_dl (bad : Failure g) (r : FirstReading) (read : d.fetch d.start = some g)
    (standard : DS.DatatypeMap V) : ¬ (r.document d standard).inLanguage .dl := by
  rintro ⟨_,F,root,S,res,pop,links,valid⟩
  exact bad.candidate r read (root := root) (S := S) ⟨F,res,pop,links⟩ valid.atRoot.source.arity

theorem Failure.language_iff (bad : Failure g) (r : FirstReading) (read : d.fetch d.start = some g)
    (D : DS.DatatypeMap V) (l : Language) :
    (r.document d D).inLanguage l ↔ d.xml ∧ l = .full :=
  FirstReading.language_of_no_dl (bad.no_dl r read D) l

theorem Failure.accepts_iff (bad : Failure g) (r : FirstReading) (read : d.fetch d.start = some g)
    (D : DS.DatatypeMap V) (c : Checker) (s : Semantics) :
    c.accepts s (r.document d D) ↔ d.xml ∧ s = .rdfBased ∧ (c = .full ∨ c = .rl) :=
  FirstReading.accepts_of_no_dl (bad.no_dl r read D) c s

/-- Profile identification.
Says: a required role excludes the test from EL, QL and RL if every
proposed family for that role corresponds to a mapping of this graph.
Does not say: the profile label supplied in the catalogue proves membership. -/
theorem Failure.no_identification (bad : Failure g) (r : FirstReading)
    (read : d.fetch d.start = some g) {t : Test Id} {input : Identification.Input Id}
    (required : t.Required input)
    {candidate : Identification.Input Id → DL.Family Id → Prop}
    (correct : ∀ S, candidate input S → r.Candidate d input.root S)
    (iri : String → Prop) (D : DS.DatatypeMap V) (p : Profile) :
    ¬ t.AdmitsProfile iri D p candidate := by
  intro all
  obtain ⟨S,mem,ok⟩ := all input required
  exact bad.candidate r read (correct S mem) ok.2.dl.atRoot.source.arity

/-- Task consequence.
Says: the required role cannot supply a Direct DL input under any
datatype map or vocabulary.
Does not say: this excludes a question under RDF-Based Semantics. -/
theorem Failure.no_input (bad : Failure g) (r : FirstReading) (read : d.fetch d.start = some g)
    (v : DS.Vocabulary D) (O : DS.Ontology) : ¬ r.DLInput d v O :=
  fun h => bad.no_dl r read D h.dl

#print axioms Failure.no_arity
#print axioms Failure.candidate
#print axioms Failure.language_iff
#print axioms Failure.accepts_iff
#print axioms Failure.no_identification
#print axioms Failure.no_dl
#print axioms Failure.no_input
end L4Factoidal.OWL.Mapping.ArityFailure
