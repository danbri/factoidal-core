/-
RDF Semantics, 10 February 2004, §§1.4–1.5, 3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

RDF and RDFS interpretations for the 2004 language. From §3.1 onward
IP is a subset of IR, so a single sort suffices. IP is the extension
of rdf:Property and IEXT is empty off IP. In §4.1 IC and LV are also
fixed extensions. The simple interpretation of §1 alone can have
properties outside IR and is not modelled by this reduct.
-/
import L4Factoidal.RDF.Spec2004Terms
import L4Factoidal.RDF.Spec2004Axioms

namespace L4Factoidal.RDF.Spec2004
open L4Factoidal.RDFS

/-- The shared reduct's iLit and iTt are not used for RDF 2004 truth.
A plain literal denotes itself, represented in IR by an injection.
The typed-literal map is totalised outside the vocabulary. -/
structure Assignment (i : Interp) where
  plain : Plain → i.idom
  typed : Typed → i.idom

variable {i : Interp} {v : Vocabulary} {l : Assignment i} {g h : Graph2004}

theorem Vocabulary.Valid.graph {σ : Syntax} (hv : v.Valid σ) (cover : v.Covers g) : g.Valid σ := by
  obtain ⟨iri,plain,typed⟩ := Vocabulary.covers_iff.mp cover
  exact ⟨fun u h => hv.1 u (iri u h),fun x h => hv.2.1 x (plain x h),
    fun x h => hv.2.2 x (typed x h)⟩

def TypeOf (i : Interp) (x : i.idom) (u : WfIri) : Prop :=
  icext i x (i.iIri u)

def Assignment.object (l : Assignment i) (a : BnodeAssignment i.idom) : Object → i.idom
  | .iri u => i.iIri u
  | .bnode b => a b
  | .plain x => l.plain x
  | .typed x => l.typed x

/-- §1.4 for a triple under a fixed assignment (§1.5).
The vocabulary condition is applied by Satisfies to all triples. -/
def Holds (l : Assignment i) (a : BnodeAssignment i.idom) (t : Statement) : Prop :=
  TypeOf i (i.iIri t.p) rdfProperty ∧
    i.iext (i.iIri t.p) (denotSubject i a t.s) (l.object a t.o)

def Satisfies (v : Vocabulary) (l : Assignment i) (g : Graph2004) : Prop :=
  v.Covers g ∧ ∃ a, ∀ t, g t → Holds l a t

theorem Satisfies.mono (sat : Satisfies v l g) (sub : h.Subset g) : Satisfies v l h := by
  obtain ⟨names,a,holds⟩ := sat
  exact ⟨names.mono sub,a,fun t mem => holds t (sub t mem)⟩

theorem empty (v : Vocabulary) (l : Assignment i) : Satisfies v l (fun _ => False) :=
  ⟨fun _ h => h.elim,fun _ => i.idomWit,fun _ h => h.elim⟩

/-- A shared assignment is required within a union. -/
theorem satisfies_union :
    Satisfies v l (g.union h) ↔ v.Covers g ∧ v.Covers h ∧
      ∃ a, (∀ t, g t → Holds l a t) ∧ (∀ t, h t → Holds l a t) := by
  rw [Satisfies,Vocabulary.covers_union,and_assoc]
  constructor
  · rintro ⟨cg,ch,a,ok⟩
    exact ⟨cg,ch,a,fun t mem => ok t (.inl mem),fun t mem => ok t (.inr mem)⟩
  · rintro ⟨cg,ch,a,left,right⟩
    exact ⟨cg,ch,a,fun t mem => mem.elim (left t) (right t)⟩

/-- xml maps the canonical forms of RDF Concepts (2004) §5.1 into
IR. Only their occurrences in V constrain IL. The externally supplied
lexical space is independent of a document parser. V denotes the
effective vocabulary, including rdfV (and rdfsV for Rdfs). -/
structure Rdf (v : Vocabulary) (l : Assignment i) (lv : i.idom → Prop)
    (xml : String → Option i.idom) : Prop where
  names : ∀ u, rdfVocabulary u → v.iri u
  properties : ∀ p x y, i.iext p x y → TypeOf i p rdfProperty
  plain : ∀ x, v.plain x → lv (l.plain x)
  distinct : ∀ x y, v.plain x → v.plain y → l.plain x = l.plain y → x = y
  xmlInjective : ∀ s t y, v.typed ⟨s,rdfXMLLiteral⟩ → v.typed ⟨t,rdfXMLLiteral⟩ →
    xml s = some y → xml t = some y → s = t
  xmlNotString : ∀ s t y, v.typed ⟨s,rdfXMLLiteral⟩ → v.plain ⟨t,none⟩ →
    xml s = some y → y ≠ l.plain ⟨t,none⟩
  wellTyped : ∀ t, v.typed ⟨t,rdfXMLLiteral⟩ → ∀ y, xml t = some y →
    l.typed ⟨t,rdfXMLLiteral⟩ = y ∧ lv y ∧ TypeOf i y rdfXMLLiteral
  illTyped : ∀ t, v.typed ⟨t,rdfXMLLiteral⟩ → xml t = none →
    ¬ lv (l.typed ⟨t,rdfXMLLiteral⟩) ∧ ¬ TypeOf i (l.typed ⟨t,rdfXMLLiteral⟩) rdfXMLLiteral
  axioms : GraphDen.Satisfies i rdfAxioms

/-- §4.1. The argument order of icext is individual then class.
LV = ICEXT(I(rdfs:Literal)) is imposed via the inherited parameter. -/
structure Rdfs (v : Vocabulary) (l : Assignment i) (xml : String → Option i.idom) : Prop
    extends Rdf v l (fun x => TypeOf i x rdfsLiteral) xml where
  schemaNames : ∀ u, rdfsVocabulary u → v.iri u
  schemaAxioms : GraphDen.Satisfies i rdfsAxioms
  resource : ∀ x, TypeOf i x rdfsResource
  domain : ∀ p c x y, i.iext (i.iIri rdfsDomain) p c → i.iext p x y → icext i x c
  range : ∀ p c x y, i.iext (i.iIri rdfsRange) p c → i.iext p x y → icext i y c
  subPropRefl : ∀ p, TypeOf i p rdfProperty → i.iext (i.iIri rdfsSubPropertyOf) p p
  subPropTrans : ∀ p q r, i.iext (i.iIri rdfsSubPropertyOf) p q →
    i.iext (i.iIri rdfsSubPropertyOf) q r → i.iext (i.iIri rdfsSubPropertyOf) p r
  subProp : ∀ p q, i.iext (i.iIri rdfsSubPropertyOf) p q →
    TypeOf i p rdfProperty ∧ TypeOf i q rdfProperty ∧ ∀ x y, i.iext p x y → i.iext q x y
  classResource : ∀ c, TypeOf i c rdfsClass →
    i.iext (i.iIri rdfsSubClassOf) c (i.iIri rdfsResource)
  subClassRefl : ∀ c, TypeOf i c rdfsClass → i.iext (i.iIri rdfsSubClassOf) c c
  subClassTrans : ∀ c d e, i.iext (i.iIri rdfsSubClassOf) c d →
    i.iext (i.iIri rdfsSubClassOf) d e → i.iext (i.iIri rdfsSubClassOf) c e
  subClass : ∀ c d, i.iext (i.iIri rdfsSubClassOf) c d →
    TypeOf i c rdfsClass ∧ TypeOf i d rdfsClass ∧ ∀ x, icext i x c → icext i x d
  member : ∀ p, TypeOf i p rdfsContainerMembershipProperty →
    i.iext (i.iIri rdfsSubPropertyOf) p (i.iIri rdfsMember)
  literal : ∀ c, TypeOf i c rdfsDatatype →
    i.iext (i.iIri rdfsSubClassOf) c (i.iIri rdfsLiteral)

variable {lv : i.idom → Prop} {xml : String → Option i.idom}

/-- On a graph that has a projection, it suffices for the two literal
maps to agree on the terms actually used. Graph projection alone
provides neither coverage nor agreement of denotations. -/
def Compatible (l : Assignment i) (g : Graph2004) (ok : g.Projectable) : Prop :=
  ∀ a t, ∀ ht : g t, denotTerm i a (t.o.project (ok t ht)) = l.object a t.o

theorem Rdf.satisfies_project (rdf : Rdf v l lv xml) {ok : g.Projectable}
    (compat : Compatible l g ok) :
    Satisfies v l g ↔ v.Covers g ∧ GraphDen.Satisfies i (g.project ok) := by
  constructor
  · rintro ⟨cg,a,all⟩
    refine ⟨cg,a,?_⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Graph2004.mem_project_iff.mp ht
    unfold TripleHolds Statement.project
    dsimp only
    rw [compat a s hs]
    exact (all s hs).2
  · rintro ⟨cg,a,all⟩
    refine ⟨cg,a,?_⟩
    intro t ht
    have edge := all _ (Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩)
    unfold TripleHolds Statement.project at edge
    dsimp only at edge
    rw [compat a t ht] at edge
    exact ⟨rdf.properties _ _ _ edge,edge⟩

/-- Axiomatic membership properties include even indices absent from
the input. Their extension is contained in rdfs:member. -/
theorem Rdfs.member_edge (sem : Rdfs v l xml) {u : WfIri} (name : IsRdfMemberIri u)
    {x y : i.idom} (edge : i.iext (i.iIri u) x y) : i.iext (i.iIri rdfsMember) x y := by
  obtain ⟨a,rows⟩ := sem.schemaAxioms
  have typ : TypeOf i (i.iIri u) rdfsContainerMembershipProperty :=
    rows _ ((mem_rdfsAxioms u rdfType rdfsContainerMembershipProperty).mpr
      (.inr ⟨name,.inl ⟨rfl,rfl⟩⟩))
  exact (sem.subProp _ _ (sem.member _ typ)).2.2 _ _ edge

#print axioms satisfies_union
#print axioms Rdf.satisfies_project
#print axioms Rdfs.member_edge
end L4Factoidal.RDF.Spec2004
