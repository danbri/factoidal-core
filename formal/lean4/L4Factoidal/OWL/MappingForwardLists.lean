/-
OWL 2 Mapping to RDF Graphs (2012) §2.1, Table 1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Extend the unannotated data fragment with nonempty DataOneOf, its
datatype complement, negative assertions on named individuals, nonempty
DatatypeRestriction, binary DisjointDataProperties and DataHasValue.
Lists preserve written order and occurrences. The document and the
resulting RDF 2004 graph have set-valued axiom and statement fields.
-/
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.MappingTypedSequence
import L4Factoidal.OWL.MappingFacetSequence

namespace L4Factoidal.OWL.Mapping.ForwardLists
open L4Factoidal.RDF Spec2004 Struct RL RdfBased.VocabularyTables
open ForwardData (Document)

inductive Row where
  | basic (k : ForwardData.Row)
  | someList (c p : WfIri) (ts : List Typed)
  | allList (c p : WfIri) (ts : List Typed)
  | memberSome (x p : WfIri) (ts : List Typed)
  | outsideSome (x p : WfIri) (ts : List Typed)
  | negative (p x : WfIri) (t : Typed)
  | facets (someValues : Bool) (c p d : WfIri) (fs : List (WfIri × Typed))
  | subValue (c p : WfIri) (t : Typed)
  | disjoint (p q : WfIri)
  deriving DecidableEq

def items (ls : List WfLiteral) : Option (List Typed) :=
  if ls.isEmpty then none else ls.mapM ForwardData.typed

def arguments (fs : List (WfIri × WfLiteral)) : Option (List (WfIri × Typed)) :=
  if fs.isEmpty then none else fs.mapM fun (a,w) => (ForwardData.typed w).map (a,·)

def row : Axiom → Option Row
  | .subClassOf [] (.cls c) (.dataSomeValuesFrom [p] (.oneOf ls)) =>
      (items ls).map (.someList c p)
  | .subClassOf [] (.cls c) (.dataAllValuesFrom [p] (.oneOf ls)) =>
      (items ls).map (.allList c p)
  | .classAssertion [] (.dataSomeValuesFrom [p] (.oneOf ls)) (.named x) =>
      (items ls).map (.memberSome x p)
  | .classAssertion [] (.dataSomeValuesFrom [p] (.complement (.oneOf ls))) (.named x) =>
      (items ls).map (.outsideSome x p)
  | .negativeDataPropertyAssertion [] p (.named x) t =>
      (ForwardData.typed t).map (.negative p x)
  | .subClassOf [] (.cls c) (.dataSomeValuesFrom [p] (.restriction d fs)) =>
      (arguments fs).map (.facets true c p d)
  | .subClassOf [] (.cls c) (.dataAllValuesFrom [p] (.restriction d fs)) =>
      (arguments fs).map (.facets false c p d)
  | .subClassOf [] (.cls c) (.dataHasValue p t) =>
      (ForwardData.typed t).map (.subValue c p)
  | .disjointDataProperties [] [p,q] => some (.disjoint p q)
  | a => (ForwardData.row a).map .basic

structure Scope (d : Document) : Prop where
  anonymous : d.iri = none
  unversioned : d.versionIri = none
  standalone : ∀ u, ¬ d.imports u
  bare : ∀ a, ¬ d.annotations a
  supported : ∀ a, d.axioms a → ∃ k, row a = some k

def Has (d : Document) (k : Row) : Prop := ∃ a, d.axioms a ∧ row a = some k

/-- Slots 0, 1 and 2 are the restriction, enumeration and optional
complement. Later slots supply the list cells in order. -/
def cells (n : Nat → BNodeId) (j : Nat) := n (3 + j)

def enumeration (n : Nat → BNodeId) (ts : List Typed) : Graph2004 := fun u =>
  u = ⟨.bnode (n 1),rdfType,.iri RDFS.rdfsDatatype⟩ ∨
  u = ⟨.bnode (n 1),owlOneOf,TypedSequence.head (cells n) ts⟩ ∨
  TypedSequence.edges (cells n) ts u

/-- Slots 0 and 1 denote the property restriction and the restricted
datatype. Each following pair is a list cell and its facet node. -/
def facetCells (n : Nat → BNodeId) (j : Nat) := n (2 + j)

def datatypeRestriction (n : Nat → BNodeId) (d : WfIri) (fs : List (WfIri × Typed)) :
    Graph2004 := fun u =>
  u = ⟨.bnode (n 1),rdfType,.iri RDFS.rdfsDatatype⟩ ∨
  u = ⟨.bnode (n 1),owlOnDatatype,.iri d⟩ ∨
  u = ⟨.bnode (n 1),owlWithRestrictions,FacetSequence.head (facetCells n) fs⟩ ∨
  FacetSequence.edges (facetCells n) fs u

def triples (n : Nat → BNodeId) : Row → Graph2004
  | .basic k => ForwardData.triples (n 0) k
  | .someList c p ts => fun u =>
      u = ⟨.iri c,rdfsSubClassOf,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p owlSomeValuesFrom (.bnode (n 1)) u ∨ enumeration n ts u
  | .allList c p ts => fun u =>
      u = ⟨.iri c,rdfsSubClassOf,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p owlAllValuesFrom (.bnode (n 1)) u ∨ enumeration n ts u
  | .memberSome x p ts => fun u =>
      u = ⟨.iri x,rdfType,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p owlSomeValuesFrom (.bnode (n 1)) u ∨ enumeration n ts u
  | .outsideSome x p ts => fun u =>
      u = ⟨.iri x,rdfType,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p owlSomeValuesFrom (.bnode (n 2)) u ∨
      u = ⟨.bnode (n 2),rdfType,.iri RDFS.rdfsDatatype⟩ ∨
      u = ⟨.bnode (n 2),owlDatatypeComplementOf,.bnode (n 1)⟩ ∨ enumeration n ts u
  | .facets someValues c p d fs => fun u =>
      u = ⟨.iri c,rdfsSubClassOf,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p (if someValues then owlSomeValuesFrom else owlAllValuesFrom)
        (.bnode (n 1)) u ∨ datatypeRestriction n d fs u
  | .subValue c p t => fun u =>
      u = ⟨.iri c,rdfsSubClassOf,.bnode (n 0)⟩ ∨
      ForwardData.restriction (n 0) p owlHasValue (.typed t) u
  | .disjoint p q => (· = ⟨.iri p,owlPropertyDisjointWith,.iri q⟩)
  | .negative p x t => fun u =>
      u = ⟨.bnode (n 0),rdfType,.iri owlNegativePropertyAssertion⟩ ∨
      u = ⟨.bnode (n 0),owlSourceIndividual,.iri x⟩ ∨
      u = ⟨.bnode (n 0),owlAssertionProperty,.iri p⟩ ∨
      u = ⟨.bnode (n 0),owlTargetValue,.typed t⟩

/-- Reserve the original row slot even if a basic axiom uses no blank
node. The enumeration and complement have distinct slots, followed by
one fresh cell per list position. Datatype restrictions need a further
facet node per position. A finite document needs only finitely
many labels. -/
def Slot : Row → Nat → Prop
  | .basic _, j | .negative .., j | .subValue .., j => j = 0
  | .disjoint .., _ => False
  | .facets _ _ _ _ fs, j => j < 2 + 2 * fs.length
  | .outsideSome _ _ ts, j => j < 3 + ts.length
  | .memberSome _ _ ts, j | .someList _ _ ts, j | .allList _ _ ts, j =>
      j < 3 + ts.length ∧ j ≠ 2

structure Names (d : Document) where
  header : BNodeId
  cell : Row → Nat → BNodeId
  separate : ∀ k, Has d k → ∀ n, Slot k n → cell k n ≠ header
  fresh : ∀ k j, Has d k → Has d j → ∀ n m, Slot k n → Slot j m →
    cell k n = cell j m → k = j ∧ n = m

def graph {d : Document} (n : Names d) : Graph2004 := fun t =>
  t = ⟨.bnode n.header,rdfType,.iri owlOntology⟩ ∨
  ∃ k, Has d k ∧ triples (n.cell k) k t

def Maps (d : Document) (g : Graph2004) : Prop :=
  Scope d ∧ ∃ n : Names d, g = graph n

theorem image {d : Document} {g : Graph2004} (m : Maps d g) {k : Row}
    (hk : Has d k) : ∃ n, (triples n k).Subset g := by
  obtain ⟨_,n,rfl⟩ := m
  exact ⟨n.cell k,fun _ ht => .inr ⟨k,hk,ht⟩⟩

private theorem transport {d d' : Document} {g : Graph2004} (s : Scope d')
    (same : ∀ k, Has d k ↔ Has d' k) (m : Maps d g) : Maps d' g := by
  obtain ⟨_,n,rfl⟩ := m
  let n' : Names d' := {
    header := n.header
    cell := n.cell
    separate := fun k hk => n.separate k ((same k).mpr hk)
    fresh := fun k j hk hj => n.fresh k j ((same k).mpr hk) ((same j).mpr hj) }
  refine ⟨s,n',Graph2004.ext fun t => ?_⟩
  simp only [graph,n',same]

/-- Extensionality.
Says: Equal sets of supported rows yield the same translations.
Does not say: a permutation inside a written list has the same graph. -/
theorem maps_congr {d d' : Document} (s : Scope d) (s' : Scope d')
    (same : ∀ k, Has d k ↔ Has d' k) (g : Graph2004) : Maps d g ↔ Maps d' g :=
  ⟨transport s' same,transport s (fun k => (same k).symm)⟩

/-! ## Agreement with the original Table 1 fragment -/

private theorem basic {a : Axiom} {k : ForwardData.Row} (ok : ForwardData.row a = some k) :
    row a = some (.basic k) := by
  unfold row
  split <;> first | exact congrArg (Option.map Row.basic) ok | contradiction

private theorem oldRows {d : Document} (s : ForwardData.Scope d) (r : Row) :
    Has d r ↔ ∃ k, ForwardData.Has d k ∧ r = .basic k := by
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨k,hk⟩ := s.supported a ha
    exact ⟨k,⟨a,ha,hk⟩,Option.some.inj (eq.symm.trans (basic hk))⟩
  · rintro ⟨k,⟨a,ha,hk⟩,rfl⟩
    exact ⟨a,ha,basic hk⟩

/-- Conservativity.
Says: for every document in the original fragment the extended mapping
admits exactly the same RDF graphs, down to the choice of blank nodes.
Does not say: the original fragment accepts all documents. -/
theorem maps_iff_basic {d : Document} (s : ForwardData.Scope d) (g : Graph2004) :
    Maps d g ↔ ForwardData.Maps d g := by
  have liftRow {k} (h : ForwardData.Has d k) : Has d (.basic k) :=
    (oldRows s _).mpr ⟨k,h,rfl⟩
  constructor
  · rintro ⟨_,n,rfl⟩
    let n' : ForwardData.Names d := {
      header := n.header
      cell k := n.cell (.basic k) 0
      separate k h := n.separate _ (liftRow h) 0 rfl
      fresh k j hk hj eq := Row.basic.inj (n.fresh _ _ (liftRow hk) (liftRow hj)
        0 0 rfl rfl eq).1 }
    refine ⟨s,n',Graph2004.ext fun t => ?_⟩
    simp only [graph,oldRows s,ForwardData.graph]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,ht⟩
      exact ⟨k,hk,ht⟩
    · rintro ⟨k,hk,ht⟩
      exact ⟨_,⟨k,hk,rfl⟩,ht⟩
  · rintro ⟨_,n,rfl⟩
    have scope : Scope d := by
      refine ⟨s.anonymous,s.unversioned,s.standalone,s.bare,?_⟩
      intro a ha
      obtain ⟨_,ok⟩ := s.supported a ha
      exact ⟨_,basic ok⟩
    let n' : Names d := {
      header := n.header
      cell := fun k _ => match k with
        | .basic j => n.cell j
        | _ => n.header
      separate := by
        intro k hk _ _
        obtain ⟨j,hj,rfl⟩ := (oldRows s k).mp hk
        exact n.separate _ hj
      fresh := by
        intro k j hk hj u v hu hv eq
        obtain ⟨a,ha,rfl⟩ := (oldRows s k).mp hk
        obtain ⟨b,hb,rfl⟩ := (oldRows s j).mp hj
        exact ⟨congrArg Row.basic (n.fresh _ _ ha hb eq),
          (show u = 0 from hu).trans (show v = 0 from hv).symm⟩ }
    refine ⟨scope,n',Graph2004.ext fun t => ?_⟩
    symm
    simp only [graph,oldRows s,ForwardData.graph]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,ht⟩
      exact ⟨k,hk,ht⟩
    · rintro ⟨k,hk,ht⟩
      exact ⟨_,⟨k,hk,rfl⟩,ht⟩

#print axioms maps_iff_basic
#print axioms image
#print axioms maps_congr
end L4Factoidal.OWL.Mapping.ForwardLists
