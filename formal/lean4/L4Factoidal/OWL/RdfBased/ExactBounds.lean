/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.2,
5.3, 5.4, 5.6, 5.8 and the informative Tables 8.1 and 8.4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

WebOnt-cardinality-001 through 004 and 006 compare an exact count
with the conjunction of a lower and an upper bound. Table 5.6
equates the class extensions when the restrictions exist. The RDF
conclusion also asks for resources representing the restrictions
and, in the intersection forms, list cells. Both graphs use the
same typed literal. The number can be any nonnegative integer.
-/
import L4Factoidal.OWL.RdfBased.ComprehensionScope

namespace L4Factoidal.OWL.RdfBased.ExactBounds
open L4Factoidal.RDF Spec2004 RL RestrictionTables Comprehension
open VocabularyTables (owlOntology)

/-- Direct subclass edges, a subclass of an anonymous intersection,
or an intersection asserted of the named class itself. -/
inductive Mode where
  | direct | through | named

inductive Form where
  | exact | pair

def operands {α : Type} (f : Form) (a b : α) : List α :=
  match f with
  | .exact => [a]
  | .pair => [a,b]

/-- Both edges must belong to the same restriction resource. Its
membership in owl:Restriction follows from Table 5.3. -/
def Node (i : RDF.Interp) (q v : i.idom) (k : Bound) (a : i.idom) : Prop :=
  i.iext (i.iIri k.predicate) a v ∧ i.iext (i.iIri owlOnProperty) a q

def Nodes (i : RDF.Interp) (q v : i.idom) (f : Form) (a b : i.idom) : Prop :=
  match f with
  | .exact => Node i q v .exactly a
  | .pair => Node i q v .maximum a ∧ Node i q v .minimum b

/-- For an intersection there must be a reading of these very
restriction resources in order. No list is needed for separate edges. -/
def Witness (i : RDF.Interp) (q v : i.idom) (m : Mode) (f : Form) : Prop :=
  ∃ a b, Nodes i q v f a b ∧ (m ≠ .direct → ∃ s, SeqIs i s (operands f a b))

variable {i : RDF.Interp} {p : Parameters i} {m : Mode} {f g : Form}
  {a b q v x y : i.idom} {n : Nat} (h : SemanticTables i p)
include h

theorem Node.classOf {k : Bound} (node : Node i q v k a) :
    icext i a (i.iIri RDFS.rdfsClass) :=
  h.vocabulary.classes.restriction.2 _ (h.vocabulary.properties.onProperty.2 _ _ node.2).1

theorem Nodes.classes (nodes : Nodes i q v f a b) :
    ∀ z ∈ operands f a b, icext i z (i.iIri RDFS.rdfsClass) := by
  cases f <;> simp only [Nodes,operands,List.mem_cons,List.not_mem_nil,or_false] at *
  · rintro _ rfl
    exact Node.classOf h nodes
  · rintro _ (rfl | rfl)
    · exact Node.classOf h nodes.1
    · exact Node.classOf h nodes.2

/-- The common literal denotes an INNI value in every premise
model, even when the external lexical map is left abstract. -/
theorem Nodes.number (nodes : Nodes i q v f a b) : ∃ k, p.numbers.value k = v := by
  apply (p.numbers.extension v).mp
  cases f with
  | exact => exact (h.vocabulary.properties.cardinality.2 _ _ nodes.1).2
  | pair => exact (h.vocabulary.properties.maxCardinality.2 _ _ nodes.1.1).2

theorem Nodes.property (nodes : Nodes i q v f a b) :
    icext i q (i.iIri RDFS.rdfProperty) := by
  cases f with
  | exact => exact (h.vocabulary.properties.onProperty.2 _ _ nodes.2).2
  | pair => exact (h.vocabulary.properties.onProperty.2 _ _ nodes.1.2).2

/-- The semantic content of either presentation, including n = 0. -/
theorem exact_iff (nodes : Nodes i q (p.numbers.value n) f a b) (x : i.idom) :
    (∀ z ∈ operands f a b, icext i x z) ↔ Bound.exactly.holds n (i.iext q x) := by
  cases f with
  | exact =>
    simp only [operands,List.mem_singleton,forall_eq]
    exact h.restrictions.cardinality .exactly a n q nodes.1 nodes.2 x
  | pair =>
    simp only [operands,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
    rw [h.restrictions.cardinality .maximum a n q nodes.1.1 nodes.1.2 x,
      h.restrictions.cardinality .minimum b n q nodes.2.1 nodes.2.2 x]
    exact and_comm

private def Links (i : RDF.Interp) (m : Mode) (x : i.idom) (ys : List i.idom) : Prop :=
  match m with
  | .direct => ∀ y ∈ ys, i.iext (i.iIri rdfsSubClassOf) x y
  | .through | .named => ∃ s, SeqIs i s ys ∧ i.iext (i.iIri owlIntersectionOf) x s

/-- Reuse the original intersection class. Table 5.4 is an
equivalence once the new list exists. No additional intersection
comprehension or equality of the two lists is required. -/
private theorem transfer {c d : i.idom} (src : Nodes i q v f a b)
    (links : Links i m x (operands f a b)) (dst : Nodes i q v g c d)
    (head : m ≠ .direct → ∃ s, SeqIs i s (operands g c d)) :
    Links i m x (operands g c d) := by
  obtain ⟨k,rfl⟩ := Nodes.number h src
  have same (y : i.idom) := (exact_iff h src y).trans (exact_iff h dst y).symm
  have types := Nodes.classes h dst
  cases m with
  | direct =>
    have first : a ∈ operands f a b := by cases f <;> simp [operands]
    have cls := ((h.relations.subClassOf _ _).mp (links a first)).1
    intro z hz
    refine (h.relations.subClassOf _ _).mpr ⟨cls,types z hz,?_⟩
    intro w hw
    exact (same w).mp (fun u hu => ((h.relations.subClassOf _ _).mp
      (links u hu)).2.2 w hw) z hz
  | through | named =>
    obtain ⟨s,read,edge⟩ := links
    obtain ⟨t,target⟩ := head (by nofun)
    obtain ⟨cls,_,all⟩ := (h.boolean.intersectionOf _ _ _ read).mp edge
    exact ⟨t,target,(h.boolean.intersectionOf _ _ _ target).mpr
      ⟨cls,types,fun w => (all w).trans (same w)⟩⟩
omit h

/-! ## RDF 2004 graphs

Labels are local to a graph. The blank node called "a" is the sole
exact restriction or the upper restriction. The lower bound uses "b".
The two cells use separate labels. All the labels may have coincident
denotations and the two graphs choose their assignments independently. -/

private def declaration (m : Mode) (c r : WfIri) : Graph2004 := fun u =>
  m ≠ .named ∧
    (u = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
     u = ⟨.iri c,rdfType,.iri owlClass⟩ ∨
     u = ⟨.iri r,rdfType,.iri owlObjectProperty⟩ ∨
     m = .through ∧
       (u = ⟨.iri c,rdfsSubClassOf,.bnode "intersection"⟩ ∨
        u = ⟨.bnode "intersection",rdfType,.iri owlClass⟩))

private def restriction (z : BNodeId) (k : Bound) (r : WfIri) (t : Typed) : Graph2004 :=
  fun u => u = ⟨.bnode z,rdfType,.iri owlRestriction⟩ ∨
    u = ⟨.bnode z,owlOnProperty,.iri r⟩ ∨ u = ⟨.bnode z,k.predicate,.typed t⟩

private def rows (f : Form) (r : WfIri) (t : Typed) : Graph2004 :=
  match f with
  | .exact => restriction "a" .exactly r t
  | .pair => (restriction "a" .maximum r t).union (restriction "b" .minimum r t)

private def intersection (z : Subject) (f : Form) : Graph2004 := fun u =>
  u = ⟨z,owlIntersectionOf,.bnode "head"⟩ ∨
  u = ⟨.bnode "head",rdfFirst,.bnode "a"⟩ ∨
  match f with
  | .exact => u = ⟨.bnode "head",rdfRest,.iri rdfNil⟩
  | .pair => u = ⟨.bnode "head",rdfRest,.bnode "tail"⟩ ∨
      u = ⟨.bnode "tail",rdfFirst,.bnode "b"⟩ ∨ u = ⟨.bnode "tail",rdfRest,.iri rdfNil⟩

private def layout (m : Mode) (f : Form) (c : WfIri) : Graph2004 :=
  match m with
  | .direct => fun u => u = ⟨.iri c,rdfsSubClassOf,.bnode "a"⟩ ∨
      f = .pair ∧ u = ⟨.iri c,rdfsSubClassOf,.bnode "b"⟩
  | .through => intersection (.bnode "intersection") f
  | .named => intersection (.iri c) f

/-- The full statement sets. The named intersection has no ontology
or class declaration in WebOnt-cardinality-006. -/
def graph (m : Mode) (f : Form) (c r : WfIri) (t : Typed) : Graph2004 :=
  (declaration m c r).union ((rows f r t).union (layout m f c))

variable {V : Vocabulary} {l : Assignment i} {A : Type} {D : Rdf2004.Specification A}
  {multiple : Bool} {e : A → i.idom} {c r : WfIri} {t : Typed}
  (sem : Rdf2004.Interpretation D multiple V l p e)

private def Edges (l : Assignment i) (ρ : BnodeAssignment i.idom) (G : Graph2004) : Prop :=
  ∀ u, G u → i.iext (i.iIri u.p) (denotSubject i ρ u.s) (l.object ρ u.o)

private theorem layout_coverage :
    V.Covers (layout m f c) ↔ V.Covers (layout m g c) := by
  have same (z : Subject) (k : Form) :
      V.Covers (intersection z k) ↔
      V.CoversSubject z ∧ V.iri owlIntersectionOf ∧ V.iri rdfFirst ∧
      V.iri rdfRest ∧ V.iri rdfNil := by
    cases k <;> cases z <;>
      simp [Vocabulary.Covers,Vocabulary.CoversStatement,Vocabulary.CoversSubject,
        Vocabulary.CoversObject,intersection,or_imp,forall_and,and_assoc] <;> grind only
  cases m with
  | through | named => exact (same _ _).trans (same _ _).symm
  | direct =>
    cases f <;> cases g <;>
      simp [Vocabulary.Covers,Vocabulary.CoversStatement,Vocabulary.CoversSubject,
        Vocabulary.CoversObject,layout,or_imp,forall_and]

include sem in
private theorem covered :
    V.Covers (graph m f c r t) ↔ V.Covers (graph m g c r t) := by
  have row (z : BNodeId) (k : Bound) :
      V.Covers (restriction z k r t) ↔
      (V.iri rdfType ∧ V.iri owlOnProperty) ∧ V.iri owlRestriction ∧ V.iri r ∧ V.typed t := by
    have name : V.iri k.predicate := sem.names.1 _ (by
      cases k <;> unfold Names.owl <;> decide +kernel)
    simp [Vocabulary.Covers,Vocabulary.CoversStatement,Vocabulary.CoversSubject,
      Vocabulary.CoversObject,restriction,or_imp,forall_and,name]
  simp only [graph,Vocabulary.covers_union]
  rw [layout_coverage (f := f) (g := g)]
  cases f <;> cases g <;> simp only [rows,Vocabulary.covers_union,row,and_self]

include sem in
private theorem truth {G : Graph2004} :
    Spec2004.Satisfies V l G ↔ V.Covers G ∧ ∃ ρ, Edges l ρ G := by
  constructor
  · rintro ⟨cov,ρ,ok⟩
    exact ⟨cov,ρ,fun u mem => (ok u mem).2⟩
  · rintro ⟨cov,ρ,ok⟩
    exact ⟨cov,ρ,fun u mem => ⟨sem.rdf.properties _ _ _ (ok u mem),ok u mem⟩⟩

private theorem edges_union {G H : Graph2004} {ρ : BnodeAssignment i.idom} :
    Edges l ρ (G.union H) ↔ Edges l ρ G ∧ Edges l ρ H := by
  simp only [Edges,Graph2004.union,or_imp,forall_and]

private def selected (i : RDF.Interp) (m : Mode) (c : WfIri) (ρ : BnodeAssignment i.idom) : i.idom :=
  match m with
  | .through => ρ "intersection"
  | _ => i.iIri c

private def Wiring (i : RDF.Interp) (m : Mode) (f : Form) (z a b s u : i.idom) : Prop :=
  match m with
  | .direct => ∀ y ∈ operands f a b, i.iext (i.iIri rdfsSubClassOf) z y
  | .through | .named =>
    i.iext (i.iIri owlIntersectionOf) z s ∧ i.iext (i.iIri rdfFirst) s a ∧
      match f with
      | .exact => i.iext (i.iIri rdfRest) s (i.iIri rdfNil)
      | .pair => i.iext (i.iIri rdfRest) s u ∧ i.iext (i.iIri rdfFirst) u b ∧
          i.iext (i.iIri rdfRest) u (i.iIri rdfNil)

private theorem wiring {ρ : BnodeAssignment i.idom} :
    Edges l ρ (layout m f c) ↔
      Wiring i m f (selected i m c ρ) (ρ "a") (ρ "b") (ρ "head") (ρ "tail") := by
  cases m <;> cases f <;> simp [Edges,layout,intersection,or_imp,forall_and,Wiring,operands,
    selected,denotSubject,Assignment.object]

private theorem links_iff :
    Links i m x (operands f a b) ↔ ∃ s u, Wiring i m f x a b s u := by
  cases m with
  | direct => exact ⟨fun h => ⟨x,x,h⟩,fun ⟨_,_,h⟩ => h⟩
  | through | named =>
    cases f with
    | exact =>
      simp only [Links,operands,SeqIs,Wiring]
      constructor
      · rintro ⟨s,⟨_,first,rest,rfl⟩,edge⟩
        exact ⟨s,x,edge,first,rest⟩
      · rintro ⟨s,_,edge,first,rest⟩
        exact ⟨s,⟨_,first,rest,rfl⟩,edge⟩
    | pair =>
      simp only [Links,operands,SeqIs,Wiring]
      constructor
      · rintro ⟨s,⟨u,first,rest,_,second,last,rfl⟩,edge⟩
        exact ⟨s,u,edge,first,rest,second,last⟩
      · rintro ⟨s,u,edge,first,rest,second,last⟩
        exact ⟨s,⟨u,first,rest,_,second,last,rfl⟩,edge⟩

include h in
private theorem restriction_iff {ρ : BnodeAssignment i.idom} {k : Bound} {z : BNodeId} :
    Edges l ρ (restriction z k r t) ↔ Node i (i.iIri r) (l.typed t) k (ρ z) := by
  simp only [Edges,restriction,or_imp,forall_and,forall_eq,Node,denotSubject,Assignment.object]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun ⟨num,onP⟩ =>
    ⟨(h.vocabulary.properties.onProperty.2 _ _ onP).1,onP,num⟩⟩

include h in
private theorem rows_iff {ρ : BnodeAssignment i.idom} :
    Edges l ρ (rows f r t) ↔ Nodes i (i.iIri r) (l.typed t) f (ρ "a") (ρ "b") := by
  cases f <;> simp only [rows,Nodes,edges_union,restriction_iff h]

private def assign (ρ : BnodeAssignment i.idom) (a b s u : i.idom) : BnodeAssignment i.idom :=
  fun label => if label = "a" then a else if label = "b" then b else
    if label = "head" then s else if label = "tail" then u else ρ label

private theorem preserved {ρ : BnodeAssignment i.idom} {s u : i.idom}
    (prior : Edges l ρ (declaration m c r)) :
    Edges l (assign ρ a b s u) (declaration m c r) := by
  cases m <;> simp [Edges,declaration,or_imp,forall_and,denotSubject,Assignment.object,assign] at *
  all_goals exact prior

private theorem selected_assign {ρ : BnodeAssignment i.idom} {s u : i.idom} :
    selected i m c (assign ρ a b s u) = selected i m c ρ := by
  cases m <;> rfl

include sem in
private theorem satisfies_iff :
    Spec2004.Satisfies V l (graph m f c r t) ↔
    V.Covers (graph m f c r t) ∧
      ∃ ρ a b, Edges l ρ (declaration m c r) ∧ Nodes i (i.iIri r) (l.typed t) f a b ∧
        Links i m (selected i m c ρ) (operands f a b) := by
  rw [truth sem]
  simp only [graph,edges_union,rows_iff sem.tables,wiring,links_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ρ,decl,marked,wire⟩
    exact ⟨ρ,_,_,decl,marked,_,_,wire⟩
  · rintro ⟨ρ,a,b,decl,marked,s,u,wire⟩
    refine ⟨assign ρ a b s u,preserved decl,marked,?_⟩
    rw [selected_assign]
    exact wire

include sem in
/-- Characterise target satisfaction in each source model. Use a
single assignment for the target, independently of the source. -/
theorem target_iff (src : Spec2004.Satisfies V l (graph m f c r t)) :
    Spec2004.Satisfies V l (graph m g c r t) ↔ Witness i (i.iIri r) (l.typed t) m g := by
  obtain ⟨cov,ρ,_,_,decl,nodes,links⟩ := (satisfies_iff sem).mp src
  rw [satisfies_iff sem]
  constructor
  · rintro ⟨_,_,a,b,_,dst,target⟩
    refine ⟨a,b,dst,?_⟩
    intro list
    cases m with
    | direct => contradiction
    | through | named =>
      obtain ⟨s,read,_⟩ := target
      exact ⟨s,read⟩
  · rintro ⟨a,b,dst,seq⟩
    exact ⟨(covered sem).mp cov,ρ,a,b,decl,dst,transfer sem.tables nodes links dst seq⟩

/-- Non-conclusion of WebOnt-equivalentClass-005. Each premise
class is a subclass of a restriction with the same role and count.
The two restriction blank nodes need not share an assignment. -/
def comparison (c d : WfIri) : Graph2004 := fun u =>
  u = ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ∨
  u = ⟨.iri c,rdfType,.iri owlClass⟩ ∨ u = ⟨.iri d,rdfType,.iri owlClass⟩ ∨
  u = ⟨.iri c,owlEquivalentClass,.iri d⟩

include sem in
/-- Class membership can only differ on individuals with exactly the
given count. In particular a model with no such individuals satisfies
the non-conclusion, so cannot establish the negative entailment. -/
theorem comparison_iff {d : WfIri}
    (left : Spec2004.Satisfies V l (graph .direct .exact c r t))
    (right : Spec2004.Satisfies V l (graph .direct .exact d r t))
    (value : p.numbers.value n = l.typed t) :
    Spec2004.Satisfies V l (comparison c d) ↔
      ∀ x, Bound.exactly.holds n (i.iext (i.iIri r) x) →
        (icext i x (i.iIri c) ↔ icext i x (i.iIri d)) := by
  have sub {z : WfIri} (source : Spec2004.Satisfies V l (graph .direct .exact z r t)) :
      icext i (i.iIri z) (i.iIri RDFS.rdfsClass) ∧
      ∀ x, icext i x (i.iIri z) → Bound.exactly.holds n (i.iext (i.iIri r) x) := by
    obtain ⟨_,_,a,_,_,node,link⟩ := (satisfies_iff sem).mp source
    obtain ⟨classZ,_,incl⟩ := (sem.tables.relations.subClassOf _ _).mp
      (link a (by simp [operands]))
    rw [← value] at node
    refine ⟨classZ,fun x hx => (exact_iff sem.tables node x).mp ?_⟩
    simpa [operands] using incl x hx
  obtain ⟨classC,first⟩ := sub left
  obtain ⟨classD,second⟩ := sub right
  let ont : Statement := ⟨.bnode "ontology",rdfType,.iri owlOntology⟩
  let cls (z : WfIri) : Statement := ⟨.iri z,rdfType,.iri owlClass⟩
  have o : graph .direct .exact c r t ont := .inl ⟨by nofun,.inl rfl⟩
  have named (z : WfIri) : graph .direct .exact z r t (cls z) :=
    .inl ⟨by nofun,.inr (.inl rfl)⟩
  constructor
  · rintro ⟨_,ρ,sat⟩ x _
    have edge := (sat _ (.inr (.inr (.inr rfl)))).2
    exact ((sem.tables.relations.equivalentClass _ _).mp edge).2.2 x
  · intro agree
    obtain ⟨lc,α,ls⟩ := left
    obtain ⟨rc,β,rs⟩ := right
    refine ⟨?_,α,?_⟩
    · rintro u (rfl | rfl | rfl | rfl)
      · exact lc _ o
      · exact lc _ (named c)
      · exact rc _ (named d)
      · exact ⟨(lc _ (named c)).1,
          sem.names.1 owlEquivalentClass (by unfold Names.owl; decide +kernel),
          (rc _ (named d)).1⟩
    · rintro u (rfl | rfl | rfl | rfl)
      · exact ls _ o
      · exact ls _ (named c)
      · exact rs _ (named d)
      · have edge := (sem.tables.relations.equivalentClass (i.iIri c) (i.iIri d)).mpr
          ⟨classC,classD,fun x =>
            ⟨fun hx => (agree x (first x hx)).mp hx,fun hx => (agree x (second x hx)).mpr hx⟩⟩
        exact ⟨sem.rdf.properties _ _ _ edge,edge⟩

#print axioms comparison_iff

variable {extra : Assumptions}

/-- The source model must supply precisely the resources in the
target witness. The conditional remains valid for inconsistent
premises. The interpretation, vocabulary and datatype map are fixed
across the two graphs. -/
theorem with_iff :
    EntailsWith extra D multiple (· = graph m f c r t) (· = graph m g c r t) ↔
      ∀ V (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple V l p e (graph m f c r t) →
        Meets extra V l p → Witness i (i.iIri r) (l.typed t) m g := by
  constructor
  · rintro ent V i l p e ⟨sem,sat⟩ ext
    exact (target_iff sem sat).mp
      (ent V i l p e sem ext (by rintro _ rfl; exact sat) _ rfl)
  · rintro all V i l p e sem ext sat _ rfl
    exact (target_iff sem (sat _ rfl)).mpr (all V i l p e ⟨sem,sat _ rfl⟩ ext)

/-- Normative entailment, in either direction and in either tuple mode. -/
theorem entails_iff :
    Rdf2004.Entails D multiple (· = graph m f c r t) (· = graph m g c r t) ↔
      ∀ V (i : RDF.Interp) (l : Assignment i) p e,
        Rdf2004.Satisfies D multiple V l p e (graph m f c r t) →
        Witness i (i.iIri r) (l.typed t) m g := by
  simpa [entails_without,Meets] using
    (with_iff (D := D) (multiple := multiple) (extra := fun _ => False)
      (m := m) (f := f) (g := g) (c := c) (r := r) (t := t))

/-- The unqualified rows of Table 8.4 needed for the conclusion. -/
def TargetRows (i : RDF.Interp) (nn : NonnegativeValues i) : Form → Prop
  | .exact => CardinalityRow i nn .exactly
  | .pair => CardinalityRow i nn .maximum ∧ CardinalityRow i nn .minimum

theorem target_rows {nn : NonnegativeValues i} (all : UnqualifiedCardinalities i nn) :
    TargetRows i nn g := by
  cases g with
  | exact => exact all .exactly
  | pair => exact ⟨all .maximum,all .minimum⟩

include sem in
/-- The exact row alone supplies a target exact count. Conversely
the lower and upper rows suffice for the two bounds. Only an
intersection form calls on the sequence hypothesis of Table 8.1. -/
theorem target_with_rows (sat : Spec2004.Satisfies V l (graph m f c r t))
    (all : TargetRows i p.numbers g) (seq : m ≠ .direct → Sequences i) :
    Spec2004.Satisfies V l (graph m g c r t) := by
  apply (target_iff sem sat).mpr
  obtain ⟨_,_,_,_,_,src,_⟩ := (satisfies_iff sem).mp sat
  have prop := Nodes.property sem.tables src
  obtain ⟨k,eq⟩ := Nodes.number sem.tables src
  rw [← eq]
  have targets : ∃ a b, Nodes i (i.iIri r) (p.numbers.value k) g a b := by
    cases g with
    | exact =>
      obtain ⟨a,ok⟩ := all k _ prop
      exact ⟨a,a,ok⟩
    | pair =>
      obtain ⟨a,hi⟩ := all.1 k _ prop
      obtain ⟨b,lo⟩ := all.2 k _ prop
      exact ⟨a,b,hi,lo⟩
  obtain ⟨a,b,dst⟩ := targets
  exact ⟨a,b,dst,fun need => seq need _⟩

/-- Conditional entailment under just the three unqualified rows
and any required sequence assumption. Existence of such models
remains a separate question. -/
theorem with_cardinalities (rows : extra .unqualifiedCardinalities)
    (seq : m ≠ .direct → extra .sequences) :
    EntailsWith extra D multiple (· = graph m f c r t) (· = graph m g c r t) := by
  rintro V i l p e sem ext sat _ rfl
  exact target_with_rows sem (sat _ rfl) (target_rows (ext _ rows)) (fun h => ext _ (seq h))

/-- The original implication with the whole single-property bundle
is vacuous by `Comprehension.no_model_with_restrictions`. The proof
below isolates the unqualified rows that supply the witnesses. -/
theorem with_comprehension (rows : extra .restrictions)
    (seq : m ≠ .direct → extra .sequences) :
    EntailsWith extra D multiple (· = graph m f c r t) (· = graph m g c r t) := by
  rintro V i l p e sem ext sat _ rfl
  have all : RestrictionsAt V l p.numbers := ext _ rows
  exact target_with_rows sem (sat _ rfl) (target_rows all.2.cardinality) (fun h => ext _ (seq h))

#print axioms exact_iff
#print axioms target_iff
#print axioms with_iff
#print axioms entails_iff
#print axioms target_rows
#print axioms target_with_rows
#print axioms with_cardinalities
#print axioms with_comprehension

end L4Factoidal.OWL.RdfBased.ExactBounds
