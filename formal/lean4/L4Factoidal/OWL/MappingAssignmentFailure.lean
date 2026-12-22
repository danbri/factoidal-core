/-
OWL 2 Mapping to RDF Graphs (2012), §§3.1.2 and 3.2, Tables 4–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Necessary conditions on triples with IRI subjects. A triple of this
shape cannot be hidden inside a list, reification or expression match.
IRI assignments come from declarations. A blank-node class expression
or data range must have had a matching type triple. We use upper bounds
on possible assignments so that no choice of parsing order is assumed.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

namespace AssignmentFailure
open Axioms

/-- Properties of structural rows for which this test imposes no
assignment check. Equivalence and range are treated separately. -/
def other : List WfIri :=
  [rdfType,owlImports,owlVersionIRI,rdfsSubClassOf,owlDisjointWith,
   rdfsSubPropertyOf,owlEquivalentProperty,owlPropertyDisjointWith,
   rdfsDomain,owlInverseOf,owlSameAs,owlDifferentFrom,owlDisjointUnionOf,
   owlPropertyChainAxiom,owlHasKey,owlComplementOf,owlUnionOf,owlIntersectionOf,owlOneOf]

def ClassTarget (g : GraphDen) (d : Declarations) : Term → Prop
  | .iri i => d .cls i
  | .bnode b => typeTriple (.bnode b) owlClass ∈ g ∨ typeTriple (.bnode b) owlRestriction ∈ g
  | _ => False

def DataTarget (g : GraphDen) (d : Declarations) : Term → Prop
  | .iri i => d .datatype i
  | .bnode b => typeTriple (.bnode b) rdfsDatatype ∈ g ∨ typeTriple (.bnode b) owlDataRange ∈ g
  | _ => False

def Role (d : Declarations) (k : EntityKind) : Subject → Prop
  | .iri i => d k i
  | .bnode _ => True

/-- A possible way to consume the triple. Property assertions and
annotations remain alternatives even for a reserved predicate, since
structural legality of declarations is a separate obligation. -/
def Possible (g : GraphDen) (d : Declarations) (t : Triple) : Prop :=
  t.p ∈ other ∨ d .annotationProperty t.p ∨ d .objectProperty t.p ∨ d .dataProperty t.p ∨
  (t.p = owlEquivalentClass ∧
    ((ClassTarget g d t.s.toTerm ∧ ClassTarget g d t.o) ∨
     (DataTarget g d t.s.toTerm ∧ DataTarget g d t.o))) ∨
  (t.p = rdfsRange ∧
    ((Role d .objectProperty t.s ∧ ClassTarget g d t.o) ∨
     (Role d .dataProperty t.s ∧ DataTarget g d t.o) ∨ Role d .annotationProperty t.s))

variable {g u : GraphDen} {d : Declarations} {a : Assignments}
    {i p : WfIri} {o : Term} {b : BNodeId}

/-- Upper bounds on the five partial maps. Blank-node targets need
the corresponding type evidence in the graph. -/
structure Bounds (g : GraphDen) (d : Declarations) (a : Assignments) : Prop where
  ce : ∀ x c, a.CE x = some c → ClassTarget g d x.toTerm
  dr : ∀ x r, a.DR x = some r → DataTarget g d x.toTerm
  op : ∀ x q, a.OPE x = some q → Role d .objectProperty x
  dp : ∀ x q, a.DPE x = some q → Role d .dataProperty x
  ap : ∀ x q, a.AP x = some q → Role d .annotationProperty x

private theorem starts {ds : Declarations} (sub : ∀ k j, ds k j → d k j) :
    Bounds g d (initial ds) := by
  constructor <;> intro x v hit <;> cases x <;>
    simp only [initial, assignEntities, initialEntity] at hit <;> try contradiction
  all_goals
    split at hit
    · rename_i h
      exact sub _ _ h
    · contradiction

private theorem advance {f : GraphDen} {a' : Assignments} (ok : Bounds g d a)
    (rule : Expressions.Rule a u f a') (sub : f ⊆ g) : Bounds g d a' := by
  cases rule with
  | inverse _ =>
    refine ⟨ok.ce,ok.dr,?_,ok.dp,ok.ap⟩
    intro x q hit
    cases x with
    | iri i => exact ok.op _ q (by simpa [Expressions.put] using hit)
    | bnode => exact trivial
  | data data =>
    refine ⟨ok.ce,?_,ok.op,ok.dp,ok.ap⟩
    intro x r hit
    simp only [Expressions.put] at hit
    split at hit
    · subst x
      exact data.typed.imp (fun h => sub h) (fun h => sub h)
    · exact ok.dr x r hit
  | cls cls =>
    refine ⟨?_,ok.dr,ok.op,ok.dp,ok.ap⟩
    intro x c hit
    simp only [Expressions.put] at hit
    split at hit
    · subst x
      exact cls.type_mem.imp (fun h => sub h) (fun h => sub h)
    · exact ok.ce x c hit

private theorem bounds {z : Assignments} {r : GraphDen} (run : Expressions.Run a u z r)
    (ok : Bounds g d a) (sub : u ⊆ g) : Bounds g d z := by
  induction run with
  | done => exact ok
  | step _ row inside _ _ ih =>
    exact ih (advance ok row fun _ h => sub (inside h)) (fun _ h => sub h.1)

/-! ## The subject of an auxiliary triple is always a blank node -/

private def Auxiliary (u : GraphDen) : Prop :=
  ∀ i p o, (⟨.iri i,p,o⟩ : Triple) ∉ u

private theorem auxUnion {s t : GraphDen} (a : Auxiliary s) (b : Auxiliary t) :
    Auxiliary (s ∪ t) := fun i p o h => h.elim (a i p o) (b i p o)

private theorem auxOne {p : WfIri} {o : Term} :
    Auxiliary {⟨.bnode b,p,o⟩} := by
  intro i p o
  simp

private theorem auxSeq {h : Term} {ys : List Term} (seq : Sequence h ys u) :
    Auxiliary u := by
  obtain ⟨cells,pat,least⟩ := seq
  let blank : GraphDen := ⟨fun t => ∃ b, t.s = .bnode b⟩
  have inside {a c} (m : ListPattern u a c) : ListPattern blank a c := by
    induction m with
    | nil => exact .nil
    | cons _ _ _ fresh ih => exact .cons ⟨_,rfl⟩ ⟨_,rfl⟩ ih fresh
  intro i p o mem
  obtain ⟨_,eq⟩ := least (inside pat) mem
  contradiction

private theorem auxAssigned {α : Type} {f : Subject → Option α} {h : Term} {ys : List α}
    (seq : Axioms.Assigned f h ys u) : Auxiliary u := by
  obtain ⟨_,seq,_⟩ := seq
  exact auxSeq seq

private theorem auxFrame {k : WfIri} {t : Triple} : Auxiliary (frame k b t) := by
  rintro i p o (bad | bad | bad | bad) <;> cases bad

private theorem auxFacet {fs : List (BNodeId × WfIri × WfLiteral)} :
    Auxiliary (facetEdges fs) := by
  rintro i p o ⟨_,_,bad⟩
  cases bad

private theorem auxData {r : DataRange} (row : DataRule a b r u g) : Auxiliary u := by
  cases row <;> unfold dataEdges typeTriple
  all_goals
    repeat' first | apply auxUnion | exact auxOne | exact auxFacet | apply auxSeq; assumption

private theorem auxClass {c : ClassExpr} (row : ClassRule a b c u) : Auxiliary u := by
  cases row <;> simp only [classEdges, restrictionEdges, propertiesEdges, typeTriple]
  all_goals
    repeat' first | apply auxUnion | exact auxOne | apply auxSeq; assumption

private theorem auxCompound {r : Occurrence} (row : Compound a r u) : Auxiliary u := by
  cases row <;> try simp only [membersSide, negativeSide]
  all_goals
    repeat' first | apply auxUnion | exact auxOne | apply auxSeq; assumption |
      apply auxAssigned; assumption

private theorem auxLegacy {r : Occurrence} (row : Legacy a r u) : Auxiliary u := by
  cases row <;> first | exact fun _ _ _ h => h | apply auxSeq; assumption |
    apply auxAssigned; assumption

private theorem auxExtra (m : Pattern) : Auxiliary m.extra := by
  unfold Pattern.extra
  split
  · exact auxFrame
  · exact fun _ _ _ h => h

private theorem survivesExpr {z : Assignments} {r : GraphDen} (run : Expressions.Run a u z r)
    (mem : (⟨.iri i,p,o⟩ : Triple) ∈ u) : (⟨.iri i,p,o⟩ : Triple) ∈ r := by
  apply Classical.byContradiction
  intro gone
  obtain ⟨_,_,_,_,_,_,used,row⟩ := run.accounted mem gone
  rcases row with ⟨_,_,inv,_⟩ | ⟨_,_,data,_⟩ | ⟨_,_,cls,_⟩
  · cases inv; exact auxOne i p o used
  · exact auxData data i p o used
  · exact auxClass cls i p o used

private theorem survivesAnn {s t : ANN.State} {AP : WfIri → Prop}
    (run : ANN.Run AP s t) (no : ¬ AP p) (mem : (⟨.iri i,p,o⟩ : Triple) ∈ s.graph) :
    (⟨.iri i,p,o⟩ : Triple) ∈ t.graph := by
  induction run with
  | done => exact mem
  | next step _ ih =>
    cases step with
    | @take m v xs ok _ =>
      refine ih ⟨mem,fun used => ?_⟩
      have main : (⟨.iri i,p,o⟩ : Triple) = m.main := by
        unfold ANN.Pattern.triples at used
        split at used
        · exact used
        · exact used.resolve_right (auxFrame i p o)
      have ap := ok.2.1
      rw [← main] at ap
      exact no ap

private theorem binary {r : Occurrence} (row : Binary a r) (bd : Bounds g d a) :
    Possible g d r.main := by
  cases row <;> dsimp only [Possible,typeTriple] <;> try exact .inl (by decide)
  case equivalentClasses left right =>
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl,.inl ⟨bd.ce _ _ left,bd.ce _ _ right⟩⟩))))
  case objectPropertyRange prop cls =>
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl,.inl ⟨bd.op _ _ prop,bd.ce _ _ cls⟩⟩))))
  case dataPropertyRange prop data =>
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl,.inr (.inl ⟨bd.dp _ _ prop,bd.dr _ _ data⟩)⟩))))
  case datatypeDefinition left right =>
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl,.inr ⟨bd.dr _ _ left,bd.dr _ _ right⟩⟩))))
  case objectPropertyAssertion op => exact .inr (.inr (.inl (bd.op _ _ op)))
  case dataPropertyAssertion dp _ => exact .inr (.inr (.inr (.inl (bd.dp _ _ dp))))
  case annotationProperty ann =>
    cases ann <;> dsimp only <;> try exact .inl (by decide)
    case range ap =>
      exact .inr (.inr (.inr (.inr (.inr ⟨rfl,.inr (.inr (bd.ap _ _ ap))⟩))))

private theorem ordinary {m : Pattern} (row : Table16 a m.row m.side) (bd : Bounds g d a)
    (mem : (⟨.iri i,p,o⟩ : Triple) ∈ m.triples) : Possible g d ⟨.iri i,p,o⟩ := by
  have main : (⟨.iri i,p,o⟩ : Triple) = m.row.main := by
    rcases mem with main | side | extra
    · exact main
    · rcases row with ⟨_,empty⟩ | c
      · rw [empty] at side; exact False.elim side
      · exact (auxCompound c i p o side).elim
    · exact (auxExtra m i p o extra).elim
  rw [main]
  rcases row with ⟨bin,_⟩ | comp
  · exact binary bin bd
  · generalize m.side = u at comp
    generalize m.row = r at comp ⊢
    cases comp <;> dsimp only [Possible,typeTriple] <;> exact .inl (by decide)

private theorem legacy {r : Occurrence} (row : Legacy a r u)
    (mem : (⟨.iri i,p,o⟩ : Triple) ∈ ({r.main} ∪ u : GraphDen)) :
    Possible g d ⟨.iri i,p,o⟩ := by
  have main : (⟨.iri i,p,o⟩ : Triple) = r.main := mem.resolve_right (auxLegacy row i p o)
  rw [main]
  cases row <;> dsimp only [Possible] <;> exact .inl (by decide)

private theorem kept (h : Header) (mem : (⟨.iri i,p,o⟩ : Triple) ∈ g)
    (special : p ∉ other) :
    (⟨.iri i,p,o⟩ : Triple) ∈ declarationResidual (h.residual g) := by
  have nt : p ≠ rdfType := fun eq => special (eq.symm ▸ List.mem_cons_self)
  refine ⟨⟨.iri i,p,o⟩, ⟨⟨mem,?_⟩,fun r => nt r.1⟩, .inl ⟨fun r => nt r.1.2,rfl⟩⟩
  rintro ⟨_,ty | edge⟩
  · exact nt ty.1
  cases o <;> try contradiction
  rcases edge with ⟨eq,_⟩ | ⟨eq,_⟩
  · exact special (by have he : p = owlImports := eq; rw [he]; decide)
  · exact special (by have he : p = owlVersionIRI := eq; rw [he]; decide)

private theorem larger (h : Header) : declarationResidual (h.residual g) ⊆ table6 g := by
  rintro _ ⟨t,ht,e⟩
  exact ⟨t,ht.1.1,e⟩

theorem more (h : Header) (k : EntityKind) (j : WfIri)
    (ok : AllDecl (declarationResidual (h.residual g)) d k j) :
    AllDecl (table6 g) d k j := by
  rcases ok with (direct | ⟨b,reif⟩) | rest
  · exact .inl (.inl (larger h direct))
  · exact .inl (.inr ⟨b,fun _ hx => larger h (reif hx)⟩)
  · exact .inr rest

/-- The bounds also apply to expressions and assertions on blank nodes. -/
theorem upper (der : Derivation g d) :
    Bounds (table6 g) (AllDecl (table6 g) d) der.maps :=
  bounds der.expressions (starts (more der.header))
    (fun _ h => larger der.header (der.prepared.subset h))

/-- A successful derivation must explain each IRI-subject triple.
Apply Table 6 to the whole graph to overestimate the declarations
available after Tables 4–6. This avoids selecting a header. -/
theorem necessary (der : Derivation g d) (mem : (⟨.iri i,p,o⟩ : Triple) ∈ g) :
    Possible (table6 g) (AllDecl (table6 g) d) ⟨.iri i,p,o⟩ := by
  by_cases special : p ∈ other
  · exact .inl special
  by_cases annotation : AllDecl (table6 g) d .annotationProperty p
  · exact .inr (.inl annotation)
  have ann := survivesAnn der.prepared.run (p := p)
    (fun ap => annotation (more der.header _ _ ap)) (kept der.header mem special)
  have expr := survivesExpr der.expressions ann
  by_cases last : (⟨.iri i,p,o⟩ : Triple) ∈ der.afterAxioms
  · obtain ⟨_,_,row,used,_⟩ := der.compatibility.accounted last
    exact legacy row used
  obtain ⟨m,row,used,_⟩ := der.axioms.accounted expr last
  exact ordinary (m := m) row (upper der) used

/-- A certificate of impossible assignments on the graph after
§3.1.1 includes, with the indicated imported declarations. -/
def Failure (g : GraphDen) (d : Declarations) : Prop :=
  ∃ i p o, (⟨.iri i,p,o⟩ : Triple) ∈ g ∧
    ¬ Possible (table6 g) (AllDecl (table6 g) d) ⟨.iri i,p,o⟩

theorem Failure.no_parses {ont : StructuralOntology} (bad : Failure g d) : ¬ Parses g d ont := by
  obtain ⟨_,_,_,mem,blocked⟩ := bad
  rintro ⟨der,_⟩
  exact blocked (necessary der mem)

theorem Failure.no_maps {ont : StructuralOntology} {fetch : WfIri → Option GraphDen}
    (bad : Failure g d) (none : ∀ x j, (⟨x,owlImports,.iri j⟩ : Triple) ∉ g) :
    ¬ Maps fetch g d ont :=
  fun maps => bad.no_parses ((Maps.no_imports none).mp maps)

#print axioms necessary
#print axioms Failure.no_parses
#print axioms Failure.no_maps

end AssignmentFailure
end L4Factoidal.OWL.Mapping
