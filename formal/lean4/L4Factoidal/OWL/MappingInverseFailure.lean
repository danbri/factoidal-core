/-
OWL 2 Mapping to RDF Graphs (2012) §§3.1.2, 3.2.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Table 11 uses a blank node's owl:inverseOf triple. A separate
owl:ObjectProperty type on that node cannot be a declaration, which
requires an IRI. This argument works even without the inverse edge.
It explicitly rules out other uses of the type triple, including a
class assertion, an object property assertion and an annotation.
-/
import L4Factoidal.OWL.MappingAssignmentFailure

namespace L4Factoidal.OWL.Mapping.InverseFailure
open L4Factoidal.RDF Struct Axioms

/-- Rule out the three alternative assignments using an upper bound
on possible declarations, including built-ins and reified declarations. -/
def Blocked (ds : Declarations) : Prop :=
  ¬ ds .cls owlObjectProperty ∧ ¬ ds .objectProperty rdfType ∧ ¬ ds .annotationProperty rdfType

def Failure (g : GraphDen) (d : Declarations) : Prop :=
  (∃ b, typeTriple (.bnode b) owlObjectProperty ∈ g) ∧ Blocked (AllDecl (table6 g) d)

variable {g u : GraphDen} {d : Declarations} {a : Assignments}
    {b : BNodeId} {r : Occurrence} {k : WfIri}

/-- No such type occurs in the indicated footprint. -/
private def Clean (u : GraphDen) : Prop :=
  ∀ b, typeTriple (.bnode b) owlObjectProperty ∉ u

private theorem union {s t : GraphDen} (a : Clean s) (b : Clean t) :
    Clean (s ∪ t) := fun x m => m.elim (a x) (b x)

private theorem other {p : WfIri} {s : Subject} {o : Term}
    (ne : p ≠ rdfType) : Clean {⟨s,p,o⟩} :=
  fun _ eq => ne (congrArg Triple.p eq).symm

private theorem typed {s : Subject} (ne : k ≠ owlObjectProperty) : Clean {typeTriple s k} :=
  fun _ eq => ne (Term.iri.inj (congrArg Triple.o eq)).symm

private theorem named {i p : WfIri} {o : Term} : Clean {⟨.iri i,p,o⟩} := by
  intro b eq
  cases eq

private theorem sequence {h : Term} {ys : List Term} (seq : Sequence h ys u) : Clean u := by
  obtain ⟨cells,pat,least⟩ := seq
  let safe : GraphDen := ⟨fun t => t.p ≠ rdfType⟩
  have inside {a c} (m : ListPattern u a c) : ListPattern safe a c := by
    induction m with
    | nil => exact .nil
    | cons _ _ _ fresh ih =>
      exact .cons (by decide : rdfFirst ≠ rdfType) (by decide : rdfRest ≠ rdfType) ih fresh
  exact fun _ mem => least (inside pat) mem rfl

private theorem assigned {α : Type} {f : Subject → Option α} {h : Term} {ys : List α}
    (seq : Axioms.Assigned f h ys u) : Clean u := by
  obtain ⟨_,seq,_⟩ := seq
  exact sequence seq

private theorem framed {t : Triple} (ne : k ≠ owlObjectProperty) : Clean (frame k b t) := by
  rintro x (ty | src | prop | target)
  · exact ne (Term.iri.inj (congrArg Triple.o ty)).symm
  · exact (by decide : rdfType ≠ owlAnnotatedSource) (congrArg Triple.p src)
  · exact (by decide : rdfType ≠ owlAnnotatedProperty) (congrArg Triple.p prop)
  · exact (by decide : rdfType ≠ owlAnnotatedTarget) (congrArg Triple.p target)

private theorem facets {fs : List (BNodeId × WfIri × WfLiteral)} :
    Clean (facetEdges fs) := by
  rintro _ ⟨_,_,eq⟩
  cases congrArg Triple.o eq

private theorem data {r : DataRange} (row : DataRule a b r u g) : Clean u := by
  cases row <;> unfold dataEdges
  all_goals
    repeat' first | apply union | exact typed (by decide) | exact other (by decide) |
      exact facets | apply sequence; assumption

private theorem cls {c : ClassExpr} (row : ClassRule a b c u) : Clean u := by
  cases row <;> simp only [classEdges, restrictionEdges, propertiesEdges]
  all_goals
    repeat' first | apply union | exact typed (by decide) | exact other (by decide) |
      apply sequence; assumption

private theorem compound (row : Compound a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> try simp only [membersSide, negativeSide]
  case' differentIndividuals _ _ spelling _ _ => rcases spelling with rfl | rfl
  all_goals
    repeat' first | apply union | exact typed (by decide) | exact other (by decide) |
      apply sequence; assumption | apply assigned; assumption

private theorem legacy (row : Legacy a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> apply union named
  all_goals first | exact fun _ h => h | apply sequence; assumption | apply assigned; assumption

private theorem extra (m : Pattern) : Clean m.extra := by
  unfold Pattern.extra
  split
  · exact framed (by decide)
  · exact fun _ h => h

private theorem binary (row : Binary a r) (bd : AssignmentFailure.Bounds u d a)
    (bad : Blocked d) : Clean {r.main} := by
  cases row <;> first
    | exact named
    | exact other (by decide)
    | exact typed (by decide)
    | skip
  case characteristic ch _ _ _ => cases ch <;> exact typed (by decide)
  case classAssertion _ y _ ce =>
    intro b eq
    have value : Term.iri owlObjectProperty = y.toTerm := congrArg Triple.o eq
    have cls := bd.ce _ _ ce
    rw [← value] at cls
    exact bad.1 cls
  case objectPropertyAssertion _ _ y _ op =>
    intro b eq
    have key : rdfType = y := congrArg Triple.p eq
    subst y
    exact bad.2.1 (bd.op _ _ op)
  case dataPropertyAssertion => intro _ eq; cases eq
  case annotationProperty ann => cases ann <;> exact named

private theorem pattern {m : Pattern} (row : Table16 a m.row m.side)
    (bd : AssignmentFailure.Bounds u d a) (bad : Blocked d) : Clean m.triples := by
  rintro b (main | side | more)
  · rcases row with ⟨bin,_⟩ | comp
    · exact binary bin bd bad b main
    · exact compound comp b (.inl main)
  · rcases row with ⟨_,e⟩ | comp
    · rw [e] at side
      exact side
    · exact compound comp b (.inr side)
  · exact extra m b more

private theorem survivesExpr {z : Assignments} {out : GraphDen} (run : Expressions.Run a u z out)
    (mem : typeTriple (.bnode b) owlObjectProperty ∈ u) :
    typeTriple (.bnode b) owlObjectProperty ∈ out := by
  apply Classical.byContradiction
  intro gone
  obtain ⟨_,_,_,_,_,_,used,row⟩ := run.accounted mem gone
  rcases row with ⟨_,_,inv,_⟩ | ⟨_,_,dr,_⟩ | ⟨_,_,ce,_⟩
  · cases inv
    exact other (by decide : owlInverseOf ≠ rdfType) b used
  · exact data dr b used
  · exact cls ce b used

private theorem survivesAnn {s t : ANN.State} {AP : WfIri → Prop}
    (run : ANN.Run AP s t) (no : ¬ AP rdfType)
    (mem : typeTriple (.bnode b) owlObjectProperty ∈ s.graph) :
    typeTriple (.bnode b) owlObjectProperty ∈ t.graph := by
  induction run with
  | done => exact mem
  | next step _ ih =>
    cases step with
    | @take m v xs ok _ =>
      refine ih ⟨mem,fun used => ?_⟩
      have main : typeTriple (.bnode b) owlObjectProperty = m.main := by
        unfold ANN.Pattern.triples at used
        split at used
        · exact used
        · exact used.resolve_right (framed (k := owlAnnotation) (by decide) b)
      have ap := ok.2.1
      rw [← main] at ap
      exact no ap

private theorem kept (h : Header) (mem : typeTriple (.bnode b) owlObjectProperty ∈ g) :
    typeTriple (.bnode b) owlObjectProperty ∈ declarationResidual (h.residual g) := by
  refine ⟨_, ⟨⟨mem,?_⟩,?_⟩, .inl ⟨fun r => r.1.1,rfl⟩⟩
  · rintro ⟨_,⟨_,obj⟩ | ⟨imp,_⟩ | ⟨ver,_⟩⟩
    · exact (by decide : owlObjectProperty ≠ owlOntology) (Term.iri.inj obj)
    · exact (by decide : rdfType ≠ owlImports) imp
    · exact (by decide : rdfType ≠ owlVersionIRI) ver
  · simp +decide [Redundant,typeTriple]

theorem Failure.no_parses {ont : StructuralOntology} (failure : Failure g d) :
    ¬ Parses g d ont := by
  obtain ⟨⟨b,mem⟩,bad⟩ := failure
  rintro ⟨der,_⟩
  have ann := survivesAnn der.prepared.run
    (fun h => bad.2.2 (AssignmentFailure.more der.header _ _ h)) (kept der.header mem)
  have expr := survivesExpr der.expressions ann
  by_cases last : typeTriple (.bnode b) owlObjectProperty ∈ der.afterAxioms
  · obtain ⟨_,_,row,used,_⟩ := der.compatibility.accounted last
    exact legacy row b used
  obtain ⟨m,row,used,_⟩ := der.axioms.accounted expr last
  exact pattern (m := m) row (AssignmentFailure.upper der) bad b used

theorem Failure.no_maps {ont : StructuralOntology} {fetch : WfIri → Option GraphDen}
    (bad : Failure g d) (none : ∀ x j, (⟨x,owlImports,.iri j⟩ : Triple) ∉ g) :
    ¬ Maps fetch g d ont :=
  fun maps => bad.no_parses ((Maps.no_imports none).mp maps)

#print axioms Failure.no_parses
#print axioms Failure.no_maps
end L4Factoidal.OWL.Mapping.InverseFailure
