/-
OWL 2 Mapping to RDF Graphs, 11 December 2012, §1 and §§3.1–3.2.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Table 3 consumes rdf:first and rdf:rest, with rdf:nil the only IRI
terminator. A list type is removed separately by Table 5. Its y and
z are node variables (§1), so a literal rdf:first does not supply y.
The two tests below require a triple that no stage can consume, even
if a different reading of the cell gives a valid sequence.
-/
import L4Factoidal.OWL.MappingAssignmentFailure

namespace L4Factoidal.OWL.Mapping.ListTypeFailure
open L4Factoidal.RDF Struct Axioms

/-- The two shapes considered on blank nodes. -/
def Shape (p k : WfIri) : Prop :=
  (p = rdfType ∧ k = rdfList) ∨ (p = rdfRest ∧ k ≠ rdfNil)

/-- The upper bound on declarations includes reifications, built-ins
and the results of Table 6. A data property assertion requires a
literal object and cannot consume either shape. -/
def Blocked (g : GraphDen) (ds : Declarations) (b : BNodeId) (p k : WfIri) : Prop :=
  Shape p k ∧ ¬ ds .objectProperty p ∧ ¬ ds .annotationProperty p ∧
  (p = rdfType → ¬ ds .cls k ∧ ¬ (NodeEdge g (.bnode b) rdfFirst ∧ NodeEdge g (.bnode b) rdfRest))

def Failure (g : GraphDen) (d : Declarations) : Prop :=
  ∃ b p k, (⟨.bnode b,p,.iri k⟩ : Triple) ∈ g ∧ Blocked g (AllDecl (table6 g) d) b p k

variable {g u : GraphDen} {d : Declarations} {a : Assignments}
    {p k : WfIri} {b : BNodeId} {r : Occurrence}

/-- A graph of auxiliary triples excludes both shapes. -/
private def Clean (u : GraphDen) : Prop :=
  ∀ b p k, Shape p k → (⟨.bnode b,p,.iri k⟩ : Triple) ∉ u

private theorem cleanUnion {s t : GraphDen} (a : Clean s) (b : Clean t) :
    Clean (s ∪ t) := fun x p k h mem => mem.elim (a x p k h) (b x p k h)

private theorem cleanOther {p : WfIri} {s : Subject} {o : Term}
    (ne : p ≠ rdfType ∧ p ≠ rdfRest) : Clean {⟨s,p,o⟩} := by
  rintro b q k (⟨rfl,_⟩ | ⟨rfl,_⟩) eq
  · exact ne.1 (congrArg Triple.p eq).symm
  · exact ne.2 (congrArg Triple.p eq).symm

private theorem cleanType {s : Subject} (ne : k ≠ rdfList) : Clean {typeTriple s k} := by
  rintro b q j (⟨rfl,rfl⟩ | ⟨rfl,_⟩) eq
  · exact ne (Term.iri.inj (congrArg Triple.o eq)).symm
  · exact (by decide : rdfRest ≠ rdfType) (congrArg Triple.p eq)

private theorem cleanNamed {i p : WfIri} {o : Term} : Clean {⟨.iri i,p,o⟩} := by
  intro b q j h
  simp

private theorem cleanTail {t : Term} {c : Collection} (m : ListPattern u t c) :
    Clean {⟨.bnode b,rdfRest,t⟩} := by
  rintro y q k (⟨rfl,_⟩ | ⟨rfl,ne⟩) eq
  · exact (by decide : rdfType ≠ rdfRest) (congrArg Triple.p eq)
  have hit : Term.iri k = t := congrArg Triple.o eq
  cases m
  · exact ne (Term.iri.inj hit)
  · contradiction

/-- The least footprint cannot contain a bad edge, even when the
ambient graph contains both a valid edge and a bad one. -/
private theorem cleanSeq {h : Term} {ys : List Term} (seq : Sequence h ys u) : Clean u := by
  obtain ⟨cells,pat,least⟩ := seq
  let safe : GraphDen := ⟨fun t => Clean {t}⟩
  have inside {a c} (m : ListPattern u a c) : ListPattern safe a c := by
    induction m with
    | nil => exact .nil
    | cons _ _ more fresh ih =>
      exact .cons (cleanOther (by decide)) (cleanTail more) ih fresh
  intro b p k shape mem
  have ok : Clean {⟨.bnode b,p,.iri k⟩} := least (inside pat) mem
  exact ok b p k shape rfl

private theorem cleanAssigned {α : Type} {f : Subject → Option α} {h : Term} {ys : List α}
    (seq : Axioms.Assigned f h ys u) : Clean u := by
  obtain ⟨_,seq,_⟩ := seq
  exact cleanSeq seq

private theorem cleanFrame {t : Triple} (ne : k ≠ rdfList) : Clean (frame k b t) := by
  rintro x p j shape (ty | src | prop | target)
  · exact cleanType (s := .bnode b) ne x p j shape ty
  · exact cleanOther (p := owlAnnotatedSource) (s := .bnode b) (o := t.s.toTerm)
      (by decide) x p j shape src
  · exact cleanOther (p := owlAnnotatedProperty) (s := .bnode b) (o := .iri t.p)
      (by decide) x p j shape prop
  · exact cleanOther (p := owlAnnotatedTarget) (s := .bnode b) (o := t.o)
      (by decide) x p j shape target

private theorem cleanFacet {fs : List (BNodeId × WfIri × WfLiteral)} :
    Clean (facetEdges fs) := by
  rintro x p j _ ⟨_,_,bad⟩
  cases bad

private theorem cleanData {r : DataRange} (row : DataRule a b r u g) : Clean u := by
  cases row <;> unfold dataEdges
  all_goals
    repeat' first | apply cleanUnion | exact cleanType (by decide) | exact cleanOther (by decide) |
      exact cleanFacet | apply cleanSeq; assumption

private theorem cleanClass {c : ClassExpr} (row : ClassRule a b c u) : Clean u := by
  cases row <;> simp only [classEdges, restrictionEdges, propertiesEdges]
  all_goals
    repeat' first | apply cleanUnion | exact cleanType (by decide) | exact cleanOther (by decide) |
      apply cleanSeq; assumption

private theorem cleanCompound (row : Compound a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> try simp only [membersSide, negativeSide]
  case' differentIndividuals _ _ spelling _ _ => rcases spelling with rfl | rfl
  all_goals
    repeat' first | apply cleanUnion | exact cleanType (by decide) | exact cleanOther (by decide) |
      apply cleanSeq; assumption | apply cleanAssigned; assumption

private theorem cleanLegacy (row : Legacy a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> apply cleanUnion cleanNamed
  all_goals first | exact fun _ _ _ _ h => h | apply cleanSeq; assumption |
    apply cleanAssigned; assumption

private theorem cleanExtra (m : Pattern) : Clean m.extra := by
  unfold Pattern.extra
  split
  · exact cleanFrame (by decide)
  · exact fun _ _ _ _ h => h

private theorem excludes {t : Triple} (ok : Clean {t}) (shape : Shape p k) :
    (⟨.bnode b,p,.iri k⟩ : Triple) ≠ t := fun eq => ok b p k shape eq

private theorem noBinary (row : Binary a r) (bd : AssignmentFailure.Bounds u d a)
    (bad : Blocked g d b p k) : (⟨.bnode b,p,.iri k⟩ : Triple) ≠ r.main := by
  cases row <;> first
    | exact excludes cleanNamed bad.1
    | exact excludes (cleanOther (by decide)) bad.1
    | exact excludes (cleanType (by decide)) bad.1
    | skip
  case characteristic ch _ _ _ => cases ch <;> exact excludes (cleanType (by decide)) bad.1
  case classAssertion _ y _ ce =>
    intro eq
    have key : p = rdfType := congrArg Triple.p eq
    have value : Term.iri k = y.toTerm := congrArg Triple.o eq
    have cls := bd.ce _ _ ce
    rw [← value] at cls
    exact (bad.2.2.2 key).1 cls
  case objectPropertyAssertion _ _ y _ op =>
    intro eq
    have key : p = y := congrArg Triple.p eq
    subst p
    exact bad.2.1 (bd.op _ _ op)
  case dataPropertyAssertion => intro eq; cases eq
  case annotationProperty ann => cases ann <;> exact excludes cleanNamed bad.1

private theorem noMatch {m : Pattern} (row : Table16 a m.row m.side)
    (bd : AssignmentFailure.Bounds u d a) (bad : Blocked g d b p k)
    (used : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ m.triples) : False := by
  have aux : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ ({m.row.main} ∪ m.side : GraphDen) := by
    rcases used with main | side | extra
    · exact .inl main
    · exact .inr side
    · exact (cleanExtra m _ _ _ bad.1 extra).elim
  rcases row with ⟨bin,empty⟩ | comp
  · rw [empty] at aux
    exact noBinary bin bd bad (aux.resolve_right fun h => h)
  · exact cleanCompound comp _ _ _ bad.1 aux

private theorem survivesExpr {z : Assignments} {out : GraphDen} (run : Expressions.Run a u z out)
    (shape : Shape p k) (mem : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ u) :
    (⟨.bnode b,p,.iri k⟩ : Triple) ∈ out := by
  apply Classical.byContradiction
  intro gone
  obtain ⟨_,_,_,_,_,_,used,row⟩ := run.accounted mem gone
  rcases row with ⟨_,_,inv,_⟩ | ⟨_,_,data,_⟩ | ⟨_,_,cls,_⟩
  · cases inv; exact excludes (cleanOther (by decide)) shape used
  · exact cleanData data b p k shape used
  · exact cleanClass cls b p k shape used

private theorem survivesAnn {s t : ANN.State} {AP : WfIri → Prop}
    (run : ANN.Run AP s t) (shape : Shape p k) (no : ¬ AP p)
    (mem : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ s.graph) :
    (⟨.bnode b,p,.iri k⟩ : Triple) ∈ t.graph := by
  induction run with
  | done => exact mem
  | next step _ ih =>
    cases step with
    | @take m v xs ok _ =>
      refine ih ⟨mem,fun used => ?_⟩
      have main : (⟨.bnode b,p,.iri k⟩ : Triple) = m.main := by
        unfold ANN.Pattern.triples at used
        split at used
        · exact used
        · exact used.resolve_right (cleanFrame (k := owlAnnotation) (by decide) b p k shape)
      have ap := ok.2.1
      rw [← main] at ap
      exact no ap

private theorem kept (h : Header) (bad : Blocked g d b p k)
    (mem : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ g) :
    (⟨.bnode b,p,.iri k⟩ : Triple) ∈ declarationResidual (h.residual g) := by
  refine ⟨⟨.bnode b,p,.iri k⟩, ⟨⟨mem,?_⟩,?_⟩, .inl ⟨fun r => r.1.1,rfl⟩⟩
  · rintro ⟨_,⟨ty,obj⟩ | ⟨imp,_⟩ | ⟨ver,_⟩⟩
    all_goals rcases bad.1 with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    all_goals first
      | exact (by decide : owlOntology ≠ rdfList) (Term.iri.inj obj).symm
      | exact (by decide : rdfRest ≠ rdfType) ty
      | exact (by decide : rdfType ≠ owlImports) imp
      | exact (by decide : rdfRest ≠ owlImports) imp
      | exact (by decide : rdfType ≠ owlVersionIRI) ver
      | exact (by decide : rdfRest ≠ owlVersionIRI) ver
  · rintro ⟨ty,red⟩
    have eq : k = rdfList := by
      rcases bad.1 with ⟨_,e⟩ | ⟨rfl,_⟩
      · exact e
      · exact ((by decide : rdfRest ≠ rdfType) ty).elim
    subst k
    rcases red with obj | ⟨obj,_⟩ | ⟨obj,_⟩ | ⟨obj,_⟩ | ⟨_,first,rest⟩
    · exact (by decide : rdfList ≠ owlOntology) (Term.iri.inj obj)
    · exact (by decide : rdfList ≠ rdfsClass) (Term.iri.inj obj)
    · exact (by decide : rdfList ≠ owlClass) (Term.iri.inj obj)
    · exact (by decide : rdfList ≠ rdfProperty) (Term.iri.inj obj)
    obtain ⟨x,hx,hxx⟩ := first
    obtain ⟨y,hy,hyy⟩ := rest
    exact (bad.2.2.2 ty).2 ⟨⟨x,hx.1,hxx⟩,⟨y,hy.1,hyy⟩⟩

theorem Failure.no_parses {ont : StructuralOntology} (failure : Failure g d) :
    ¬ Parses g d ont := by
  obtain ⟨b,p,k,mem,bad⟩ := failure
  rintro ⟨der,_⟩
  have ann := survivesAnn der.prepared.run bad.1
    (fun h => bad.2.2.1 (AssignmentFailure.more der.header _ _ h))
    (kept der.header bad mem)
  have expr := survivesExpr der.expressions bad.1 ann
  by_cases last : (⟨.bnode b,p,.iri k⟩ : Triple) ∈ der.afterAxioms
  · obtain ⟨_,_,row,used,_⟩ := der.compatibility.accounted last
    exact cleanLegacy row b p k bad.1 used
  obtain ⟨m,row,used,_⟩ := der.axioms.accounted expr last
  exact noMatch (m := m) row (AssignmentFailure.upper der) bad used

theorem Failure.no_maps {ont : StructuralOntology} {fetch : WfIri → Option GraphDen}
    (bad : Failure g d) (none : ∀ x j, (⟨x,owlImports,.iri j⟩ : Triple) ∉ g) :
    ¬ Maps fetch g d ont :=
  fun maps => bad.no_parses ((Maps.no_imports none).mp maps)

#print axioms Failure.no_parses
#print axioms Failure.no_maps

end L4Factoidal.OWL.Mapping.ListTypeFailure
