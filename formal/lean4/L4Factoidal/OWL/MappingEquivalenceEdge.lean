/-
OWL 2 Mapping to RDF Graphs (2012), §§3.1–3.2, Tables 4–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

An owl:equivalentClass edge ending at a blank node must survive
expression parsing. Account for alternative declarations of the
predicate and the possibility of a datatype definition before
deducing a particular axiom. No preferred derivation is assumed.
-/
import L4Factoidal.OWL.MappingAssignmentFailure

namespace L4Factoidal.OWL.Mapping.EquivalenceEdge
open L4Factoidal.RDF Struct Struct.Structural Axioms

def edge (x : Subject) (b : BNodeId) : Triple := ⟨x,owlEquivalentClass,.bnode b⟩

/-- Sufficient exclusions for reading this occurrence as an axiom
of class equivalence. Imported declarations are part of the bound. -/
structure OnlyClass (g : GraphDen) (d : Declarations) (x : Subject) (b : BNodeId) : Prop where
  annotation : ¬ AllDecl (table6 g) d .annotationProperty owlEquivalentClass
  property : ¬ AllDecl (table6 g) d .objectProperty owlEquivalentClass
  datatype : (∃ n, x = .bnode n) ∨
    ¬ AssignmentFailure.DataTarget (table6 g) (AllDecl (table6 g) d) (.bnode b)

variable {g u : GraphDen} {d : Declarations} {a : Assignments}
    {x : Subject} {b n : BNodeId} {r : Occurrence}

private def Clean (u : GraphDen) : Prop := ∀ x b, edge x b ∉ u

private theorem union {s t : GraphDen} (left : Clean s) (right : Clean t) :
    Clean (s ∪ t) := fun x b mem => mem.elim (left x b) (right x b)

private theorem other {p : WfIri} {s : Subject} {o : Term}
    (ne : p ≠ owlEquivalentClass) : Clean {⟨s,p,o⟩} :=
  fun _ _ eq => ne (congrArg Triple.p eq).symm

private theorem typed {s : Subject} {k : WfIri} : Clean {typeTriple s k} :=
  other (by decide)

private theorem sequence {h : Term} {ys : List Term} (seq : Sequence h ys u) : Clean u := by
  obtain ⟨cells,pat,least⟩ := seq
  let safe : GraphDen := ⟨fun t => t.p ≠ owlEquivalentClass⟩
  have inside {v w} (m : ListPattern u v w) : ListPattern safe v w := by
    induction m with
    | nil => exact .nil
    | cons _ _ _ fresh ih =>
      exact .cons (by decide : rdfFirst ≠ owlEquivalentClass)
        (by decide : rdfRest ≠ owlEquivalentClass) ih fresh
  exact fun _ _ mem => least (inside pat) mem rfl

private theorem assigned {α : Type} {f : Subject → Option α} {h : Term} {ys : List α}
    (seq : Axioms.Assigned f h ys u) : Clean u := by
  obtain ⟨_,seq,_⟩ := seq
  exact sequence seq

private theorem framed {k : WfIri} {t : Triple} : Clean (frame k n t) := by
  rintro x b (ty | src | prop | target)
  · exact (by decide : owlEquivalentClass ≠ rdfType) (congrArg Triple.p ty)
  · exact (by decide : owlEquivalentClass ≠ owlAnnotatedSource) (congrArg Triple.p src)
  · exact (by decide : owlEquivalentClass ≠ owlAnnotatedProperty) (congrArg Triple.p prop)
  · exact (by decide : owlEquivalentClass ≠ owlAnnotatedTarget) (congrArg Triple.p target)

private theorem facets {fs : List (BNodeId × WfIri × WfLiteral)} :
    Clean (facetEdges fs) := by
  rintro _ _ ⟨_,_,eq⟩
  cases congrArg Triple.o eq

private theorem data {v : DataRange} (row : DataRule a n v u g) : Clean u := by
  cases row <;> unfold dataEdges
  all_goals
    repeat' first | apply union | exact typed | exact other (by decide) |
      exact facets | apply sequence; assumption

private theorem cls {c : ClassExpr} (row : ClassRule a n c u) : Clean u := by
  cases row <;> simp only [classEdges, restrictionEdges, propertiesEdges]
  all_goals
    repeat' first | apply union | exact typed | exact other (by decide) |
      apply sequence; assumption

private theorem compound (row : Compound a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> try simp only [membersSide, negativeSide]
  case' differentIndividuals _ _ spelling _ _ => rcases spelling with rfl | rfl
  all_goals
    repeat' first | apply union | exact typed | exact other (by decide) |
      apply sequence; assumption | apply assigned; assumption

private theorem legacy (row : Legacy a r u) : Clean ({r.main} ∪ u : GraphDen) := by
  cases row <;> apply union (other (by decide))
  all_goals first | exact fun _ _ h => h | apply sequence; assumption | apply assigned; assumption

private theorem extra (m : Pattern) : Clean m.extra := by
  unfold Pattern.extra
  split
  · exact framed
  · exact fun _ _ h => h

private theorem survivesExpr {z : Assignments} {out : GraphDen} (run : Expressions.Run a u z out)
    (mem : edge x b ∈ u) : edge x b ∈ out := by
  apply Classical.byContradiction
  intro gone
  obtain ⟨_,_,_,_,_,_,used,row⟩ := run.accounted mem gone
  rcases row with ⟨_,_,inv,_⟩ | ⟨_,_,dr,_⟩ | ⟨_,_,ce,_⟩
  · cases inv
    exact other (by decide : owlInverseOf ≠ owlEquivalentClass) x b used
  · exact data dr x b used
  · exact cls ce x b used

private theorem survivesAnn {s t : ANN.State} {AP : WfIri → Prop}
    (run : ANN.Run AP s t) (no : ¬ AP owlEquivalentClass)
    (mem : edge x b ∈ s.graph) : edge x b ∈ t.graph := by
  induction run with
  | done => exact mem
  | next step _ ih =>
    cases step with
    | @take m v xs ok _ =>
      refine ih ⟨mem,fun used => ?_⟩
      have main : edge x b = m.main := by
        unfold ANN.Pattern.triples at used
        split at used
        · exact used
        · exact used.resolve_right (framed x b)
      have ap := ok.2.1
      rw [← main] at ap
      exact no ap

private theorem kept (h : Header) (mem : edge x b ∈ g) :
    edge x b ∈ declarationResidual (h.residual g) := by
  have ne : owlEquivalentClass ≠ rdfType := by decide
  refine ⟨edge x b,⟨⟨mem,?_⟩,fun r => ne r.1⟩,.inl ⟨fun r => ne r.1.2,rfl⟩⟩
  rintro ⟨_,ty | more⟩
  · exact ne ty.1
  · exact more

private theorem binary (row : Binary a r)
    (bd : AssignmentFailure.Bounds (table6 g) (AllDecl (table6 g) d) a)
    (only : OnlyClass g d x b) (eq : edge x b = r.main) :
    ∃ c v, a.CE x = some c ∧ a.CE (.bnode b) = some v ∧
      r.body = .equivalentClasses [] [c,v] := by
  cases row <;> try exact (other (by decide) x b eq).elim
  case equivalentClasses y z c v left right =>
    have ex : x = y := congrArg Triple.s eq
    have ez : Term.bnode b = z.toTerm := congrArg Triple.o eq
    subst y
    cases z <;> cases ez
    exact ⟨c,v,left,right,rfl⟩
  case datatypeDefinition y z dt range _ right =>
    rcases only.datatype with ⟨n,rfl⟩ | no
    · cases congrArg Triple.s eq
    · have ez : Term.bnode b = z.toTerm := congrArg Triple.o eq
      exact (no (ez.symm ▸ bd.dr _ _ right)).elim
  case objectPropertyAssertion _ _ y _ op =>
    have key : owlEquivalentClass = y := congrArg Triple.p eq
    subst y
    exact (only.property (bd.op _ _ op)).elim
  case dataPropertyAssertion => cases congrArg Triple.o eq
  case annotationProperty ann => cases ann <;> cases congrArg Triple.o eq

/-- Necessary reading.
Says: a successful derivation assigns class expressions to the two
endpoints and includes their equivalence, with whatever annotations
its chosen match collected.
Does not say: every equivalence edge has only this reading. -/
theorem forced (der : Derivation g d) (mem : edge x b ∈ g) (only : OnlyClass g d x b) :
    ∃ c v anns, der.maps.CE x = some c ∧ der.maps.CE (.bnode b) = some v ∧
      der.result.axioms (decorateId anns (axiomId (.equivalentClasses [] [c,v]))) := by
  have ann := survivesAnn der.prepared.run
    (fun h => only.annotation (AssignmentFailure.more der.header _ _ h)) (kept der.header mem)
  have expr := survivesExpr der.expressions ann
  rcases der.accounted expr with ⟨m,row,used,hit⟩ | ⟨_,_,old,used,_⟩
  · rcases row with ⟨bin,eq⟩ | comp
    · have main : edge x b = m.row.main := by
        rcases used with h | side | more
        · exact h
        · rw [eq] at side
          exact side.elim
        · exact (extra m x b more).elim
      obtain ⟨c,v,left,right,body⟩ := binary bin (AssignmentFailure.upper der) only main
      unfold Pattern.result at hit
      rw [body] at hit
      exact ⟨c,v,_,left,right,hit⟩
    · rcases used with h | side | more
      · exact (compound comp x b (.inl h)).elim
      · exact (compound comp x b (.inr side)).elim
      · exact (extra m x b more).elim
  · exact (legacy old x b used).elim

#print axioms forced
end L4Factoidal.OWL.Mapping.EquivalenceEdge
