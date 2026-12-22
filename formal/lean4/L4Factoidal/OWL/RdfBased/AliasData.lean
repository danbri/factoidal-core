/-
A finite certificate for one family of OWL 2 RDF-Based models.
The extra annotation and data edges used here are properties of
the expanded witness. They are not additional semantic conditions.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation

namespace L4Factoidal.OWL.RdfBased.AliasData
open L4Factoidal.RDF RL VocabularyTables AliasSearch Model.Expanded

def isLiteral : Term → Bool
  | .literal _ => true
  | _ => false

/-- Every proposed assignment is checked again on all original
statements, including every occurrence of a fresh predicate as a
subject, object or predicate of a resource statement. -/
private def automatic (t : Triple) : Bool :=
  decide (t.p = owlAnnotatedSource ∨ t.p = owlAnnotatedProperty ∨ t.p = owlAnnotatedTarget ∨
    t.p = owlTopObjectProperty) ||
  (if isLiteral t.o then
    decide (t.p = RDFS.rdfsLabel ∨ t.p = RDFS.rdfsComment ∨ t.p = owlTopDataProperty)
  else
    decide (t.p = rdfType ∧
      ((t.o = .iri owlOntology ∨ t.o = .iri owlNamedIndividual ∨ t.o = .iri owlThing ∨
        t.o = .iri RDFS.rdfsResource ∨ t.o = .iri owlAxiom ∨ t.o = .iri owlAnnotation) ∨
       t.s = .iri owlTopDataProperty ∧
        (t.o = .iri owlDatatypeProperty ∨ t.o = .iri owlAnnotationProperty ∨
         t.o = .iri RDFS.rdfProperty ∨ t.o = .iri owlObjectProperty))))

private def extra (t : Triple) : Bool :=
  decide (t = ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩ ∨
          t = ⟨.iri owlTopObjectProperty,rdfType,.iri RDFS.rdfProperty⟩ ∨
          t = ⟨.iri owlThing,owlDifferentFrom,.iri owlNothing⟩ ∨
          t = ⟨.iri owlNothing,owlDifferentFrom,.iri owlThing⟩)

private def accepted (t : Triple) : Bool :=
  extra t || automatic t || (!isLiteral t.o && decide (t ∈ AliasFacts.extended))

/-- The shared reduct's iLit is immaterial. A projected literal
denotes an actual literal value under the RDF 2004 assignment. -/
def Represents (i : RDF.Interp) (a : BnodeAssignment i.idom) (t : Term) (x : i.idom) :=
  if isLiteral t then icext i x (i.iIri RDFS.rdfsLiteral) else denotTerm i a t = x

/-- Equalities of denotations used by the verifier. None of these
equalities is required of other interpretations. -/
structure Choices (i : RDF.Interp) : Prop where
  source : i.iIri owlAnnotatedSource = i.iIri owlTopObjectProperty
  property : i.iIri owlAnnotatedProperty = i.iIri owlTopObjectProperty
  target : i.iIri owlAnnotatedTarget = i.iIri owlTopObjectProperty
  label : i.iIri RDFS.rdfsLabel = i.iIri owlTopDataProperty
  comment : i.iIri RDFS.rdfsComment = i.iIri owlTopDataProperty
  ontology : i.iIri owlOntology = i.iIri owlThing
  individual : i.iIri owlNamedIndividual = i.iIri owlThing
  resource : i.iIri RDFS.rdfsResource = i.iIri owlThing
  axiomName : i.iIri owlAxiom = i.iIri owlThing
  annotation : i.iIri owlAnnotation = i.iIri owlThing
  annotationProperty : i.iIri owlAnnotationProperty = i.iIri RDFS.rdfProperty

theorem choices {M : Family} (lit : WfLiteral → U M) : Choices (model M lit) :=
  ⟨name_annotatedSource,name_annotatedProperty,name_annotatedTarget,name_label,name_comment,
    name_ontology,name_namedIndividual,rfl,name_axiom,name_annotation,name_annotationProperty⟩

variable {I : RDF.Interp} (chosen : Choices I)
include chosen in
private theorem edge {p : Parameters I} (sem : SemanticTables I p)
    {a : BnodeAssignment (I).idom} {t : Triple} {x : (I).idom}
    (rep : Represents I a t.o x) (ok : accepted t = true) :
    (I).iext ((I).iIri t.p) (denotSubject I a t.s) x := by
  by_cases h : extra t = true
  · have ne : I.iIri owlThing ≠ I.iIri owlNothing := by
      intro eq
      have all := sem.vocabulary.classes.thing.2 I.idomWit
      rw [eq] at all
      exact sem.vocabulary.classes.nothing.2 _ all
    have top := sem.vocabulary.properties.topObjectProperty.1
    rcases of_decide_eq_true h with rfl | rfl | rfl | rfl <;>
      simp only [Represents,isLiteral,Bool.false_eq_true,if_false,denotTerm] at rep <;> subst x
    · exact (sem.vocabulary.classes.objectProperty.2 _).mpr top
    · exact top
    · exact (sem.relations.differentFrom _ _).mpr ne
    · exact (sem.relations.differentFrom _ _).mpr ne.symm
  have ok := (Bool.or_eq_true_iff.mp ok).imp_left fun first =>
    (Bool.or_eq_true_iff.mp first).resolve_left h
  obtain ⟨s,q,o⟩ := t
  simp only [automatic,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at ok
  let y := denotSubject I a s
  have anyPair := sem.vocabulary.properties.topObjectProperty.2 y x
  unfold Represents at rep
  rcases ok with (all | auto) | ⟨res,mem⟩
  · rcases all with rfl | rfl | rfl | rfl <;>
      simpa only [chosen.source,chosen.property,chosen.target] using anyPair
  · by_cases h : isLiteral o = true
    · rw [if_pos h] at auto rep
      have data := (sem.vocabulary.properties.topDataProperty.2 y x).mpr rep
      rcases of_decide_eq_true auto with rfl | rfl | rfl <;>
        simpa only [chosen.label,chosen.comment] using data
    · rw [if_neg h] at auto rep
      subst x
      obtain ⟨rfl,classes | ⟨rfl,props⟩⟩ := of_decide_eq_true auto
      · have universal := sem.vocabulary.classes.thing.2 y
        rcases classes with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa only [denotTerm,icext,chosen.ontology,chosen.individual,
            chosen.resource,chosen.axiomName,chosen.annotation] using universal
      · have data := sem.vocabulary.properties.topDataProperty.1
        have prop := (sem.vocabulary.parts.dataProperty _ data).1
        rcases props with rfl | rfl | rfl | rfl
        · exact data
        · change icext I (I.iIri owlTopDataProperty) (I.iIri owlAnnotationProperty)
          rw [chosen.annotationProperty]
          exact prop
        · exact prop
        · exact (sem.vocabulary.classes.objectProperty.2 _).mpr prop
  · rw [if_neg (by simp [res])] at rep
    subst x
    exact AliasFacts.soundExtended sem a _ mem

/-- Replace resources at all three positions, leaving lexical forms
and datatype names unchanged. -/
def ground (f : Rename.Change) (b : BNodeId → WfIri) (t : Triple) : Triple :=
  let s := match t.s with
    | .iri u => Subject.iri (Rename.target f u)
    | .bnode k => Subject.iri (b k)
  let o := match t.o with
    | .iri u => Term.iri (Rename.target f u)
    | .bnode k => Term.iri (b k)
    | other => other
  ⟨s,Rename.target f t.p,o⟩

def verify (plan : Plan) (xs : List Triple) : Bool :=
  xs.all fun t => accepted (ground ⟨plan.names,true⟩ plan.blanks t)

private theorem verify_congr (plan : Plan) {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    verify plan xs = verify plan ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [verify,List.all_eq_true,same]

/-- A fresh predicate with a literal object may denote the full
relation IR × LV. The search is incomplete even for readable graphs. -/
private def bindData (xs : List Triple) (u : WfIri) : Bool :=
  xs.any fun t => t.p == u && isLiteral t.o

private def adjust (xs : List Triple) (names : WfIri → WfIri) (u : WfIri) : WfIri :=
  if bindData xs u then owlTopDataProperty else names u

private def residual (xs : List Triple) :=
  xs.filter fun t => !automatic (ground ⟨adjust xs id,true⟩ (fun _ => owlThing) t)

private def propose (xs : List Triple) : Option Plan := do
  let plan ← findExtended (residual xs)
  pure { plan with names := adjust xs plan.names }

/-- Another proposal for graphs asserting differences between
individuals. Use two distinct denotations and allow arbitrary
object edges. The proposal is discarded if any check fails. -/
private def broad (xs : List Triple) : Plan :=
  let individual (s : Subject) :=
    if xs.any fun t => t.p == owlDifferentFrom && t.o == s.toTerm then owlNothing else owlThing
  ⟨adjust xs (fun u => if xs.any (fun t => t.p == u) then owlTopObjectProperty
                       else individual (.iri u)),fun b => individual (.bnode b)⟩

private def candidates (xs : List Triple) : List Plan :=
  (propose xs).toList ++ [broad xs]

def find (xs : List Triple) : Option Plan :=
  (candidates xs).find? fun plan => verify plan xs

theorem verified {xs : List Triple} {plan : Plan} (hit : find xs = some plan) :
    verify plan xs = true := by
  unfold find at hit
  have checked := List.find?_some hit
  exact checked

theorem find_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    find xs = find ys := by
  have eq : bindData xs = bindData ys := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [bindData,List.any_eq_true,same]
  have names : adjust xs = adjust ys := by unfold adjust; rw [eq]
  have sub : ∀ t, t ∈ residual xs ↔ t ∈ residual ys := by
    simp only [residual,List.mem_filter,same,names,implies_true]
  have ver : (fun plan => verify plan xs) = (fun plan => verify plan ys) :=
    funext fun plan => verify_congr plan same
  have test (f : Triple → Bool) : xs.any f = ys.any f := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,same]
  have alt : broad xs = broad ys := by
    simp only [broad,names,test]
  unfold find candidates propose
  rw [ver,findExtended_congr sub,names,alt]

include chosen in
/-- One checked assignment gives every edge of the original RDF
2004 graph. The supplied LV hypothesis only concerns literal objects. -/
theorem edges {p : Parameters I} (sem : SemanticTables I p) {plan : Plan}
    {xs : List Triple} (ok : verify plan xs = true)
    {g : Spec2004.Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (l : Spec2004.Assignment I)
    (lv : ∀ (t : Spec2004.Statement) (ht : g t) (w : WfLiteral),
      t.o.project (pg _ ht) = .literal w →
      icext I ((Rename.assign l ⟨plan.names,true⟩).object (blanks I plan) t.o)
        ((I).iIri RDFS.rdfsLiteral)) :
    ∀ (t : Spec2004.Statement), g t →
      let J := Rename.rename I ⟨plan.names,true⟩
      J.iext (J.iIri t.p) (denotSubject J (blanks I plan) t.s)
        ((Rename.assign l ⟨plan.names,true⟩).object (blanks I plan) t.o) := by
  rintro ⟨s,q,o⟩ ht
  let t : Spec2004.Statement := ⟨s,q,o⟩
  let b := blanks I plan
  let f : Rename.Change := ⟨plan.names,true⟩
  let u := ground f plan.blanks (t.project (pg _ ht))
  have hit : t.project (pg _ ht) ∈ GraphDen.ofList xs := by
    rw [← eq]
    exact Spec2004.Graph2004.mem_project_iff.mpr ⟨_,ht,rfl⟩
  have yes : accepted u = true := List.all_eq_true.mp ok _ hit
  have rep : Represents I b u.o ((Rename.assign l f).object b o) := by
    cases o with
    | iri | bnode => exact rfl
    | plain x =>
      obtain ⟨_,_ | _⟩ := x <;> exact lv _ ht _ rfl
    | typed => exact lv _ ht _ rfl
  have h := edge chosen sem rep yes
  cases s <;> exact h

#print axioms choices
#print axioms edges
#print axioms edge
#print axioms verified
#print axioms find_congr
end L4Factoidal.OWL.RdfBased.AliasData
