/-
OWL 2 RDF-Based Semantics (2012), §§4.2–4.5, Tables 5.2–5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A finite sufficient check for consequences of incompatible bounds.
Read every numeral in the premise under one datatype interpretation.
The conclusion may contain class declarations and anonymous ontology
headers as well as the class relation being proved. The graph search
is separate from the interpretation laws in OpposedLaws.
-/
import L4Factoidal.OWL.RdfBased.OpposedLaws
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.OWL.RdfBased.OpposedConclusion
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput
open VocabularyTables (owlOntology)

private def lower : Bound → Bool
  | .minimum | .exactly => true
  | .maximum => false

private def upper : Bound → Bool
  | .maximum | .exactly => true
  | .minimum => false

private def emptyClass (xs : List Triple) (c : Subject) : Bool :=
  let es := entries xs
  es.any fun u => lower u.kind && decide ((⟨c,rdfsSubClassOf,u.node.toTerm⟩ : Triple) ∈ xs) &&
    es.any fun v => upper v.kind && v.n < u.n &&
      decide ((⟨c,rdfsSubClassOf,v.node.toTerm⟩ : Triple) ∈ xs) &&
      (u.property == v.property ||
        decide ((⟨u.property,rdfsSubPropertyOf,v.property.toTerm⟩ : Triple) ∈ xs))

private def opposed (xs : List Triple) (y z : WfIri) : Bool :=
  xs.any fun t => t.p == owlOnProperty && t.o.toSubject?.any fun q =>
    decide ((⟨.iri z,owlEquivalentClass,t.s.toTerm⟩ : Triple) ∈ xs) &&
    decide ((⟨t.s,owlSomeValuesFrom,.iri owlThing⟩ : Triple) ∈ xs) &&
    xs.any fun w => w.p == owlAllValuesFrom &&
      decide ((⟨.iri y,owlEquivalentClass,w.s.toTerm⟩ : Triple) ∈ xs) &&
      decide ((⟨w.s,owlOnProperty,q.toTerm⟩ : Triple) ∈ xs) &&
      w.o.toSubject?.any (emptyClass xs)

private def named (xs : List Triple) (y pred z : WfIri) : Bool :=
  (pred == rdfType && z == owlClass &&
    (y == owlNothing || decide ((⟨.iri y,rdfType,.iri owlClass⟩ : Triple) ∈ xs))) ||
  (pred == owlEquivalentClass && z == owlNothing && emptyClass xs (.iri y)) ||
  (pred == owlComplementOf && opposed xs y z)

private def anonymous (t : Triple) : Bool :=
  match t.s with
  | .bnode _ => true
  | .iri _ => false

private def claim (xs : List Triple) (t : Triple) : Bool :=
  match t.s, t.o with
  | .iri y,.iri z => named xs y t.p z
  | .bnode _,.iri z => t.p == rdfType && z == owlOntology
  | _,_ => false

/-- The header guard requires a premise witness exactly when a blank
node must be assigned in the conclusion. No blank labels are matched
across the two graphs. -/
def check (xs ys : List Triple) : Bool :=
  ys.any (fun t => t.p == owlEquivalentClass && t.o == .iri owlNothing ||
    t.p == owlComplementOf) &&
  (!ys.any anonymous || xs.any (fun t => t.p == rdfType && t.o == .iri owlOntology)) &&
  AliasProjection.compatible xs && AliasProjection.compatible ys && ys.all (claim xs)

variable {xs xs' ys ys' : List Triple}

/-- Invariance.
Says: changing either presentation without changing its set leaves the decision unchanged.
Does not say: an arbitrary change of goal is valid. -/
theorem check_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs') (dst : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  have bottom : emptyClass xs = emptyClass xs' := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [emptyClass,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,entries_congr src,src]
  have dual : opposed xs = opposed xs' := by
    funext y z
    apply Bool.eq_iff_iff.mpr
    simp only [opposed,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,src,bottom]
  have equal : named xs = named xs' := by
    funext y p z
    simp only [named,bottom,dual,src]
  have all : claim xs = claim xs' := by
    funext t
    simp only [claim,equal]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.any_eq_true,List.all_eq_true,AliasProjection.compatible_congr src,
    AliasProjection.compatible_congr dst,src,dst,all]

/-- Sufficient test of entailment on finite sets of triples. -/
def checkGraphs : FiniteGraph → FiniteGraph → Bool :=
  FiniteGraph.lift₂ check (fun left right =>
    check_congr (GraphDen.ofList_eq_iff.mp left) (GraphDen.ofList_eq_iff.mp right))

section
variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
  {g : Graph2004} {pg : g.Projectable} {a : BnodeAssignment i.idom}
  (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
  (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t)

/-- Coverage.
Says: a named subject in the projection is in the premise vocabulary.
Does not say: its object is necessarily another name. -/
private theorem visible (cov : v.Covers g) (pr : g.project pg = .ofList xs)
    {y pred : WfIri} {z : Term} (hit : (⟨.iri y,pred,z⟩ : Triple) ∈ xs) : v.iri y := by
  rw [← GraphDen.mem_ofList,← pr,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨s,q,w⟩,mem,eq⟩ := hit
  have ⟨es,_,_⟩ := Triple.mk.inj eq
  change s = .iri y at es
  subst s
  exact (cov _ mem).1

include sem proj cover sat

/-- Soundness.
Says: a successful opposed-bound search entails equivalence to owl:Nothing.
Does not say: every empty class was defined by opposed bounds. -/
private theorem emptyClass_sound {c : Subject} (ok : emptyClass xs c = true) :
    i.iext (i.iIri owlEquivalentClass) (denotSubject i a c) (i.iIri owlNothing) := by
  simp only [emptyClass,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨u,hu,⟨low,cu⟩,w,hw,⟨⟨up,gt⟩,cw⟩,sub⟩ := ok
  obtain ⟨onU,countU⟩ := CardinalityInput.read proj sat sem cover hu
  obtain ⟨onW,countW⟩ := CardinalityInput.read proj sat sem cover hw
  refine OpposedLaws.bounds sem.tables (link proj sat cu) (link proj sat cw)
    ?_ ?_ ?_ onU countU onW countW gt
  · cases h : u.kind <;> simp [h,lower] at low ⊢
  · cases h : w.kind <;> simp [h,upper] at up ⊢
  · rcases sub with eq | edge
    · exact .inl (congrArg (denotSubject i a) eq)
    · exact .inr (link proj sat edge)

/-- Soundness.
Says: the named classes are complementary and both are in scope.
Does not say: either class is inhabited. -/
private theorem opposed_sound {y z : WfIri} (ok : opposed xs y z = true) :
    v.iri y ∧ v.iri z ∧ i.iext (i.iIri owlComplementOf) (i.iIri y) (i.iIri z) := by
  simp only [opposed,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.any_eq_true,CardinalityInput.subject] at ok
  obtain ⟨⟨w,_,_⟩,onW,rfl,q,rfl,⟨zw,someW⟩,⟨u,_,_⟩,allU,
    ⟨⟨rfl,yu⟩,onU⟩,c,rfl,empty⟩ := ok
  exact ⟨visible cover proj yu,visible cover proj zw,OpposedLaws.complement sem.tables
    (emptyClass_sound sem proj cover sat empty) (link proj sat yu) (link proj sat zw)
    (link proj sat onU) (link proj sat allU) (link proj sat onW)
    (link proj sat (y := .iri owlThing) someW)⟩

/-- Soundness.
Says: every accepted named statement holds independently of the target assignment.
Does not say: the premise assignment was independent of the premise graph. -/
private theorem named_sound {y pred z : WfIri} (ok : named xs y pred z = true) :
    v.iri y ∧ v.iri pred ∧ v.iri z ∧ i.iext (i.iIri pred) (i.iIri y) (i.iIri z) := by
  have bot := sem.names.1 owlNothing (by unfold Names.owl; decide +kernel)
  simp only [named,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with (⟨⟨rfl,rfl⟩,typed⟩ | ⟨⟨rfl,rfl⟩,empty⟩) | ⟨rfl,dual⟩
  · have ty := sem.rdf.names rdfType (.inl (by decide))
    have cls := sem.names.1 owlClass (by unfold Names.owl; decide +kernel)
    rcases typed with rfl | hit
    · have classes := sem.tables.vocabulary.classes
      exact ⟨bot,ty,cls,(classes.cls.2 _).mpr classes.nothing.1⟩
    · exact ⟨visible cover proj hit,ty,cls,link proj sat (y := .iri owlClass) hit⟩
  · have eqv := sem.names.1 owlEquivalentClass (by unfold Names.owl; decide +kernel)
    refine ⟨?_,eqv,bot,emptyClass_sound sem proj cover sat empty⟩
    simp only [emptyClass,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at empty
    obtain ⟨_,_,⟨_,hit⟩,_⟩ := empty
    exact visible cover proj hit
  · obtain ⟨left,right,edge⟩ := opposed_sound sem proj cover sat dual
    exact ⟨left,sem.names.1 owlComplementOf (by unfold Names.owl; decide +kernel),right,edge⟩

/-- Soundness.
Says: a single ontology witness suffices for every accepted anonymous goal.
Does not say: every RDF-Based interpretation has an ontology member. -/
private theorem claim_sound {w : i.idom} {t : Statement} {ok : t.o.Projectable}
    (checked : claim xs (t.project ok) = true)
    (header : anonymous (t.project ok) = true → icext i w (i.iIri owlOntology)) :
    v.CoversStatement t ∧ Holds l (fun _ => w) t := by
  obtain ⟨s,pred,obj⟩ := t
  rcases obj with z | _ | ⟨_,_ | _⟩ | _
  all_goals cases s <;> try contradiction
  · obtain ⟨hy,hp,hz,edge⟩ := named_sound sem proj cover sat checked
    exact ⟨⟨hy,hp,hz⟩,sem.rdf.properties _ _ _ edge,edge⟩
  · change (pred == rdfType && z == owlOntology) = true at checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨rfl,rfl⟩ := checked
    have edge := header rfl
    exact ⟨⟨trivial,sem.rdf.names rdfType (.inl (by decide)),
      sem.names.1 owlOntology (by unfold Names.owl; decide +kernel)⟩,
      sem.rdf.properties _ _ _ edge,edge⟩

end

variable (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool)

/-- Soundness on presentations.
Says: both graphs have preimages and every pair satisfies the entailment.
Does not say: the premise has a model or the checker is complete. -/
theorem check_sound (ok : check xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g) (· = h) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_,hdr⟩,source⟩,goal⟩,checked⟩ := ok
  refine ⟨AliasProjection.exists_compatible source,AliasProjection.exists_compatible goal,?_⟩
  intro g pg proj h ph out v i l p embed sem premise target eq
  subst target
  obtain ⟨cover,a,sat⟩ := premise g rfl
  have witness : ∃ w, ys.any anonymous = true → icext i w (i.iIri owlOntology) := by
    rcases Bool.or_eq_true_iff.mp hdr with absent | hit
    · exact ⟨i.iIri owlThing,fun yes => by simp [yes] at absent⟩
    · simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
      obtain ⟨⟨s,_,_⟩,mem,rfl,rfl⟩ := hit
      exact ⟨denotSubject i a s,fun _ => link proj sat (y := .iri owlOntology) mem⟩
  obtain ⟨w,header⟩ := witness
  have each (t : Statement) (ht : h t) :
      v.CoversStatement t ∧ Holds l (fun _ => w) t := by
    have mem : t.project (ph t ht) ∈ ys := by
      rw [← GraphDen.mem_ofList,← out]
      exact Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩
    exact claim_sound sem proj cover sat (ok := ph t ht) (checked _ mem)
      (fun hit => header (List.any_eq_true.mpr ⟨_,mem,hit⟩))
  exact ⟨fun t ht => (each t ht).1,fun _ => w,fun t ht => (each t ht).2⟩

/-- Soundness on graph sets.
Says: acceptance entails the entire conclusion under every RDF 2004 reading
at the joint datatype map, for either choice of the multiple-property option.
Does not say: the premises are consistent, or rejection refutes entailment. -/
theorem checkGraphs_sound {source goal : FiniteGraph} (ok : checkGraphs source goal = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = source.denote) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = goal.denote) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = source.denote →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = goal.denote →
      Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g) (· = h) := by
  induction source using FiniteGraph.induction with
  | each xs =>
    induction goal using FiniteGraph.induction with
    | each ys => exact check_sound o iri tag r multiple (xs := xs) (ys := ys) ok

#print axioms check_congr
#print axioms check_sound
#print axioms checkGraphs_sound
end L4Factoidal.OWL.RdfBased.OpposedConclusion
