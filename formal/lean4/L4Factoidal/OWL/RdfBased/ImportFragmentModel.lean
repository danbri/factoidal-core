/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5 and Tables 5.1–5.3, 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A sufficient model construction for collections of ground graphs.
The caller supplies the collection. A true owl:imports statement has
no effect on which other graphs belong to that collection.

A single choice of empty and universal classes applies throughout,
including repeated occurrences of a class name in different graphs.
No unique-name assumption or finiteness assumption is used.
-/
import L4Factoidal.OWL.RdfBased.OntologyModel
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.ImportFragment
open L4Factoidal.RDF Spec2004 RL Model.Expanded
open VocabularyTables (owlOntology owlImports)
open AliasInput (input)

/-- A row admitted by this model. A subclass inclusion is allowed
unless a universal source class has an empty target class. -/
def row (bottom : WfIri → Bool) : Statement → Bool
  | ⟨.iri x,p,.iri y⟩ =>
    input x && input p && input y &&
      decide (p = owlImports ∨
        (p = rdfType ∧ y = owlOntology) ∨
        (p = rdfType ∧ y = owlClass ∧ Rename.keep x = false) ∨
        (p = rdfsSubClassOf ∧ Rename.keep x = false ∧ Rename.keep y = false ∧
          (bottom x = true ∨ bottom y = false)) ∨
        (p = rdfType ∧ Rename.keep y = false ∧ bottom y = false))
  | _ => false

def Accepts (bottom : WfIri → Bool) (gs : Collection) : Prop :=
  ∀ g, gs g → ∀ t, g t → row bottom t = true

def assertion (x c : WfIri) : Graph2004 :=
  fun t => t = ⟨.iri x,rdfType,.iri c⟩

/-- A syntactically covered assertion whose class is assigned to
owl:Nothing. Its subject can be any admitted IRI. -/
def rejects (bottom : WfIri → Bool) (x c : WfIri) : Bool :=
  input x && input c && !Rename.keep c && bottom c

variable {bottom : WfIri → Bool} {gs : Collection} {x c : WfIri}

private def change (b : WfIri → Bool) : Rename.Change :=
  ⟨fun u => if b u then owlNothing else owlThing,false⟩

private structure Choice (i : RDF.Interp) (b : WfIri → Bool) : Prop where
  header : ∀ x, icext i x (i.iIri owlOntology)
  link : ∀ x y, i.iext (i.iIri owlImports) x y
  empty : ∀ c, Rename.keep c = false → b c = true → i.iIri c = i.iIri owlNothing
  universal : ∀ c, Rename.keep c = false → b c = false → i.iIri c = i.iIri owlThing

private theorem choice {M : Family} (lit : WfLiteral → U M) (b : WfIri → Bool) :
    Choice (Rename.rename (Ontology.interp lit) (change b)) b := by
  refine ⟨Ontology.ontology lit,(Ontology.vocabulary lit false).properties.topObjectProperty.2,?_,?_⟩
  · intro u free hit
    have target : Rename.target (change b) u = owlNothing := by
      simp only [Rename.target,free,Bool.false_eq_true,if_false,change,hit,if_true]
    exact congrArg (Ontology.interp lit).iIri
      (target.trans (Rename.fixed_target _ (u := owlNothing) (by decide +kernel)).symm)
  · intro u free miss
    have target : Rename.target (change b) u = owlThing := by
      simp only [Rename.target,free,Bool.false_eq_true,if_false,change,miss]
    exact congrArg (Ontology.interp lit).iIri
      (target.trans (Rename.fixed_target _ (u := owlThing) (by decide +kernel)).symm)

private def Covered (v : Vocabulary) : Prop := ∀ u, input u = true → v.iri u

section
variable {A : Type} {spec : Rdf2004.Specification A} {m : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {e : A → i.idom}
    (sem : Rdf2004.Interpretation spec m v l p e) (h : Choice i bottom)

include sem h in
private theorem cls {u : WfIri} (free : Rename.keep u = false) :
    icext i (i.iIri u) (i.iIri RDFS.rdfsClass) := by
  cases eq : bottom u with
  | false => rw [h.universal u free eq]; exact sem.tables.vocabulary.classes.thing.1
  | true => rw [h.empty u free eq]; exact sem.tables.vocabulary.classes.nothing.1

include sem h in
private theorem sound (known : Covered v) (a : BnodeAssignment i.idom) {t : Statement}
    (ok : row bottom t = true) : v.CoversStatement t ∧ Holds l a t := by
  obtain ⟨s,q,o⟩ := t
  cases s <;> cases o <;> try contradiction
  rename_i u w
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hu,hq⟩,hw⟩,shape⟩ := ok
  suffices edge : i.iext (i.iIri q) (i.iIri u) (i.iIri w) from
    ⟨⟨known u hu,known q hq,known w hw⟩,sem.rdf.properties _ _ _ edge,edge⟩
  rcases shape with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl,free⟩ | ⟨rfl,left,right,order⟩ | ⟨rfl,free,top⟩
  · exact h.link _ _
  · exact h.header _
  · exact (sem.tables.vocabulary.classes.cls.2 _).mpr (cls sem h free)
  · refine (sem.tables.relations.subClassOf _ _).mpr ⟨cls sem h left,cls sem h right,?_⟩
    intro y member
    rcases order with lo | hi
    · rw [h.empty u left lo] at member
      exact (sem.tables.vocabulary.classes.nothing.2 y member).elim
    · rw [h.universal w right hi]
      exact sem.tables.vocabulary.classes.thing.2 _
  · rw [h.universal w free top]
    exact sem.tables.vocabulary.classes.thing.2 _

include sem h in
private theorem satisfies (known : Covered v) (ok : Accepts bottom gs) :
    ∀ g, gs g → Spec2004.Satisfies v l g := by
  intro g mem
  let a : BnodeAssignment i.idom := fun _ => i.idomWit
  have both := fun t ht => sound sem h known a (ok g mem t ht)
  exact ⟨fun t ht => (both t ht).1,a,fun t ht => (both t ht).2⟩

include sem h in
private theorem omitted (known : Covered v) (miss : rejects bottom x c = true) :
    v.Covers (assertion x c) ∧ ¬ Spec2004.Satisfies v l (assertion x c) := by
  simp only [rejects,Bool.and_eq_true,Bool.not_eq_true'] at miss
  obtain ⟨⟨⟨hx,hc⟩,free⟩,lo⟩ := miss
  constructor
  · rintro _ rfl
    exact ⟨known x hx,known rdfType (by decide +kernel),known c hc⟩
  · rintro ⟨_,_,sat⟩
    have member : icext i (i.iIri x) (i.iIri c) := (sat _ rfl).2
    rw [h.empty c free lo] at member
    exact sem.tables.vocabulary.classes.nothing.2 _ member
end

variable {o : JointDatatypes.Options} (pair : XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "Joint" => JointDatatypes.rdf o AliasJoint.admitted tag r

include pair in
private theorem model_for (b : WfIri → Bool) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Interpretation Joint multiple v l p e ∧ Choice i b ∧ Covered v := by
  let lit : WfLiteral → U (family o pair) := fun _ => Model.Expanded.nil
  let basis := Ontology.basis o pair AliasJoint.admitted tag r AliasJoint.vocabulary lit
    (fun _ => False) (fun _ h => h.elim)
  have base := (basis.carrier
    (Ontology.laws o pair AliasJoint.admitted tag r lit (fun _ => False) basis multiple)).complete
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := Joint)
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1) (change b)
  have sem := Rename.interpretation base fix (BasisAssignment.stable basis fac) fac
  refine ⟨_,_,_,_,_,sem,choice lit b,?_⟩
  intro u safe
  simp only [input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
  exact ⟨safe.2,.inr safe.1⟩

include pair in
theorem consistent (ok : Accepts bottom gs) :
    Rdf2004.Consistent Joint multiple gs := by
  obtain ⟨v,i,l,p,e,sem,h,known⟩ := model_for pair tag r multiple bottom
  exact ⟨v,i,l,p,e,sem,satisfies sem h known ok⟩

include pair in
/-- The premise and the rejected assertion use the same vocabulary
and interpretation. Every IRI in the assertion is covered. -/
theorem countermodel (ok : Accepts bottom gs) (miss : rejects bottom x c = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Interpretation Joint multiple v l p e ∧
      (∀ g, gs g → Spec2004.Satisfies v l g) ∧
      v.Covers (assertion x c) ∧ ¬ Spec2004.Satisfies v l (assertion x c) := by
  obtain ⟨v,i,l,p,e,sem,h,known⟩ := model_for pair tag r multiple bottom
  exact ⟨v,i,l,p,e,sem,satisfies sem h known ok,omitted sem h known miss⟩

include pair in
theorem nonentailment_of_mem {goal : Graph2004}
    (ok : Accepts bottom gs) (miss : rejects bottom x c = true)
    (mem : goal ⟨.iri x,rdfType,.iri c⟩) :
    ¬ Rdf2004.Entails Joint multiple gs (· = goal) := by
  obtain ⟨v,i,l,p,e,sem,sat,_,no⟩ := countermodel pair tag r multiple ok miss
  intro ent
  exact no ((ent v i l p e sem sat _ rfl).mono (by rintro _ rfl; exact mem))

include pair in
theorem nonentailment (ok : Accepts bottom gs) (miss : rejects bottom x c = true) :
    ¬ Rdf2004.Entails Joint multiple gs (· = assertion x c) :=
  nonentailment_of_mem pair tag r multiple ok miss rfl

include pair in
/-- A separate interpretation with all ordinary classes universal
satisfies the rejected assertion at the very same datatype map. -/
theorem goal_consistent (miss : rejects bottom x c = true) :
    Rdf2004.Consistent Joint multiple (· = assertion x c) := by
  simp only [rejects,Bool.and_eq_true,Bool.not_eq_true'] at miss
  obtain ⟨⟨⟨hx,hc⟩,free⟩,_⟩ := miss
  apply consistent (bottom := fun _ => false) pair tag r multiple
  rintro _ rfl _ rfl
  simp only [row,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hx,by decide +kernel⟩,hc⟩,.inr (.inr (.inr (.inr ⟨trivial,free,trivial⟩)))⟩

#print axioms model_for
#print axioms sound
#print axioms consistent
#print axioms countermodel
#print axioms nonentailment_of_mem
#print axioms nonentailment
#print axioms goal_consistent
end L4Factoidal.OWL.RdfBased.ImportFragment
