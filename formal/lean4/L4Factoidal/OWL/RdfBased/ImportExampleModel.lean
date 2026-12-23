/-
WebOnt-imports-011, Approved OWL 2 Test Suite. Hand transcription
of the three RDF/XML documents in third_party/testing/owl/all.rdf.
The statements are given directly in RDF 2004 abstract syntax.

RDF-Based Semantics §§4.2–4.5. The two-graph premise has one model.
If the imported document is omitted, a different model refutes the
conclusion while satisfying the owl:imports triple in the root.
-/
import L4Factoidal.OWL.RdfBased.OntologyModel
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.ImportExample
open L4Factoidal.RDF Spec2004 RL Model.Expanded
open VocabularyTables (owlOntology owlImports)

def main : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/premises011",rfl⟩
def aux : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A",rfl⟩
def socrates : WfIri := ⟨"http://example.org/data#Socrates",rfl⟩
def man : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A#Man",rfl⟩
def mortal : WfIri := ⟨"http://www.w3.org/2002/03owlt/imports/support011-A#Mortal",rfl⟩

def root : Graph2004 := fun t =>
  t = ⟨.iri main,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri main,owlImports,.iri aux⟩ ∨
  t = ⟨.iri socrates,rdfType,.iri man⟩

def support : Graph2004 := fun t =>
  t = ⟨.iri aux,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri man,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri man,rdfsSubClassOf,.iri mortal⟩ ∨
  t = ⟨.iri mortal,rdfType,.iri owlClass⟩

def goal : Graph2004 := fun t =>
  t = ⟨.bnode "b0",rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri socrates,rdfType,.iri mortal⟩ ∨
  t = ⟨.iri mortal,rdfType,.iri owlClass⟩

private def names : List WfIri :=
  [main,aux,socrates,man,mortal,rdfType,owlOntology,owlImports,owlClass,rdfsSubClassOf]

private theorem coverage {v : Vocabulary} (known : ∀ u ∈ names, v.iri u) :
    v.Covers root ∧ v.Covers support := by
  constructor
  · rintro _ (rfl | rfl | rfl) <;>
      exact ⟨known _ (by decide +kernel),known _ (by decide +kernel),known _ (by decide +kernel)⟩
  · rintro _ (rfl | rfl | rfl | rfl) <;>
      exact ⟨known _ (by decide +kernel),known _ (by decide +kernel),known _ (by decide +kernel)⟩

/-- Keep every other name fixed. Either choice for Mortal leaves the
truth of the root graph unchanged. -/
private def change (c : WfIri) : Rename.Change :=
  ⟨fun u => if u = man then owlThing else if u = mortal then c else u,false⟩

private structure Choice (i : RDF.Interp) (c : WfIri) : Prop where
  header : ∀ x, icext i x (i.iIri owlOntology)
  link : ∀ x y, i.iext (i.iIri owlImports) x y
  human : i.iIri man = i.iIri owlThing
  chosen : i.iIri mortal = i.iIri c

private theorem choice {M : Family} (lit : WfLiteral → U M)
    (c : WfIri) (fixed : Rename.protectedName c = true) :
    Choice (Rename.rename (Ontology.interp lit) (change c)) c := by
  have first : Rename.target (change c) man = owlThing := by
    simp only [Rename.target,show Rename.keep man = false by decide +kernel,
      Bool.false_eq_true,if_false,change,if_true]
  have second : Rename.target (change c) mortal = c := by
    simp only [Rename.target,show Rename.keep mortal = false by decide +kernel,
      Bool.false_eq_true,if_false,change,show mortal ≠ man by decide +kernel,if_true]
  refine ⟨Ontology.ontology lit,(Ontology.vocabulary lit false).properties.topObjectProperty.2,?_,?_⟩
  · exact congrArg (Ontology.interp lit).iIri
      (first.trans (Rename.fixed_target _ (u := owlThing) (by decide +kernel)).symm)
  · exact congrArg (Ontology.interp lit).iIri (second.trans (Rename.fixed_target _ fixed).symm)

variable {o : JointDatatypes.Options} (pair : XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
local notation "Joint" => JointDatatypes.rdf o AliasJoint.admitted tag r

include pair in
private theorem model_for (c : WfIri) (fixed : Rename.protectedName c = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Interpretation Joint multiple v l p e ∧ Choice i c ∧ v.Covers root ∧ v.Covers support := by
  let lit : WfLiteral → U (family o pair) := fun _ => Model.Expanded.nil
  let b := Ontology.basis o pair AliasJoint.admitted tag r AliasJoint.vocabulary lit
    (fun _ => False) (fun _ h => h.elim)
  have base := (b.carrier
    (Ontology.laws o pair AliasJoint.admitted tag r lit (fun _ => False) b multiple)).complete
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := Joint)
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1) (change c)
  have sem := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  refine ⟨_,_,_,_,_,sem,choice lit c fixed,coverage ?_⟩
  intro u mem
  have safe := List.all_eq_true.mp (show names.all AliasInput.input = true by decide +kernel) u mem
  simp only [AliasInput.input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
  exact ⟨safe.2,.inr safe.1⟩

section
variable {A : Type} {spec : Rdf2004.Specification A} {m : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {e : A → i.idom}
    (sem : Rdf2004.Interpretation spec m v l p e)

include sem in
private theorem ground {a : BnodeAssignment i.idom} {s q t : WfIri}
    (edge : i.iext (i.iIri q) (i.iIri s) (i.iIri t)) :
    Holds l a ⟨.iri s,q,.iri t⟩ :=
  ⟨sem.rdf.properties _ _ _ edge,edge⟩

include sem in
private theorem root_sat {c : WfIri} (h : Choice i c) (cover : v.Covers root) :
    Spec2004.Satisfies v l root := by
  refine ⟨cover,fun _ => i.idomWit,?_⟩
  rintro _ (rfl | rfl | rfl) <;> apply ground sem
  · exact h.header _
  · exact h.link _ _
  · rw [h.human]
    exact sem.tables.vocabulary.classes.thing.2 _

include sem in
private theorem support_sat (h : Choice i owlThing) (cover : v.Covers support) :
    Spec2004.Satisfies v l support := by
  have hc := sem.tables.vocabulary.classes.thing.1
  have cls := (sem.tables.vocabulary.classes.cls.2 _).mpr hc
  refine ⟨cover,fun _ => i.idomWit,?_⟩
  rintro _ (rfl | rfl | rfl | rfl) <;> apply ground sem
  · exact h.header _
  · rw [h.human]
    exact cls
  · rw [h.human,h.chosen]
    exact (sem.tables.relations.subClassOf _ _).mpr ⟨hc,hc,fun _ hx => hx⟩
  · rw [h.chosen]
    exact cls
end

include pair in
/-- Interpret both classes as the universal class in a single model. -/
theorem consistent :
    Rdf2004.Consistent Joint multiple (fun g => g = root ∨ g = support) := by
  obtain ⟨v,i,l,p,e,sem,h,hr,hs⟩ := model_for pair tag r multiple owlThing (by decide +kernel)
  refine ⟨v,i,l,p,e,sem,?_⟩
  rintro _ (rfl | rfl)
  · exact root_sat sem h hr
  · exact support_sat sem h hs

include pair in
/-- Mortal is in the vocabulary, so refutation does not rely on
omitting the name. Its empty extension falsifies a ground statement
regardless of the assignment to the anonymous ontology header. -/
theorem root_countermodel :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Satisfies Joint multiple v l p e root ∧ v.Covers goal ∧
        ¬ Spec2004.Satisfies v l goal := by
  obtain ⟨v,i,l,p,e,sem,h,hr,hs⟩ := model_for pair tag r multiple owlNothing (by decide +kernel)
  refine ⟨v,i,l,p,e,⟨sem,root_sat sem h hr⟩,?_,?_⟩
  · have header := hr _ (.inl rfl)
    have person := hr _ (.inr (.inr rfl))
    have cls := hs _ (.inr (.inr (.inr rfl)))
    rintro _ (rfl | rfl | rfl)
    · exact ⟨trivial,header.2⟩
    · exact ⟨person.1,person.2.1,cls.1⟩
    · exact cls
  · rintro ⟨_,_,sat⟩
    have member : icext i (i.iIri socrates) (i.iIri mortal) :=
      (sat _ (.inr (.inl rfl))).2
    rw [h.chosen] at member
    exact sem.tables.vocabulary.classes.nothing.2 _ member

include pair in
/-- The import link alone does not force Socrates into Mortal. -/
theorem root_nonentailment :
    ¬ Rdf2004.Entails Joint multiple (· = root) (· = goal) := by
  obtain ⟨v,i,l,p,e,⟨sem,sat⟩,_,miss⟩ := root_countermodel pair tag r multiple
  exact fun ent => miss (ent v i l p e sem (by rintro _ rfl; exact sat) _ rfl)

#print axioms model_for
#print axioms consistent
#print axioms root_countermodel
#print axioms root_nonentailment
end L4Factoidal.OWL.RdfBased.ImportExample
