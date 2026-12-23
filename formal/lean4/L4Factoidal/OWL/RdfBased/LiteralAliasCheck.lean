/-
Soundness of the string-valued model certificates of LiteralAliasPlan.
OWL 2 RDF-Based Semantics (2012), §§4–5. The two possible RDF 2004
literal forms may coexist in a graph, including at the very same
subject and property.
-/
import L4Factoidal.OWL.RdfBased.LiteralAlias
import L4Factoidal.OWL.RdfBased.LiteralAliasPlan
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.LiteralAliasCheck
open L4Factoidal.RDF Spec2004 RL VocabularyTables JointDatatypes
open Model.Expanded (U family realise nil XmlPair IncludesVocabulary injective)

variable {xs ys : List Triple}

private theorem chosen {test : String → Bool} (ok : someText xs test = true) :
    ∃ s, test s = true := by
  obtain ⟨t,_,h⟩ := List.any_eq_true.mp ok
  cases eq : t.o <;> rw [eq] at h <;> try contradiction
  exact ⟨_,h⟩

section Values

variable {o : Options} (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} (role : WfIri → Bool) (s : String)

private def text (D : Rdf2004.Specification (Domain o)) (s : String) : U (family o pair) :=
  realise o pair (D.data.plain ⟨s,none⟩)

/-- All occurrences of an IRI receive the same denotation, including
an input IRI that happens to equal the auxiliary name. Only names
outside the protected namespaces may take the proposed denotation. -/
private def plan (role : WfIri → Bool) : Rename.Change :=
  ⟨fun u => if role u then owlSameAs else LiteralAlias.auxiliary,true⟩

local notation "D₀" => rdf o iri tag r
local notation "B" => LiteralAlias.interp (text pair D₀ s) (fun _ => nil)
local notation "I" => Rename.rename B (plan role)
local notation "L" => Model.assignment (i := I) D₀ (realise o pair)

private theorem string_value (a : BnodeAssignment (I).idom) {x : Object} {px : x.Projectable}
    {w : WfLiteral} (obj : x.project px = .literal w) (dt : w.val.datatype = xsdString)
    (ok : JointReadable.check ⟨w.val.lexicalForm,xsdString⟩ = true) :
    (L).object a x = text pair D₀ w.val.lexicalForm := by
  rcases SharedLiteral.string_cases obj dt with rfl | rfl
  · rfl
  · obtain ⟨d,y,entry,read⟩ := JointReadable.sound o iri tag r ok
    obtain ⟨k,hk,_,lex⟩ := (D₀).standard_entry xsdString (by decide)
    obtain rfl := Option.some.inj (hk.symm.trans entry)
    exact (Model.Carrier.typed (i := I) (D := D₀) (e := realise o pair)
      (t := ⟨w.val.lexicalForm,xsdString⟩) hk read).trans
      (congrArg (realise o pair) ((D₀).strings _ _ ((lex _).symm.trans read)))

private theorem assigned_property (a : BnodeAssignment (I).idom) {u : Subject}
    (ok : property role u = true) : denotSubject I a u = (I).iIri owlSameAs := by
  cases u with
  | bnode => contradiction
  | iri u =>
    obtain ⟨fresh,pred⟩ := of_decide_eq_true ok
    change (B).iIri (Rename.target (plan role) u) = (B).iIri owlSameAs
    simp only [Rename.target,plan,fresh,pred,Bool.false_eq_true,if_false,if_true]

private theorem assigned_individual (a : BnodeAssignment (I).idom) {u : Subject}
    (ok : individual role u = true) : denotSubject I a u = text pair D₀ s := by
  cases u with
  | bnode => contradiction
  | iri u =>
    obtain ⟨fresh,ind⟩ := of_decide_eq_true ok
    change (B).iIri (Rename.target (plan role) u) = _
    simp only [Rename.target,plan,fresh,ind,Bool.false_eq_true,if_false]
    rfl

private theorem resource {p : Parameters I} (sem : SemanticTables I p)
    (a : BnodeAssignment (I).idom) (u : Subject) (c : WfIri)
    (ok : c = owlThing ∨ c = owlOntology ∨ property role u = true ∧
      (c = owlInverseFunctionalProperty ∨ c = owlObjectProperty ∨
        c = owlAnnotationProperty ∨ c = owlFunctionalProperty)) :
    icext I (denotSubject I a u) ((I).iIri c) := by
  rcases ok with rfl | rfl | ⟨prop,classes⟩
  · exact sem.vocabulary.classes.thing.2 _
  · exact sem.vocabulary.classes.thing.2 _
  rw [assigned_property pair role s a prop]
  have ip := sem.vocabulary.properties.sameAs.1
  rcases classes with rfl | rfl | rfl | rfl
  · refine (sem.properties.inverseFunctional _).mpr ⟨ip,?_⟩
    intro x y z xz yz
    exact ((sem.relations.sameAs x z).mp xz).trans ((sem.relations.sameAs y z).mp yz).symm
  · exact (sem.vocabulary.classes.objectProperty.2 _).mpr ip
  · exact ip
  · refine (sem.properties.functional _).mpr ⟨ip,?_⟩
    intro x y z xy xz
    exact ((sem.relations.sameAs x y).mp xy).symm.trans ((sem.relations.sameAs x z).mp xz)

private theorem iri_of_project {x : Object} {px : x.Projectable} {c : WfIri}
    (eq : x.project px = .iri c) : x = .iri c := by
  rcases x with _ | _ | ⟨_,_ | _⟩ | _ <;> cases eq <;> rfl

private theorem edge {p : Parameters I} (sem : SemanticTables I p)
    (a : BnodeAssignment (I).idom) {t : Statement} {pt : t.o.Projectable}
    (ok : accepts role s (t.project pt) = true) :
    (I).iext ((I).iIri t.p) (denotSubject I a t.s) ((L).object a t.o) := by
  unfold accepts Statement.project at ok
  dsimp only at ok
  cases obj : t.o.project pt with
  | iri c =>
    rw [obj] at ok
    obtain ⟨eq,classes⟩ := of_decide_eq_true ok
    rw [eq,iri_of_project obj]
    exact resource pair role s sem a t.s c classes
  | literal w =>
    rw [obj] at ok
    obtain ⟨ind,prop,dt,read,eq⟩ := of_decide_eq_true ok
    have pred : (I).iIri t.p = (I).iIri owlSameAs :=
      assigned_property pair role s a prop
    rw [pred,assigned_individual pair role s a ind,string_value pair role s a obj dt read,eq]
    exact sem.relations.sameAsReflexive _
  | bnode | tripleTerm => rw [obj] at ok; contradiction

private theorem violation {p : Parameters I} (sem : SemanticTables I p)
    (a : BnodeAssignment (I).idom) {t : Statement} {pt : t.o.Projectable}
    (ok : fails role s (t.project pt) = true) : ¬ Holds L a t := by
  unfold fails Statement.project at ok
  dsimp only at ok
  cases obj : t.o.project pt with
  | literal w =>
    rw [obj] at ok
    obtain ⟨ind,prop,dt,read,ne⟩ := of_decide_eq_true ok
    have pred : (I).iIri t.p = (I).iIri owlSameAs :=
      assigned_property pair role s a prop
    rintro ⟨_,hit⟩
    rw [pred,assigned_individual pair role s a ind,string_value pair role s a obj dt read] at hit
    have eq := (sem.relations.sameAs _ _).mp hit
    have same := (D₀).data.plain_injective _ _ (injective o pair _ _ eq)
    exact ne (congrArg Plain.text same).symm
  | iri | bnode | tripleTerm => rw [obj] at ok; contradiction

end Values

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading} {multiple : Bool}

private theorem witness (pair : XmlPair o) (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) {s : String} (ok : proposal xs s = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g ∧
      ∀ (a : BnodeAssignment i.idom) (t : Statement) (pt : t.o.Projectable),
        fails (predicate xs) s (t.project pt) = true → ¬ Holds l a t := by
  simp only [proposal,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨_,lex⟩,all⟩ := ok
  let D := rdf o iri tag r
  have read := ProjectedLiterals.readable o iri tag r lex eq
  obtain ⟨p,base⟩ := LiteralAlias.interpretation o pair iri tag r accept
    (text pair D s) (fun _ => nil) g.vocabulary.plain valid.2.1 multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := D)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan (predicate xs))
  have stable : Rename.Stable p (plan (predicate xs)) := by intro h; contradiction
  have model := Rename.interpretation base fix stable fac
  refine ⟨_,_,_,_,_,⟨model,?_,fun _ => nil,?_⟩,?_⟩
  · exact ProjectedLiterals.covers valid read
  · intro t ht
    have mem : t.project (pg _ ht) ∈ GraphDen.ofList xs := by
      rw [← eq]
      exact Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩
    have hit := edge pair (predicate xs) s model.tables (fun _ => nil)
      (t := t) (pt := pg _ ht) (all _ mem)
    exact ⟨model.rdf.properties _ _ _ hit,hit⟩
  · intro a t pt
    exact violation pair (predicate xs) s model.tables a (t := t) (pt := pt)

/-- Consistency certificate.
Says: each accepted projection has a preimage and every preimage has
a model at the joint map, for both RDF readings and tuple options.
Does not say: the RDF/XML reader preserves the source syntax. -/
theorem sound (pair : XmlPair o) (r : Reading) (multiple : Bool) (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  obtain ⟨s,accepted⟩ := chosen ok
  have compatible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) compatible eq
  obtain ⟨_,_,_,_,_,sat,_⟩ := witness (multiple := multiple) pair
    AliasJoint.vocabulary eq valid accepted
  exact ⟨valid,Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩⟩

/-- Non-vacuous entailment certificate.
Says: every pair of RDF 2004 readings has a consistent premise and
the conclusion follows at the very same parameters.
Does not say: these premises have a model under Direct Semantics. -/
theorem paired_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : paired xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .positive (· = g) (· = h) := by
  obtain ⟨source,ent⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eg,all⟩ := sound pair r multiple source
  obtain ⟨_,eh,transfer⟩ := SharedValueCheck.consequence_sound o AliasJoint.admitted
    (fun t => AliasProjection.language t = true) r multiple ent
  exact ⟨eg,eh,fun g pg eq h ph out =>
    Rdf2004.valid_positive_iff.mpr ⟨transfer g pg eq h ph out,(all g pg eq).2⟩⟩

/-- Countermodel certificate.
Says: all projected preimages are separately consistent at one map
and each proposed entailment fails there.
Does not say: the graphs can be jointly satisfied. -/
theorem counter_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) := by
  obtain ⟨goal,search⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,found⟩ := chosen search
  obtain ⟨accepted,rejected⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨t,mem,bad⟩ := List.any_eq_true.mp rejected
  have compatible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  obtain ⟨eh,goals⟩ := sound pair r multiple goal
  refine ⟨AliasProjection.exists_compatible compatible,eh,?_⟩
  intro g pg eq h ph out D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ u => .inr u) (fun _ u => u) compatible eq
  obtain ⟨v,i,l,p,e,sat,omitEdge⟩ := witness (multiple := multiple) pair
    AliasJoint.vocabulary eq valid accepted
  refine Rdf2004.valid_negative_iff.mpr ⟨?_,(goals h ph out).2⟩
  intro ent
  obtain ⟨_,a,holds⟩ := ent v i l p e sat.1 (by rintro _ rfl; exact sat.2) h rfl
  have hit : t ∈ h.project ph := by rw [out]; exact mem
  obtain ⟨u,hu,rfl⟩ := Graph2004.mem_project_iff.mp hit
  exact omitEdge a u (ph _ hu) bad (holds _ hu)

#print axioms sound
#print axioms paired_sound
#print axioms counter_sound
end L4Factoidal.OWL.RdfBased.LiteralAliasCheck
