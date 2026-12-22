/-
Construct a model of a finite RDF graph with possibly overlapping
domain and range declarations. Fresh names may co-denote and every
use of a name must agree, including uses in predicate position.
Search proposes an assignment only. All original triples are checked
or restored with the same assignment in the model.
-/
import L4Factoidal.OWL.RdfBased.EmptyRange
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.EmptyRangeCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck VocabularyTables
open AliasSearch (Plan ground blanks)
open Model.Expanded (XmlPair IncludesVocabulary)
open JointDatatypes (rdf)

private def bottom (u : WfIri) :=
  decide (u = owlBottomDataProperty ∨ u = owlBottomObjectProperty)

private def datatype (u : WfIri) :=
  decide (u ∈ datatypeNames ∨ u = RDFS.rdfsLiteral)

private def cls (u : WfIri) :=
  datatype u || decide (u = owlThing ∨ u = owlNothing ∨ u = RDFS.rdfsResource ∨
    u = RDFS.rdfsClass ∨ u = owlClass ∨ u = RDFS.rdfsDatatype ∨ u = owlDataRange)

private def extra (s q t : WfIri) : Bool :=
  ((q == rdfsDomain || q == rdfsRange) && bottom s && cls t) ||
  (q == rdfType && (
    (datatype s && (t == RDFS.rdfsDatatype || t == owlDataRange)) ||
    (cls s && (t == RDFS.rdfsClass || t == owlClass)) ||
    (bottom s && (t == RDFS.rdfProperty || t == owlObjectProperty))))

private theorem extra_sound {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {s q t : WfIri} (hit : extra s q t = true) :
    i.iext (i.iIri q) (i.iIri s) (i.iIri t) := by
  simp only [extra,cls,datatype,bottom,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at hit
  rcases hit with ⟨⟨rel,empty⟩,className⟩ | ⟨rfl,decl⟩
  · obtain ⟨prop,noEdges⟩ := EmptyRange.bottom h empty
    have both := EmptyRange.bounds h.relations prop noEdges (EmptyRange.cls h className)
    rcases rel with rfl | rfl
    · exact both.1
    · exact both.2
  · rcases decl with (⟨dt,rfl | rfl⟩ | ⟨cl,rfl | rfl⟩) | ⟨b,rfl | rfl⟩
    · exact EmptyRange.datatype h dt
    · exact (h.vocabulary.classes.dataRange.2 _).mpr (EmptyRange.datatype h dt)
    · exact EmptyRange.cls h cl
    · exact (h.vocabulary.classes.cls.2 _).mpr (EmptyRange.cls h cl)
    · exact (EmptyRange.bottom h b).1
    · exact (h.vocabulary.classes.objectProperty.2 _).mpr (EmptyRange.bottom h b).1

private def fact (t : Triple) : Bool :=
  (match t.s, t.o with
   | .iri s, .iri o => extra s t.p o
   | _, _ => false) || decide (t ∈ AliasFacts.extended)

private theorem fact_sound {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (a : BnodeAssignment i.idom) {t : Triple} (hit : fact t = true) :
    TripleHolds i a t := by
  rcases Bool.or_eq_true_iff.mp hit with new | old
  · obtain ⟨s,q,o⟩ := t
    cases s <;> cases o <;> try contradiction
    exact extra_sound h new
  · exact AliasFacts.soundExtended h a t (show t ∈ AliasFacts.extended from of_decide_eq_true old)

/-- Use an existing datatype for a fresh declared datatype. Try both
the universal and the empty class for ordinary class names. All other
fresh names are candidates for the empty data property. Protected
names are kept by Rename.target regardless of this proposal. -/
private def choice (xs : List Triple) (c : WfIri) (s : Subject) : WfIri :=
  if xs.any (fun t => t.s == s && t.p == rdfType &&
      (t.o == .iri RDFS.rdfsDatatype || t.o == .iri owlDataRange)) then xsdString
  else if xs.any (fun t =>
      (t.s == s && t.p == rdfType && (t.o == .iri owlClass || t.o == .iri RDFS.rdfsClass)) ||
      (t.o == s.toTerm && (t.p == rdfsRange || t.p == rdfsDomain))) then c
  else owlBottomDataProperty

private def plan (xs : List Triple) (c : WfIri) : Plan :=
  ⟨fun u => choice xs c (.iri u),fun b => choice xs c (.bnode b)⟩

private def accepts (xs : List Triple) (a : Plan) : Bool :=
  (AliasUniversal.residual xs).all fun t => fact (ground a t)

def check (xs : List Triple) : Bool :=
  xs.all AliasInput.names && xs.all FirstOmission.absent &&
    [owlThing,owlNothing].any (fun c => accepts xs (plan xs c))

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  have pick : choice xs = choice ys := by
    funext c s
    simp only [choice,List.any_eq_true,same]
  have eq : plan xs = plan ys := by unfold plan; rw [pick]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,accepts,eq,
    AliasUniversal.residual_congr same,same]

private theorem assigned {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {xs : List Triple} {a : Plan} (hx : resourceOnly xs = true) (hit : accepts xs a = true) :
    GraphDen.HoldsAll (Rename.rename i a.change) (blanks i a)
      (.ofList (AliasUniversal.residual xs)) := by
  intro t ht
  have holds := fact_sound h (blanks i a) (t := ground a t) (List.all_eq_true.mp hit t ht)
  have resource := List.all_eq_true.mp (AliasUniversal.resource hx) t ht
  obtain ⟨s,q,o⟩ := t
  cases o with
  | iri | bnode => cases s <;> exact holds
  | literal | tripleTerm => contradiction

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  simp only [check,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨_,absent⟩,c,_,checked⟩ := ok
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := assigned base.tables hx checked
  exact AliasReduction.of_assignment (plan := plan xs c) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
    (AliasUniversal.restore _ _ _ rest)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) ok

#print axioms extra_sound
#print axioms fact_sound
#print axioms check_congr
#print axioms assigned
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.EmptyRangeCheck
