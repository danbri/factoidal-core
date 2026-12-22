/-
Positive consistency certificates for disjoint classes and properties
in OWL 2 RDF-Based Semantics, Definition 4.4. Select a single alias for
each name, then verify every triple in the same model. The proposal can
fail even for a consistent input. No unique-name premise is needed.
-/
import L4Factoidal.OWL.RdfBased.DisjointModel
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace L4Factoidal.OWL.RdfBased.DisjointModelCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open AliasSearch (Plan ground blanks)
open AliasUniversal (residual)
open JointDatatypes (rdf)
open Model.Expanded (XmlPair IncludesVocabulary)

variable {xs ys : List Triple}

/-- Use a fixed orientation for an unordered pair, including when
both directions are written. An IRI and a blank label are distinct
keys even when their strings coincide. -/
private def key : Term → String
  | .iri u => "i" ++ u.val
  | .bnode b => "b" ++ b
  | _ => ""

private def second (t : Triple) : Term :=
  if key t.s.toTerm < key t.o then t.o else t.s.toTerm

private def onRight (xs : List Triple) (q : WfIri) (x : Term) : Bool :=
  xs.any fun t => t.p == q && second t == x

private def isClass (xs : List Triple) (x : Term) : Bool :=
  xs.any fun t => t.p == owlDisjointWith && (t.s.toTerm == x || t.o == x)

/-- Send an individual typed by the second class, or reached via the
second property, to the representative for inequality. Other ordinary
individuals default to the representative for identity. -/
private def other (xs : List Triple) (s : Subject) : Bool :=
  xs.any fun t =>
    (t.s == s && t.p == rdfType && onRight xs owlDisjointWith t.o) ||
    (t.o == s.toTerm && onRight xs owlPropertyDisjointWith (.iri t.p))

private def alias (xs : List Triple) (s : Subject) : WfIri :=
  if isClass xs s.toTerm then
    if onRight xs owlDisjointWith s.toTerm then owlIrreflexiveProperty else owlReflexiveProperty
  else if onRight xs owlPropertyDisjointWith s.toTerm || other xs s then owlDifferentFrom
  else owlSameAs

/-- Rename.target protects the reserved names in every position.
The same plan covers predicate, subject, object and blank node uses. -/
def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def relevant (t : Triple) : Bool :=
  t.p == owlDisjointWith || t.p == owlPropertyDisjointWith

def accepts (candidate : Plan) (xs : List Triple) : Bool :=
  xs.all fun t => decide (ground candidate t ∈ DisjointModel.facts)

def check (xs : List Triple) : Bool :=
  xs.any relevant && xs.all AliasInput.names && xs.all FirstOmission.absent &&
    accepts (plan xs) (residual xs)

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : onRight xs = onRight ys := by
    funext q x
    apply Bool.eq_iff_iff.mpr
    simp only [onRight,List.any_eq_true,same]
  have cls : isClass xs = isClass ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [isClass,List.any_eq_true,same]
  have rest : other xs = other ys := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp only [other,List.any_eq_true,eq,same]
  simp only [plan,alias,eq,cls,rest]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,accepts,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,same,
    plan_congr same,AliasUniversal.residual_congr same]

/-- Checking the ground facts is sufficient independently of how the
candidate was found. Literals and triple terms are outside this case. -/
theorem holds {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {candidate : Plan} (hx : resourceOnly xs = true) (ok : accepts candidate xs = true) :
    GraphDen.HoldsAll (Rename.rename i candidate.change) (blanks i candidate) (.ofList xs) := by
  intro t ht
  have hit : ground candidate t ∈ DisjointModel.facts :=
    of_decide_eq_true (List.all_eq_true.mp ok t ht)
  have fact := DisjointModel.sound h (blanks i candidate) _ hit
  have resource := List.all_eq_true.mp hx t ht
  obtain ⟨s,q,o⟩ := t
  cases o with
  | iri | bnode => cases s <;> exact fact
  | literal | tripleTerm => contradiction

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨_,absent⟩,verified⟩ := ok
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := holds base.tables (AliasUniversal.resource hx) verified
  exact AliasReduction.of_assignment (plan := plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
    (AliasUniversal.restore _ _ _ rest)

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).2
  exact consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) ok

#print axioms plan_congr
#print axioms check_congr
#print axioms holds
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.DisjointModelCheck
