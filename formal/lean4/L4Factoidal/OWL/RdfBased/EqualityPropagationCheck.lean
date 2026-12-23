/-
Finite certificates for OWL 2 RDF-Based equality propagation.
The input retains RDF 2004 terms throughout the proof of entailment.
Only the independent search for a premise model uses a projection.
-/
import L4Factoidal.OWL.RdfBased.EqualityPropagation
import L4Factoidal.OWL.RdfBased.AliasJointData
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.EqualityPropagationCheck
open L4Factoidal.RDF Spec2004 RL EqualityPropagation

def graph (xs : List Statement) : Graph2004 := fun t => t ∈ xs

private def equates (xs : List Statement) (x y : Subject) : Bool :=
  decide (⟨x,owlSameAs,resource y⟩ ∈ xs) ||
  xs.any fun t =>
    (decide (⟨.iri t.p,rdfType,.iri owlFunctionalProperty⟩ ∈ xs) &&
      decide (t.o = resource x) && decide (⟨t.s,t.p,resource y⟩ ∈ xs)) ||
    (decide (⟨.iri t.p,rdfType,.iri owlInverseFunctionalProperty⟩ ∈ xs) &&
      decide (t.s = x) && decide (⟨y,t.p,t.o⟩ ∈ xs))

/-- Keep the predicate and object of each source statement exactly.
The test only tries one equality step for each conclusion statement. -/
def check (xs ys : List Statement) : Bool :=
  ys.all fun t => decide (t ∈ xs) || xs.any fun u =>
    decide (u.p = t.p ∧ u.o = t.o) && equates xs u.s t.s

variable {xs ys xs' ys' : List Statement}

theorem check_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs')
    (dst : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,equates,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,src,dst]

private theorem witness {x y : Subject} (ok : equates xs x y = true) :
    Equated (graph xs) x y := by
  simp only [equates,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with edge | ⟨⟨s,q,o⟩,left,(⟨⟨decl,rfl⟩,right⟩ | ⟨⟨decl,rfl⟩,right⟩)⟩
  · exact .same edge
  · exact .functional (q := q) (s := s) decl left right
  · exact .inverse (q := q) (o := o) decl left right

theorem sound (ok : check xs ys = true) : Propagates (graph xs) (graph ys) := by
  simp only [check,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at ok
  intro t ht
  rcases ok t ht with mem | ⟨⟨x,q,o⟩,mem,⟨rfl,rfl⟩,eq⟩
  · exact .inl mem
  · exact .inr ⟨x,mem,witness eq⟩

/-- Project a finite presentation for the model search. The hypothesis
excludes terms with no shared representation. Distinct RDF 2004
statements can project to the same triple. -/
def presentation (xs : List Statement) (pg : (graph xs).Projectable) : List Triple :=
  xs.attach.map fun t => t.val.project (pg _ t.property)

theorem projected (pg : (graph xs).Projectable) :
    (graph xs).project pg = .ofList (presentation xs pg) := by
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff,GraphDen.mem_ofList,presentation,List.mem_map]
  constructor
  · rintro ⟨s,mem,rfl⟩
    exact ⟨⟨s,mem⟩,List.mem_attach ..,rfl⟩
  · rintro ⟨⟨s,mem⟩,_,rfl⟩
    exact ⟨s,mem,rfl⟩

theorem model_congr (src : ∀ t, t ∈ xs ↔ t ∈ xs')
    (pg : (graph xs).Projectable) (pg' : (graph xs').Projectable) :
    AliasJointData.check (presentation xs pg) =
      AliasJointData.check (presentation xs' pg') := by
  apply AliasJointData.check_congr
  intro t
  rw [← GraphDen.mem_ofList,← GraphDen.mem_ofList,← projected,← projected]
  have same : graph xs = graph xs' := Graph2004.ext src
  have eq {g h : Graph2004} (e : g = h) (p : g.Projectable) (q : h.Projectable) :
      g.project p = h.project q := by cases e; rfl
  rw [eq same pg pg']

/-- The one model obligation uses a certificate valid for every reading
of the premise projection. Entailment uses the actual source terms.
This does not establish entailment for arbitrary independent preimages
of the two projections. -/
theorem positive {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (reading : Reading) (multiple : Bool) (ok : check xs ys = true)
    (pg : (graph xs).Projectable)
    (model : AliasJointData.check (presentation xs pg) = true) :
    Rdf2004.ValidReading
      (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) reading)
      multiple .positive (· = graph xs) (· = graph ys) := by
  have all := (AliasJointData.sound xml reading multiple model).2
  exact Rdf2004.valid_positive_iff.mpr
    ⟨(sound ok).entails _ _,(all _ pg (projected pg)).2⟩

/-- A given alias assignment avoids any dependency on which proposal
a search would return. Compatibility checks RDF syntax, readability
checks the literal interpretations and the last check verifies every
edge of the supplied assignment against the joint interpretation. -/
theorem models {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (reading : Reading) (multiple : Bool) (pg : (graph xs).Projectable)
    (plan : AliasSearch.Plan)
    (input : AliasProjection.compatible (presentation xs pg) = true)
    (read : ProjectedLiterals.check (presentation xs pg) = true)
    (verify : AliasData.verify plan (presentation xs pg) = true)
    (u : Graph2004) (pu : u.Projectable) (eq : u.project pu = (graph xs).project pg) :
    Rdf2004.Consistent
      (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) reading)
      multiple (· = u) := by
  let tag := fun t => AliasProjection.language t = true
  have proj := eq.trans (projected pg)
  have valid : u.Valid (JointDatatypes.rdf o AliasJoint.admitted tag reading).syntaxRules :=
    AliasProjection.valid_compatible (fun _ h => .inr h) (fun _ h => h) input proj
  have reads := ProjectedLiterals.readable o AliasJoint.admitted tag reading read proj
  obtain ⟨_,_,_,_,_,sat,_⟩ := AliasJointData.of_assignment (multiple := multiple)
    xml AliasJoint.vocabulary proj valid reads verify
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

#print axioms models
#print axioms check_congr
#print axioms sound
#print axioms projected
#print axioms model_congr
#print axioms positive
end L4Factoidal.OWL.RdfBased.EqualityPropagationCheck
