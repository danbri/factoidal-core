/-
A countermodel certificate for identity claims in OWL 2 RDF-Based
Semantics (2012), Table 5.9. Check every triple under one assignment.
The two test names only select resources of a particular model.
-/
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.Model.Expanded.Coextensive

namespace L4Factoidal.OWL.RdfBased.DistinctClasses
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open AliasSearch (Plan ground)
open JointDatatypes (rdf)

private def first : WfIri := ⟨"urn:example:one",rfl⟩
private def second : WfIri := ⟨"urn:example:two",rfl⟩

private def plan (b : WfIri) : Plan :=
  ⟨fun u => if u = b then second else first,fun _ => first⟩

private def row (u v : WfIri) : List Triple :=
  [⟨.iri u,rdfType,.iri owlClass⟩,⟨.iri u,rdfType,.iri RDFS.rdfsClass⟩,
   ⟨.iri u,owlEquivalentClass,.iri v⟩,⟨.iri u,rdfsSubClassOf,.iri v⟩,
   ⟨.iri u,owlSameAs,.iri u⟩,⟨.iri u,owlDifferentFrom,.iri v⟩,
   ⟨.iri u,owlEquivalentClass,.iri u⟩,⟨.iri u,rdfsSubClassOf,.iri u⟩]

private def facts := row first second ++ row second first

variable {o : JointDatatypes.Options} {pair : XmlPair o}
  {lit : WfLiteral → U (family o pair)} {p : Parameters (model (family o pair) lit)}
  {xs ys : List Triple}

local notation "I" => model (family o pair) lit

private theorem row_sound (h : SemanticTables I p) (α : BnodeAssignment (I).idom)
    {u v : WfIri} (hu : classAlias u = true) (hv : classAlias v = true) (ne : u ≠ v) :
    GraphDen.HoldsAll I α (.ofList (row u v)) := by
  have a := alias_class lit hu
  have b := alias_class lit hv
  have e := coextensive lit hu hv
  intro t ht
  have mem : t ∈ row u v := ht
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.vocabulary.classes.cls.2 _).mpr a
  · exact a
  · exact (h.relations.equivalentClass _ _).mpr ⟨a,b,e⟩
  · exact (h.relations.subClassOf _ _).mpr ⟨a,b,fun x => (e x).mp⟩
  · exact h.relations.sameAsReflexive _
  · exact (h.relations.differentFrom _ _).mpr (alias_distinct _ hu hv ne)
  · exact (h.relations.equivalentClass _ _).mpr ⟨a,a,fun _ => Iff.rfl⟩
  · exact (h.relations.subClassOf _ _).mpr ⟨a,a,fun _ h => h⟩

private theorem sound (h : SemanticTables I p) (α : BnodeAssignment (I).idom) :
    GraphDen.HoldsAll I α (.ofList facts) := by
  intro t ht
  rcases List.mem_append.mp (show t ∈ row first second ++ row second first from ht) with h₁|h₂
  · exact row_sound h α rfl rfl (by decide +kernel : first ≠ second) t h₁
  · exact row_sound h α rfl rfl (by decide +kernel : second ≠ first) t h₂

private def verify (xs : List Triple) (b : WfIri) : Bool :=
  (AliasUniversal.residual xs).all fun t => decide (ground (plan b) t ∈ facts)

private def refutes (xs : List Triple) (t : Triple) : Bool :=
  match t.s,t.o with
  | .iri a,.iri b =>
    t.p == owlSameAs && a != b && !Rename.keep a && !Rename.keep b && verify xs b
  | _,_ => false

def counter (xs ys : List Triple) : Bool :=
  xs.all AliasInput.names && xs.all FirstOmission.absent && ys.all AliasInput.names &&
    ys.any (refutes xs)

theorem counter_congr {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  have eq : verify xs = verify xs' := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [verify,List.all_eq_true,AliasUniversal.residual_congr source]
  have same : refutes xs = refutes xs' := by
    funext t
    unfold refutes
    rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,source,goal,same]

theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [counter,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨_,absent⟩,_⟩,⟨s,q,t⟩,mem,hit⟩ := ok
  cases s with
  | bnode => contradiction
  | iri a =>
    cases t with
    | bnode | literal | tripleTerm => contradiction
    | iri b =>
      simp only [refutes,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at hit
      obtain ⟨⟨⟨⟨rfl,ne⟩,ka⟩,kb⟩,verified⟩ := hit
      obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
        (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
      have rest := AliasSearch.holdsOfFacts (plan := plan b) (AliasUniversal.resource hx)
        (sound base.tables _) verified
      obtain ⟨_,witness,sat⟩ := AliasReduction.witness (plan := plan b) base
        (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
        (AliasUniversal.restore _ _ _ rest)
      intro ent
      have result := ent _ _ _ _ _ witness (by rintro _ rfl; exact sat) _ rfl
      have sol := ((witness.rdf.toRdfs.toRdf.satisfies_project
        (compatible_resource hy _)).mp result).2
      rw [project_resource] at sol
      obtain ⟨α,holds⟩ := sol
      have eq := (witness.tables.relations.sameAs _ _).mp (holds ⟨.iri a,owlSameAs,.iri b⟩ mem)
      change name (M := family o pair) (Rename.target ⟨(plan b).names,true⟩ a) =
        name (Rename.target ⟨(plan b).names,true⟩ b) at eq
      simp only [Rename.target,ka,kb,Bool.false_eq_true,plan,ne,↓reduceIte] at eq
      exact alias_distinct (family o pair) rfl rfl (by decide +kernel : first ≠ second) eq

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have hit := (Bool.and_eq_true_iff.mp ok).1
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) hy ok

#print axioms counter_congr
#print axioms nonentailment_valid
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.DistinctClasses
