/-
Finite certificates for joint datatype ranges. Search for inclusive
integer endpoints by testing membership of adjacent values. Only the
certificate, not the choice of candidates, enters the containment proof.
The interval can draw its two endpoints from different range axioms.
-/
import L4Factoidal.OWL.RdfBased.JointRange
import L4Factoidal.OWL.NumericRangeBounds
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder
import L4Factoidal.OWL.RdfBased.AliasProjection

namespace L4Factoidal.OWL.RdfBased.JointRangeCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open DS.Numeric Struct.DL.DatatypeVocabulary

private def low : List Int := [0, 1, -128, -32768, -2147483648, -9223372036854775808]
private def high : List Int :=
  [-1, 0, 127, 255, 32767, 65535, 2147483647, 4294967295, 9223372036854775807,
   18446744073709551615]

/-- Acceptance needs actual bounds, even if the requested range is
unbounded. Either input can supply both endpoints. -/
def between (a b c : WfIri) : Bool :=
  (low.any fun n => decide (inBounds a n ∧ ¬ inBounds a (n - 1) ∧ inBounds c n)) &&
  (high.any fun n => decide (inBounds b n ∧ ¬ inBounds b (n + 1) ∧ inBounds c n))

theorem between_sound {a b c : WfIri} (h : between a b c = true) :
    integerType a ∧ integerType b ∧ integerType c ∧
    ∀ z, inBounds a z → inBounds b z → inBounds c z := by
  simp only [between,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,_,au,below,cu⟩,w,_,bw,above,cw⟩ := h
  refine ⟨inBounds_type au,inBounds_type bw,inBounds_type cu,?_⟩
  intro z az bz
  apply inBounds_between cu cw
  · by_cases lt : z < u
    · exact (below (inBounds_between az au (by omega) (by omega))).elim
    · omega
  · by_cases lt : w < z
    · exact (above (inBounds_between bw bz (by omega) (by omega))).elim
    · omega

private def ranges (xs : List Triple) (x : Subject) : List WfIri :=
  xs.filterMap fun t => match t.o with
    | .iri d => if t.s = x ∧ t.p = rdfsRange then some d else none
    | _ => none

private theorem range_iff {xs : List Triple} {x : Subject} {d : WfIri} :
    d ∈ ranges xs x ↔ (⟨x,rdfsRange,.iri d⟩ : Triple) ∈ xs := by
  rw [ranges,List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,p,t⟩,mem,eq⟩
    cases t <;> try contradiction
    rename_i j
    change (if s = x ∧ p = rdfsRange then some j else none) = some d at eq
    split at eq <;> try contradiction
    next h => obtain ⟨rfl,rfl⟩ := h; cases eq; exact mem
  · intro mem
    exact ⟨_,mem,if_pos ⟨rfl,rfl⟩⟩

private def derive (xs : List Triple) (x : Subject) (p d : WfIri) : Bool :=
  let ts := ranges xs x
  (p == rdfsRange && ts.any (fun a => ts.any fun b => between a b d)) ||
  (p == rdfsSubPropertyOf &&
    decide ((⟨.iri d,rdfType,.iri RDFS.rdfProperty⟩ : Triple) ∈ xs) &&
    ts.any (fun a => decide (RealFamily a.val) &&
      ts.any fun b => decide (b = xsdString ∨ b = DS.rdfPlainLiteral)))

private def claim (xs : List Triple) (t : Triple) : Bool :=
  decide (t ∈ xs) || match t.o with
    | .iri d => derive xs t.s t.p d
    | _ => false

/-- Keep copied triples, including anonymous ontology headers. Require
a new range or subproperty conclusion and check the entire target. -/
def check (xs ys : List Triple) : Bool :=
  ys.any (fun t => (t.p == rdfsRange || t.p == rdfsSubPropertyOf) && decide (t ∉ xs)) &&
  resourceOnly xs && resourceOnly ys &&
  AliasProjection.supported xs && AliasProjection.supported ys &&
  ys.all (Legacy.inScope xs) && ys.all (claim xs)

theorem check_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  have same : claim xs = claim xs' := by
    funext t
    apply Bool.eq_iff_iff.mpr
    unfold claim
    split <;> simp only [derive,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      List.any_eq_true,range_iff,source]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Legacy.resource_congr source,Legacy.resource_congr target,
    AliasProjection.supported_congr source,AliasProjection.supported_congr target,
    Legacy.scope_congr source,same,List.any_eq_true,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,source,target]

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
  {r : Reading} {multiple : Bool} {i : RDF.Interp} {v : Vocabulary}
  {l : Assignment i} {p : Parameters i} {e : JointDatatypes.Domain o → i.idom}
  {xs ys : List Triple} {α : BnodeAssignment i.idom}

private theorem holds
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p e)
    (sat : GraphDen.HoldsAll i α (.ofList xs)) {t : Triple}
    (h : claim xs t = true) : TripleHolds i α t := by
  rcases Bool.or_eq_true_iff.mp h with copy | new
  · exact sat t (show t ∈ xs from of_decide_eq_true copy)
  obtain ⟨x,k,u⟩ := t
  cases u with
  | bnode | literal | tripleTerm => contradiction
  | iri d =>
    change derive xs x k d = true at new
    simp only [derive,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
      decide_eq_true_eq,beq_iff_eq,range_iff] at new
    rcases new with ⟨rfl,a,left,b,right,hit⟩ | ⟨⟨rfl,prop⟩,a,left,ha,b,right,hb⟩
    · obtain ⟨ha,hb,hc,inc⟩ := between_sound hit
      exact JointRange.intersection sem (JointRange.real_named o (JointRange.integer_real ha))
        (JointRange.real_named o (JointRange.integer_real hb))
        (JointRange.real_named o (JointRange.integer_real hc))
        (JointRange.integers o ha hb hc inc) (sat _ left) (sat _ right)
    · have name : b ∈ VocabularyTables.datatypeNames := by
        rcases hb with rfl | rfl <;> decide
      exact JointRange.empty_subproperty sem (JointRange.real_named o ha) name
        (JointRange.real_string o ha hb) (sat _ left) (sat _ right) (sat _ prop)

theorem sound (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) (multiple : Bool)
    {xs ys : List Triple} (ok : check xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      Rdf2004.Entails (JointDatatypes.rdf o iri tag r) multiple (· = g) (· = h) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hx⟩,hy⟩,src⟩,tgt⟩,scope⟩,proof⟩ := ok
  refine ⟨AliasProjection.exists_project src,AliasProjection.exists_project tgt,?_⟩
  intro g pg source h ph target
  rw [AliasProjection.unique_project src source (project_resource hx),
    AliasProjection.unique_project tgt target (project_resource hy)]
  rintro v i l p embed sem premise _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,sat⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp
    (premise _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  refine ⟨Legacy.covered cover rdf sem.names scope,?_⟩
  rw [project_resource] at sat
  rw [project_resource]
  obtain ⟨α,truth⟩ := sat
  exact ⟨α,fun t ht => holds sem truth (proof t ht)⟩

#print axioms between_sound
#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.JointRangeCheck
