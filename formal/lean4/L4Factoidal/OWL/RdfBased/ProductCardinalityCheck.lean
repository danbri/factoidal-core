/-
A finite graph client for the RDF-Based fibre count. Join restrictions
by their RDF nodes, keeping every candidate. A failed search makes no
claim about consistency. The proofs quantify over all projectable RDF
2004 preimages of the input graph and use a single blank node assignment.
-/
import L4Factoidal.OWL.RdfBased.ProductCardinality
import L4Factoidal.OWL.RdfBased.CardinalityInput

namespace L4Factoidal.OWL.RdfBased.ProductCardinalityCheck
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput

variable {xs ys : List Triple}

private def subjects (xs : List Triple) (q : WfIri) (a : Subject) : List Subject :=
  ((xs.filter fun t => t.p == q && t.o == a.toTerm).map (·.s)).eraseDups

private def objects (xs : List Triple) (q : WfIri) (a : Subject) : List Subject :=
  ((xs.filter fun t => t.p == q && t.s == a).flatMap fun t =>
    t.o.toSubject?.toList).eraseDups

private theorem mem_subjects {q : WfIri} {a b : Subject} :
    b ∈ subjects xs q a ↔ (⟨b,q,a.toTerm⟩ : Triple) ∈ xs := by
  simp only [subjects,List.mem_eraseDups,List.mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_,_⟩,⟨hit,rfl,rfl⟩,rfl⟩
    exact hit
  · exact fun hit => ⟨_,⟨hit,rfl,rfl⟩,rfl⟩

private theorem mem_objects {q : WfIri} {a b : Subject} :
    b ∈ objects xs q a ↔ (⟨a,q,b.toTerm⟩ : Triple) ∈ xs := by
  simp only [objects,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,
    Option.mem_toList,subject,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_,_⟩,⟨hit,rfl,rfl⟩,rfl⟩
    exact hit
  · exact fun hit => ⟨_,⟨hit,rfl,rfl⟩,rfl⟩

private def eitherWay (xs : List Triple) (q : WfIri) (a : Subject) :=
  subjects xs q a ++ objects xs q a

private def classes (xs : List Triple) (z : Subject) :=
  z :: eitherWay xs owlEquivalentClass z

private def exactCount : Bound → Bool
  | .exactly => true
  | _ => false

private structure Step where
  source : Subject
  target : Subject
  count : Nat

/-- The source must coincide with the existential restriction. The
target need only be a subclass of the inverse cardinality restriction.
The search is independent of the magnitude of the counts. -/
private def steps (xs : List Triple) : List Step :=
  ((entries xs).filter fun e => exactCount e.kind).flatMap fun e =>
    ((eitherWay xs owlInverseOf e.property).filter fun q =>
      decide ((⟨q,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs)).flatMap fun q =>
      (subjects xs owlOnProperty q).flatMap fun u =>
        ((objects xs owlSomeValuesFrom u).filter fun t =>
          decide (t ∈ classes xs e.node) ||
          decide ((⟨t,rdfsSubClassOf,e.node.toTerm⟩ : Triple) ∈ xs)).flatMap fun t =>
          (classes xs u).map fun s => ⟨s,t,e.n⟩

private def singleton (xs : List Triple) (c : Subject) : Bool :=
  (objects xs owlOneOf c).any fun s =>
    decide ((⟨s,rdfRest,.iri rdfNil⟩ : Triple) ∈ xs) &&
      (objects xs rdfFirst s).any fun _ => true

def clash (xs : List Triple) : Bool :=
  xs.any (·.p == owlOneOf) && xs.any (·.p == owlInverseOf) &&
    xs.any (·.p == owlCardinality) && AliasProjection.compatible xs &&
    let ss := steps xs
    ss.any fun first => singleton xs first.target &&
      ss.any fun second => second.target == first.source &&
        ss.any fun direct => direct.source == second.source && direct.target == first.target &&
          first.count * second.count != direct.count

private theorem steps_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (s : Step) :
    s ∈ steps xs ↔ s ∈ steps ys := by
  simp only [steps,List.mem_flatMap,List.mem_map,List.mem_filter,entries_congr same,
    classes,eitherWay,List.mem_cons,List.mem_append,mem_subjects,mem_objects,
    Bool.or_eq_true,decide_eq_true_eq,same]

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,singleton,List.any_eq_true,Bool.and_eq_true,steps_congr same,
    mem_objects,decide_eq_true_eq,AliasProjection.compatible_congr same,same]

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {i : RDF.Interp} {r : Reading} {multiple : Bool} {p : Parameters i}
    {embed : JointDatatypes.Domain o → i.idom}
    {g : Graph2004} {pg : g.Projectable} {l : Assignment i}
    {a : BnodeAssignment i.idom} {v : Vocabulary}
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (proj : g.project pg = .ofList xs) (sat : ∀ t, g t → Holds l a t)
    (cover : v.Covers g)

include sem proj sat in
private theorem classes_sound {c z : Subject} (mem : c ∈ classes xs z) (x : i.idom) :
    icext i x (denotSubject i a c) ↔ icext i x (denotSubject i a z) := by
  simp only [classes,eitherWay,List.mem_cons,List.mem_append,mem_subjects,mem_objects] at mem
  rcases mem with rfl | h | h
  · exact Iff.rfl
  · exact ((sem.tables.relations.equivalentClass _ _).mp (link proj sat h)).2.2 x
  · exact (((sem.tables.relations.equivalentClass _ _).mp (link proj sat h)).2.2 x).symm

include sem proj sat cover in
private theorem steps_sound {s : Step} (mem : s ∈ steps xs) :
    ProductCardinality.Link i (denotSubject i a s.source) (denotSubject i a s.target)
      s.count := by
  simp only [steps,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.or_eq_true,
    decide_eq_true_eq,mem_subjects,mem_objects] at mem
  obtain ⟨⟨z,f,k,n⟩,⟨e,kind⟩,q,⟨orient,fn⟩,u,onU,t,⟨someT,dst⟩,c,src,rfl⟩ := mem
  cases k <;> try contradiction
  obtain ⟨onV,count⟩ := read proj sat sem cover e
  have inv : i.iext (i.iIri owlInverseOf) (denotSubject i a q) (denotSubject i a f) := by
    simp only [eitherWay,List.mem_append,mem_subjects,mem_objects] at orient
    exact orient.elim (link proj sat) (fun back =>
      sem.tables.properties.condInverseOfSymmetric _ _ (link proj sat back))
  refine ProductCardinality.Link.of_restrictions sem.tables
    (link proj sat (y := .iri owlFunctionalProperty) fn) inv
    (classes_sound sem proj sat src) (link proj sat onU) (link proj sat someT) ?_ onV count
  rcases dst with eq | sub
  · exact fun y => (classes_sound sem proj sat eq y).mp
  · exact ((sem.tables.relations.subClassOf _ _).mp (link proj sat sub)).2.2

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,singleton,List.any_eq_true,Bool.and_eq_true,mem_objects,beq_iff_eq,
    bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨_,compat⟩,⟨rows,root,n⟩,h,⟨s,enum,rest,d,first,_⟩,
    ⟨cells,_,m⟩,j,rfl,⟨_,_,k⟩,l,⟨rfl,rfl⟩,ne⟩ := ok
  refine ⟨AliasProjection.exists_compatible compat,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,assign,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  have seq : SeqIs i (denotSubject i a s) [denotSubject i a d] :=
    ⟨_,link proj sat first,link proj sat (y := .iri rdfNil) rest,rfl⟩
  exact ne (ProductCardinality.product sem.tables (link proj sat enum) seq
    (steps_sound sem proj sat cover h) (steps_sound sem proj sat cover j)
    (steps_sound sem proj sat cover l))

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.ProductCardinalityCheck
