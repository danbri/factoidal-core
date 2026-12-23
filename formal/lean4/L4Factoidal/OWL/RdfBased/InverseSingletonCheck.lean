/-
Check for an existential restriction to a singleton applying to
owl:Thing, together with an upper bound on its inverse at the
singleton member. The proof works for every RDF 2004 preimage
of a projected graph, including ambiguous string literals elsewhere.
-/
import L4Factoidal.OWL.RdfBased.InverseSingleton
import L4Factoidal.OWL.RdfBased.CardinalityInput

namespace L4Factoidal.OWL.RdfBased.InverseSingletonCheck
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput

private def subjects (xs : List Triple) (q : WfIri) (a : Subject) : List Subject :=
  (xs.filter fun t => t.p == q && t.o == a.toTerm).map (·.s)

private theorem mem_subjects {xs : List Triple} {q : WfIri} {a b : Subject} :
    b ∈ subjects xs q a ↔ (⟨b,q,a.toTerm⟩ : Triple) ∈ xs := by
  simp only [subjects,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_,_⟩,⟨hit,rfl,rfl⟩,rfl⟩
    exact hit
  · exact fun hit => ⟨_,⟨hit,rfl,rfl⟩,rfl⟩

private def upper : Bound → Bool
  | .minimum => false
  | .maximum | .exactly => true

private def inverse (xs : List Triple) (q f : Subject) : Bool :=
  decide ((⟨q,owlInverseOf,f.toTerm⟩ : Triple) ∈ xs) ||
  decide ((⟨f,owlInverseOf,q.toTerm⟩ : Triple) ∈ xs)

/-- Follow each possible assignment. An extra rdf:first or rdf:rest
edge never invalidates a reading already present in the graph. -/
private def scan (xs : List Triple) (e : Entry) : Bool :=
  upper e.kind && (subjects xs rdfType e.node).any fun x =>
    (subjects xs rdfFirst x).any fun s =>
      decide ((⟨s,rdfRest,.iri rdfNil⟩ : Triple) ∈ xs) &&
      (subjects xs owlOneOf s).any fun c =>
        (subjects xs owlSomeValuesFrom c).any fun u =>
          decide ((⟨.iri owlThing,rdfsSubClassOf,u.toTerm⟩ : Triple) ∈ xs) &&
          xs.any fun t => t.s == u && t.p == owlOnProperty &&
            t.o.toSubject?.any fun q => inverse xs q e.property

def clash (xs : List Triple) : Bool :=
  xs.any (·.p == owlInverseOf) && xs.any (·.p == owlOneOf) &&
    AliasProjection.compatible xs && (entries xs).any (scan xs)

theorem clash_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    clash xs = clash ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,scan,inverse,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Option.any_eq_true,mem_subjects,decide_eq_true_eq,entries_congr same,
    AliasProjection.compatible_congr same,same]

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {xs : List Triple} (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true] at ok
  obtain ⟨⟨_,compat⟩,hit⟩ := ok
  refine ⟨AliasProjection.exists_compatible compat,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  simp only [scan,inverse,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Option.any_eq_true,subject,mem_subjects,decide_eq_true_eq] at hit
  obtain ⟨e,bound,kind,x,mem,s,first,rest,c,enum,u,someC,allU,
    ⟨_,_,_⟩,onU,⟨rfl,rfl⟩,q,rfl,orient⟩ := hit
  have inv : i.iext (i.iIri owlInverseOf) (denotSubject i a q) (denotSubject i a e.property) :=
    orient.elim (link proj sat) (fun back =>
      sem.tables.properties.condInverseOfSymmetric _ _ (link proj sat back))
  have seq : SeqIs i (denotSubject i a s) [denotSubject i a x] :=
    ⟨_,link proj sat first,link proj sat (y := .iri rdfNil) rest,rfl⟩
  obtain ⟨onV,countV⟩ := read proj sat sem cover bound
  cases hk : e.kind with
  | minimum => rw [hk] at kind; contradiction
  | maximum =>
    rw [hk] at countV
    exact InverseSingleton.refute sem.tables (link proj sat onU) (link proj sat someC)
      (link proj sat allU) (link proj sat enum) seq inv onV countV (link proj sat mem)
  | exactly =>
    rw [hk] at countV
    exact InverseSingleton.refute_exact sem.tables (link proj sat onU) (link proj sat someC)
      (link proj sat allU) (link proj sat enum) seq inv onV countV (link proj sat mem)

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.InverseSingletonCheck
