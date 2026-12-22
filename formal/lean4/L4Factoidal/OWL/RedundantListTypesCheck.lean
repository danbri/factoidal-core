/-
Optional preprocessing of a finite RDF graph before OWL mapping.
The strict mapping client never invokes this operation implicitly.
Its output can be read as a separate input with its own mapping result.
-/
import L4Factoidal.OWL.RedundantListTypes

namespace L4Factoidal.OWL.RedundantListTypesCheck
open L4Factoidal.RDF L4Factoidal.RDFS

private def literal : Term → Bool
  | .literal _ => true
  | _ => false

private theorem literal_iff (o : Term) : literal o = true ↔ ∃ l, o = .literal l := by
  cases o <;> simp [literal]

private theorem node_iff (o : Term) : o.toSubject?.isSome ↔ ∃ z : Subject, o = z.toTerm := by
  cases o with
  | iri i => exact ⟨fun _ => ⟨.iri i,rfl⟩,fun _ => rfl⟩
  | bnode b => exact ⟨fun _ => ⟨.bnode b,rfl⟩,fun _ => rfl⟩
  | _ =>
    constructor
    · intro h; contradiction
    · rintro ⟨z,eq⟩; cases z <;> contradiction

private def redundant (xs : List Triple) (t : Triple) : Bool :=
  t.p == rdfType && t.o == .iri rdfList &&
  xs.any (fun u => u.s == t.s && u.p == rdfFirst && literal u.o) &&
  xs.any (fun u => u.s == t.s && u.p == rdfRest && u.o.toSubject?.isSome)

private theorem redundant_iff {xs : List Triple} {t : Triple} :
    redundant xs t = true ↔ RedundantListTypes.Redundant (.ofList xs) t := by
  simp only [redundant, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, literal_iff,
    node_iff, RedundantListTypes.Redundant, GraphDen.mem_ofList]
  constructor
  · rintro ⟨⟨⟨p,o⟩,⟨⟨_,_,_⟩,f,⟨rfl,rfl⟩,l,rfl⟩⟩,⟨⟨_,_,_⟩,r,⟨rfl,rfl⟩,z,rfl⟩⟩
    exact ⟨p,o,⟨l,f⟩,⟨z,r⟩⟩
  · rintro ⟨p,o,⟨l,f⟩,⟨z,r⟩⟩
    exact ⟨⟨⟨p,o⟩,⟨_,f,⟨rfl,rfl⟩,l,rfl⟩⟩,⟨_,r,⟨rfl,rfl⟩,z,rfl⟩⟩

/-- Filter all occurrences of each redundant triple. Surviving triples
keep the input order, multiplicity and blank-node names. -/
def clean (xs : List Triple) : List Triple :=
  xs.filter fun t => !redundant xs t

theorem clean_den (xs : List Triple) :
    GraphDen.ofList (clean xs) = RedundantListTypes.clean (.ofList xs) := by
  apply GraphDen.ext
  intro t
  simp [clean, RedundantListTypes.mem_clean, ← redundant_iff]

theorem clean_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys) :
    GraphDen.ofList (clean xs) = .ofList (clean ys) := by
  rw [clean_den, clean_den, same]

theorem idempotent (xs : List Triple) : clean (clean xs) = clean xs := by
  apply List.filter_eq_self.mpr
  intro t ht
  have mem : t ∈ GraphDen.ofList (clean (clean xs)) := by
    rw [clean_den, clean_den, RedundantListTypes.idempotent, ← clean_den]
    exact ht
  exact (List.mem_filter.mp mem).2

theorem satisfies_iff {i : Interp} (d : RedundantListTypes.ListDomain i) (xs : List Triple) :
    GraphDen.Satisfies i (.ofList (clean xs)) ↔ GraphDen.Satisfies i (.ofList xs) := by
  rw [clean_den, RedundantListTypes.satisfies_iff d]

theorem rdfs11 {D : Spec11.DatatypeMap} {i : Spec11.DModel D}
    (hi : Spec11.Rdfs i) {xs : List Triple} (terms : ∀ t ∈ xs, Spec11.Term11 t.o) :
    Spec11.TrueIn i ⟨.ofList (clean xs),fun t ht => terms t (List.mem_filter.mp ht).1⟩ ↔
      Spec11.TrueIn i ⟨.ofList xs,terms⟩ := by
  have eq : (⟨.ofList (clean xs),fun t ht => terms t (List.mem_filter.mp ht).1⟩ : Spec11.Graph11) =
      RedundantListTypes.clean11 ⟨.ofList xs,terms⟩ := Subtype.ext (clean_den xs)
  rw [eq, RedundantListTypes.rdfs11 hi]

theorem rdfs12 {D : Spec12.DatatypeMap} {i : Spec12.DModel D}
    (hi : Spec12.Rdfs i) (xs : List Triple) :
    Spec12.Satisfies i.toModel (.ofList (clean xs)) ↔ Spec12.Satisfies i.toModel (.ofList xs) := by
  rw [clean_den, RedundantListTypes.rdfs12 hi]

#print axioms clean_den
#print axioms clean_congr
#print axioms idempotent
#print axioms satisfies_iff
#print axioms rdfs11
#print axioms rdfs12

end L4Factoidal.OWL.RedundantListTypesCheck
