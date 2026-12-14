import L4Factoidal.OWL.MappingDeclarations

/-!
Finite implementation of OWL 2 Mapping to RDF Graphs, Tables 5–7 and 9.
List order and duplicates have no semantic significance. The input to
declarationResidualList has already had its header removed. Supply the
resulting list to decl, allDecl, initialMaps and compatible.
-/
namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

/-! ## Removal and replacement -/

private instance (xs : List Triple) (t : Triple) : Decidable (t ∈ GraphDen.ofList xs) :=
  inferInstanceAs (Decidable (t ∈ xs))

private instance (xs : List Triple) (s : Subject) (p : WfIri) :
    Decidable (NodeEdge (.ofList xs) s p) := by
  unfold NodeEdge
  change Decidable (∃ t ∈ xs, t.s = s ∧ t.p = p ∧ t.o.toSubject?.isSome)
  infer_instance

private instance (xs : List Triple) (t : Triple) :
    Decidable (Redundant (.ofList xs) t) := by unfold Redundant; infer_instance

def table5List (xs : List Triple) : List Triple :=
  xs.filter fun t => !decide (Redundant (.ofList xs) t)

theorem table5List_eq (xs : List Triple) :
    GraphDen.ofList (table5List xs) = table5 (.ofList xs) := by
  apply GraphDen.ext
  intro t
  change t ∈ table5List xs ↔ t ∈ xs ∧ ¬ Redundant (.ofList xs) t
  simp [table5List]

private instance (t : Triple) : Decidable (NamedType t) := by
  unfold NamedType
  cases t.s <;> infer_instance

private instance (t : Triple) : Decidable (OntologyProperty t) := by
  unfold OntologyProperty; infer_instance

private instance (t : Triple) : Decidable (ObjectCharacteristic t) := by
  unfold ObjectCharacteristic; infer_instance

private def replacements (t : Triple) : List Triple :=
  (if OntologyProperty t then [typeTriple t.s owlAnnotationProperty] else [t]) ++
    (if ObjectCharacteristic t then [typeTriple t.s owlObjectProperty] else [])

private theorem mem_replacements (t u : Triple) : u ∈ replacements t ↔ Replacement t u := by
  by_cases h : OntologyProperty t <;> by_cases hc : ObjectCharacteristic t <;>
    simp [replacements, Replacement, h, hc]

def table6List (xs : List Triple) : List Triple := xs.flatMap replacements

theorem table6List_eq (xs : List Triple) :
    GraphDen.ofList (table6List xs) = table6 (.ofList xs) := by
  apply GraphDen.ext
  intro u
  change u ∈ table6List xs ↔ ∃ t ∈ xs, Replacement t u
  simp [table6List, mem_replacements]

def declarationResidualList (xs : List Triple) : List Triple := table6List (table5List xs)

theorem declarationResidualList_eq (xs : List Triple) :
    GraphDen.ofList (declarationResidualList xs) = declarationResidual (.ofList xs) := by
  rw [declarationResidualList, table6List_eq, table5List_eq, declarationResidual]

theorem declarationResidualList_congr {xs ys : List Triple}
    (h : GraphDen.ofList xs = GraphDen.ofList ys) :
    GraphDen.ofList (declarationResidualList xs) = GraphDen.ofList (declarationResidualList ys) := by
  rw [declarationResidualList_eq, declarationResidualList_eq, h]

/-! ## Declaration lookup -/

private instance (xs : List Triple) (k : EntityKind) (i : WfIri) (b : BNodeId) :
    Decidable (ReifiedDeclaration (.ofList xs) k i b) := by
  exact decidable_of_iff _ (reifiedDeclaration_iff _ _ _ _).symm

private def reified (xs : List Triple) (k : EntityKind) (i : WfIri) : Triple → Bool
  | ⟨.bnode b, p, o⟩ => decide (p = owlAnnotatedSource ∧ o = .iri i ∧
      ReifiedDeclaration (.ofList xs) k i b)
  | _ => false

def decl (xs : List Triple) (k : EntityKind) (i : WfIri) : Bool :=
  decide (typeTriple (.iri i) (declarationType k) ∈ xs) || xs.any (reified xs k i)

theorem decl_iff (xs : List Triple) (k : EntityKind) (i : WfIri) :
    decl xs k i = true ↔ Decl (.ofList xs) k i := by
  simp only [decl, Decl, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, GraphDen.mem_ofList]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨s, p, o⟩, _, h⟩
    cases s with
    | iri => contradiction
    | bnode b => exact ⟨b, (of_decide_eq_true h).2.2⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨.bnode b, owlAnnotatedSource, .iri i⟩, ((reifiedDeclaration_iff ..).mp hb).2.1,
      decide_eq_true ⟨rfl, rfl, hb⟩⟩

def ofDeclarations (xs : List (EntityKind × WfIri)) : Declarations :=
  fun k i => (k, i) ∈ xs

def allDecl (xs : List Triple) (imp : List (EntityKind × WfIri)) (k : EntityKind)
    (i : WfIri) : Bool :=
  decl xs k i || decide ((k, i) ∈ imp) || decide (DL.Builtin k i)

theorem allDecl_iff (xs : List Triple) (imp : List (EntityKind × WfIri))
    (k : EntityKind) (i : WfIri) :
    allDecl xs imp k i = true ↔ AllDecl (.ofList xs) (ofDeclarations imp) k i := by
  simp [allDecl, AllDecl, decl_iff, ofDeclarations, or_assoc]

theorem allDecl_congr {xs ys : List Triple} {a b : List (EntityKind × WfIri)}
    (h : GraphDen.ofList xs = GraphDen.ofList ys) (hi : ofDeclarations a = ofDeclarations b) :
    allDecl xs a = allDecl ys b := by
  funext k i
  apply Bool.eq_iff_iff.mpr
  rw [allDecl_iff, allDecl_iff, h, hi]

theorem decl_congr {xs ys : List Triple} (h : GraphDen.ofList xs = GraphDen.ofList ys) :
    decl xs = decl ys := by
  funext k i
  apply Bool.eq_iff_iff.mpr
  rw [decl_iff, decl_iff, h]

/-! ## Initialization and conflicts -/

def initialMaps (xs : List Triple) (imp : List (EntityKind × WfIri)) : Assignments :=
  assignEntities fun k x => match x with
    | .iri i => if allDecl xs imp k i then some i else none
    | .bnode _ => none

theorem initialMaps_eq (xs : List Triple) (imp : List (EntityKind × WfIri)) :
    initialMaps xs imp = initial (AllDecl (.ofList xs) (ofDeclarations imp)) := by
  unfold initialMaps initial
  apply congrArg assignEntities
  funext k x
  cases x with
  | bnode => rfl
  | iri i =>
    by_cases h : allDecl xs imp k i = true <;>
      simp only [initialEntity, ← allDecl_iff, h, if_true]

theorem initialMaps_congr {xs ys : List Triple} {a b : List (EntityKind × WfIri)}
    (h : GraphDen.ofList xs = GraphDen.ofList ys) (hi : ofDeclarations a = ofDeclarations b) :
    initialMaps xs a = initialMaps ys b := by
  rw [initialMaps_eq, initialMaps_eq, h, hi]

/-- A local declaration either has the declared IRI as the subject
of a type triple or as the object of an annotatedSource triple. -/
private def candidates : Triple → List WfIri
  | ⟨.iri i, p, _⟩ => if p = rdfType then [i] else []
  | ⟨.bnode _, p, .iri i⟩ => if p = owlAnnotatedSource then [i] else []
  | _ => []

private def names (xs : List Triple) (imp : List (EntityKind × WfIri)) : List WfIri :=
  xs.flatMap candidates ++ imp.map Prod.snd

private theorem builtin_outside {xs : List Triple} {imp : List (EntityKind × WfIri)}
    {i : WfIri} (h : i ∉ names xs imp) {k : EntityKind}
    (a : AllDecl (.ofList xs) (ofDeclarations imp) k i) : DL.Builtin k i := by
  rcases a with (direct | ⟨b, reif⟩) | imported | builtin
  · apply False.elim ∘ h
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨typeTriple (.iri i) (declarationType k), direct, by simp [typeTriple, candidates]⟩))
  · apply False.elim ∘ h
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨⟨.bnode b, owlAnnotatedSource, .iri i⟩, ((reifiedDeclaration_iff ..).mp reif).2.1,
        by simp [candidates]⟩))
  · exact (h (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(k, i), imported, rfl⟩)))).elim
  · exact builtin

private def exclusive (ce dr ope dpe ap : Bool) : Bool :=
  !(ope && dpe) && !(ope && ap) && !(dpe && ap) && !(ce && dr)

/-- Table 9 and the §3.2.1 exclusions at initialization. Names outside
the finite candidate list can have only built-in declarations. -/
def compatible (xs : List Triple) (imp : List (EntityKind × WfIri)) : Bool :=
  names xs imp |>.all fun i =>
    let d := allDecl xs imp
    exclusive (d .cls i) (d .datatype i) (d .objectProperty i)
      (d .dataProperty i) (d .annotationProperty i)

theorem compatible_iff (xs : List Triple) (imp : List (EntityKind × WfIri)) :
    compatible xs imp = true ↔ Compatible (AllDecl (.ofList xs) (ofDeclarations imp)) := by
  simp only [compatible, List.all_eq_true, exclusive, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, allDecl_iff, and_assoc, Compatible, Exclusive]
  constructor
  · intro ok i
    by_cases h : i ∈ names xs imp
    · exact ok i h
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rintro ⟨a, b⟩ <;>
        cases DL.Builtin.disjoint (builtin_outside h a) (builtin_outside h b)
  · exact fun ok i _ => ok i

theorem compatible_initialMaps_iff (xs : List Triple) (imp : List (EntityKind × WfIri)) :
    compatible xs imp = true ↔ (initialMaps xs imp).valid := by
  rw [initialMaps_eq, initial_valid_iff, compatible_iff]

theorem compatible_congr {xs ys : List Triple} {a b : List (EntityKind × WfIri)}
    (h : GraphDen.ofList xs = GraphDen.ofList ys) (hi : ofDeclarations a = ofDeclarations b) :
    compatible xs a = compatible ys b := by
  apply Bool.eq_iff_iff.mpr
  rw [compatible_iff, compatible_iff, h, hi]

#print axioms declarationResidualList_eq
#print axioms declarationResidualList_congr
#print axioms decl_iff
#print axioms allDecl_iff
#print axioms initialMaps_eq
#print axioms compatible_iff
#print axioms compatible_congr

end L4Factoidal.OWL.Mapping
