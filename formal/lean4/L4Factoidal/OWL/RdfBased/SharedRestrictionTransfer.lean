/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5 and §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§0.3, 1.4–1.5, 3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

A successful shared-restriction check preserves satisfaction for
the same vocabulary, interpretation and literal assignment. The
projected premise can contain literals when their denotations agree.
All accepted conclusions are ground resource triples.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.RdfBased.SharedRestrictionCheck

namespace L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
open L4Factoidal.RDF RL

private def resource : Term → Bool
  | .iri _ | .bnode _ => true
  | _ => false

/-- Subjects are already IRIs or blank nodes. This condition excludes
literal and triple-term objects from every triple in the presentation. -/
def resourceOnly (xs : List Triple) : Bool := xs.all fun t => resource t.o

theorem target_resourceOnly {xs ys : List Triple} (h : check xs ys = true) :
    resourceOnly ys = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨_,_,rfl,_⟩ := conclusion_shape h ht
  rfl

/-- Read the presentation as a set of RDF 2004 statements. Requiring
the resource test avoids both loss of unrepresentable objects and
ambiguity between plain strings and explicitly typed strings. -/
def graph2004 (xs : List Triple) (_ : resourceOnly xs = true) : Spec2004.Graph2004 :=
  fun t => ∃ ok : t.o.Projectable, t.project ok ∈ xs

theorem graph2004_congr {xs ys : List Triple} {hx : resourceOnly xs = true}
    {hy : resourceOnly ys = true} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    graph2004 xs hx = graph2004 ys hy := by
  apply Spec2004.Graph2004.ext
  intro t
  simp only [graph2004,same]

theorem projectable {xs : List Triple} (h : resourceOnly xs = true) :
    (graph2004 xs h).Projectable := fun _ mem => mem.choose

theorem project_resource {xs : List Triple} (h : resourceOnly xs = true) :
    (graph2004 xs h).project (projectable h) = .ofList xs := by
  apply GraphDen.ext
  intro t
  rw [Spec2004.Graph2004.mem_project_iff,GraphDen.mem_ofList]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact hs.choose_spec
  · intro mem
    have ok := List.all_eq_true.mp h t mem
    obtain ⟨s,p,o⟩ := t
    cases o with
    | iri u => exact ⟨⟨s,p,.iri u⟩,⟨True.intro,mem⟩,rfl⟩
    | bnode b => exact ⟨⟨s,p,.bnode b⟩,⟨True.intro,mem⟩,rfl⟩
    | literal | tripleTerm => contradiction

private theorem project_mem {xs : List Triple} {g : Spec2004.Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList xs) {t : Spec2004.Statement} (ht : g t) :
    t.project (pg t ht) ∈ xs := by
  rw [← GraphDen.mem_ofList,← eq]
  exact Spec2004.Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩

/-- Agreement on a projected resource graph holds for any choice of
the two literal maps, including at unused typed names. -/
theorem compatible_of_resource {xs : List Triple} (h : resourceOnly xs = true)
    {i : RDF.Interp} (l : Spec2004.Assignment i)
    {g : Spec2004.Graph2004} {pg : g.Projectable} (proj : g.project pg = .ofList xs) :
    Spec2004.Compatible l g pg := by
  intro a t ht
  have ok := List.all_eq_true.mp h _ (project_mem proj ht)
  obtain ⟨s,p,o⟩ := t
  cases o with
  | iri | bnode => rfl
  | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction
  | typed => contradiction

theorem compatible_resource {xs : List Triple} (h : resourceOnly xs = true)
    {i : RDF.Interp} (l : Spec2004.Assignment i) :
    Spec2004.Compatible l (graph2004 xs h) (projectable h) :=
  compatible_of_resource h l (project_resource h)

/-! ## Coverage and truth of the conclusion -/

private theorem iri_of_project {u : WfIri} {o : Spec2004.Object} {ok : o.Projectable}
    (eq : o.project ok = .iri u) : o = .iri u := by
  cases o with
  | iri => cases eq; rfl
  | bnode | typed => contradiction
  | plain x => obtain ⟨_,_ | _⟩ := x <;> contradiction

theorem target_covered {xs ys : List Triple} (h : check xs ys = true)
    {v : Spec2004.Vocabulary} (names : Names.required v.iri)
    {g k : Spec2004.Graph2004} {pg : g.Projectable} {pk : k.Projectable}
    (prem : g.project pg = .ofList xs) (goal : k.project pk = .ofList ys)
    (covered : v.Covers g) : v.Covers k := by
  have subject (u : WfIri)
      (mem : (⟨.iri u,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs) : v.iri u := by
    rw [← GraphDen.mem_ofList,← prem] at mem
    obtain ⟨s,hs,eq⟩ := Spec2004.Graph2004.mem_project_iff.mp mem
    have sub : s.s = .iri u := congrArg Triple.s eq
    have seen := (covered s hs).1
    rw [sub] at seen
    exact seen
  intro t ht
  obtain ⟨p,q,eq,fp,fq⟩ := conclusion_shape h (project_mem goal ht)
  have sub : t.s = .iri p := congrArg Triple.s eq
  have pred : t.p = owlEquivalentProperty := congrArg Triple.p eq
  have obj : t.o = .iri q := iri_of_project (ok := pk t ht) (congrArg Triple.o eq)
  unfold Spec2004.Vocabulary.CoversStatement
  rw [sub,pred,obj]
  exact ⟨subject p fp,names.tables _ (.inr (by simp [Names.propertyNames])),subject q fq⟩

theorem transfer {xs ys : List Triple} (h : check xs ys = true)
    {v : Spec2004.Vocabulary} {i : RDF.Interp} {l : Spec2004.Assignment i}
    {p : Parameters i} {xml : String → Option i.idom}
    (rdf : Spec2004.Rdfs v l xml) (names : Names.required v.iri) (tables : SemanticTables i p)
    {g k : Spec2004.Graph2004} {pg : g.Projectable} {pk : k.Projectable}
    (prem : g.project pg = .ofList xs) (goal : k.project pk = .ofList ys)
    (compat : Spec2004.Compatible l g pg) (sat : Spec2004.Satisfies v l g) :
    Spec2004.Satisfies v l k := by
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project compat).mp sat
  have compatGoal := compatible_of_resource (target_resourceOnly h) l goal
  apply (rdf.toRdf.satisfies_project compatGoal).mpr
  refine ⟨target_covered h names prem goal cover,?_⟩
  rw [prem] at model
  rw [goal]
  exact sound h i tables.shared model

theorem transfer_resources {xs ys : List Triple} (h : check xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    {v : Spec2004.Vocabulary} {i : RDF.Interp} {l : Spec2004.Assignment i}
    {p : Parameters i} {xml : String → Option i.idom}
    (rdf : Spec2004.Rdfs v l xml) (names : Names.required v.iri) (tables : SemanticTables i p)
    (sat : Spec2004.Satisfies v l (graph2004 xs hx)) :
    Spec2004.Satisfies v l (graph2004 ys hy) :=
  transfer h rdf names tables (project_resource hx) (project_resource hy)
    (compatible_resource hx l) sat

/-- Definition 4.5, including the vocabulary obligation for every model
of the premise. No additional semantic assumptions on the goal. -/
theorem entails_resources {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs ys : List Triple} (h : check xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  exact transfer_resources h hx hy sem.rdf.toRdfs sem.names sem.tables (sat _ rfl)

#print axioms entails_resources
#print axioms graph2004_congr
#print axioms project_resource
#print axioms compatible_resource
#print axioms target_covered
#print axioms transfer
#print axioms transfer_resources
end L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
