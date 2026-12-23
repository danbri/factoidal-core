/-
A one-sided checker for OWL 2 RDF-Based inconsistency (Definition 4.4).
The input list is a finite presentation. Only its set of triples
affects the result. Search limits belong to this client alone.
-/
import L4Factoidal.OWL.RdfBased.PointClauses
import L4Factoidal.OWL.RdfBased.AssertedEdges
import L4Factoidal.OWL.RdfBased.EdgeClauses
import L4Factoidal.OWL.RdfBased.PathEffects

namespace L4Factoidal.OWL.RdfBased.PointCheck
open L4Factoidal.RDF RL RestrictionIndex ClauseCheck EdgeClauses
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)

variable {xs ys : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

/-- A search budget for the client. At depth zero only the chosen
resource is inspected. At each further level include implications
for each selected successor or universal counterexample. -/
structure Search where
  depth : Nat
  guided : Bool
  splits : Nat

def localFacts (xs : List Triple) (w : Path) : Clauses :=
  ClauseMap.lift (fun k => (w,k)) (PointClauses.clauses xs ++ AssertedEdges.clauses xs) ++
  PathEffects.clauses xs w

/-- On a deep pass, prioritise only existential restrictions forced by
unit propagation along the path so far. This test only schedules work.
Every retained implication still carries its own activation guard. -/
def select (xs : List Triple) (guided : Bool) (w : Path) (seen : Clauses) : List Step :=
  if !guided then steps xs
  else if refute 0 seen then []
  else (steps xs).filter fun r =>
    r.positive && refute 0 ([((w,r.name,true),false)] :: seen)

/-- A client can supply extra consequences for a selected edge.
The soundness proof below requires them under the same interpretation
and assignment as the local and path clauses. -/
def expandWith (edges : Path → Step → Clauses) (xs : List Triple) (guided : Bool) : Nat → Path → Clauses → Clauses
  | 0,w,_ => localFacts xs w
  | n+1,w,prior =>
    let here := localFacts xs w
    let seen := here ++ prior
    ((select xs guided w seen).flatMap fun r =>
      let edge := edges w r
      edge ++ expandWith edges xs guided n (r::w) (edge ++ seen)) ++ here

def expand (xs : List Triple) := expandWith (branch xs) xs

/-- Select subjects of membership assertions. Declaration triples
still contribute facts, even when skipped as starting points. -/
def roots (xs : List Triple) : List Term :=
  let declarations := [owlClass,owlRestriction,owlObjectProperty,owlFunctionalProperty,
    owlTransitiveProperty,VocabularyTables.owlOntology,RDFS.rdfsClass]
  ((xs.filter fun t => t.p == rdfType &&
    !declarations.any (fun u => t.o == .iri u)).map (·.s.toTerm)).eraseDups

def searchWith (edges : Path → Step → Clauses) (xs : List Triple) (budget : Search) : Bool :=
  (roots xs).any fun root =>
    let seed : Clause Atom := [(([],root,false),true)]
    refute budget.splits (seed :: expandWith edges xs budget.guided budget.depth [] [seed])

def search (xs : List Triple) := searchWith (branch xs) xs

/-- Each stage supplies its own proof. Bound the cost of copying graph
conditions across paths using the graph size times the number of
points in the first layer. Large inputs still get local reasoning.
The deeper pass only follows positive witnesses. -/
def attempts (xs : List Triple) : List Search :=
  let rs := steps xs
  if rs.isEmpty || rs.length > 16 || xs.length * (1 + rs.length) > 2048 then
    [⟨0,false,12⟩]
  else [⟨1,false,12⟩] ++
    if xs.length ≤ 140 && (rs.filter (·.positive)).length ≤ 6 then [⟨3,true,0⟩]
    else []

/-- Apply the overall size limit only after duplicate removal. -/
def run (xs : List Triple) : Bool :=
  xs.length ≤ 768 && !(roots xs).isEmpty && (attempts xs).any (search xs)

def check (xs : List Triple) : Bool := resourceOnly xs && run (Legacy.ordered xs)

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  unfold check
  rw [← Legacy.resource_congr same]
  by_cases h : resourceOnly xs = true
  · rw [Legacy.ordered_congr same h]
  · simp [h]

variable (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
include h holds

theorem localFacts_sound (x : i.idom) (w : Path) :
    ∀ c ∈ localFacts xs w, TrueAt (valuation i a x) c := by
  intro c mem
  rcases List.mem_append.mp mem with localMem | pathMem
  · refine ClauseMap.lift_sound (valuation i a x) ?_ c localMem
    intro d hd
    rcases List.mem_append.mp hd with point | edge
    · exact PointClauses.sound h holds (atPath i a x w) d point
    · exact AssertedEdges.sound h holds (atPath i a x w) d edge
  · exact PathEffects.sound h holds x w c pathMem

omit h holds in
theorem selected {r : Step} {b : Bool} {w : Path} {cs : Clauses}
    (mem : r ∈ select xs b w cs) : r ∈ steps xs := by
  unfold select at mem
  split at mem
  · exact mem
  split at mem
  · contradiction
  · exact (List.mem_filter.mp mem).1

theorem expandWith_sound (x : i.idom) {edges : Path → Step → Clauses}
    (safe : ∀ w r, r ∈ steps xs → ∀ c ∈ edges w r, TrueAt (valuation i a x) c)
    (b : Bool) (n : Nat) (w : Path) (prior : Clauses) :
    ∀ c ∈ expandWith edges xs b n w prior, TrueAt (valuation i a x) c := by
  induction n generalizing w prior with
  | zero => exact localFacts_sound h holds x w
  | succ n ih =>
    intro c mem
    rw [expandWith] at mem
    rcases List.mem_append.mp mem with children | here
    · obtain ⟨r,hr,part⟩ := List.mem_flatMap.mp children
      rcases List.mem_append.mp part with edge | child
      · exact safe _ _ (selected hr) c edge
      · exact ih _ _ c child
    · exact localFacts_sound h holds x w c here

theorem expand_sound (x : i.idom) (b : Bool) (n : Nat) (w : Path) (prior : Clauses) :
    ∀ c ∈ expand xs b n w prior, TrueAt (valuation i a x) c :=
  expandWith_sound h holds x (edges := branch xs)
    (fun _ _ hr => branch_sound h holds hr) b n w prior

theorem searchWith_false {budget : Search} {edges : Path → Step → Clauses}
    (safe : ∀ (x : i.idom) w r, r ∈ steps xs → ∀ c ∈ edges w r, TrueAt (valuation i a x) c)
    (ok : searchWith edges xs budget = true) : False := by
  obtain ⟨root,_,hit⟩ := List.any_eq_true.mp ok
  refine refute_sound hit (valuation i a (denotTerm i a root)) ?_
  intro c mem
  rcases List.mem_cons.mp mem with rfl | step
  · exact ⟨_,List.mem_cons_self,iff_of_true rfl rfl⟩
  · exact expandWith_sound h holds _ (safe _) _ _ [] _ c step

theorem search_false {budget : Search} (ok : search xs budget = true) : False :=
  searchWith_false h holds (budget := budget) (edges := branch xs)
    (fun _ _ _ hr => branch_sound h holds hr) ok

omit holds in
theorem sound (ok : check xs = true) : ¬ GraphDen.Satisfies i (.ofList xs) := by
  rintro ⟨a,sat⟩
  have found := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  obtain ⟨budget,_,hit⟩ := List.any_eq_true.mp found
  have same : GraphDen.HoldsAll i a (.ofList (Legacy.ordered xs)) :=
    fun t ht => sat t ((Legacy.mem_ordered t xs).mp ht)
  exact search_false h same (budget := budget) hit

omit h holds in
theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs : List Triple} (ok : check xs = true) (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  rintro ⟨v,i,l,p,embed,sem,sat⟩
  have truth := ((sem.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx l)).mp
    (sat _ rfl)).2
  rw [project_resource hx] at truth
  exact sound sem.tables ok truth

#print axioms check_congr
#print axioms localFacts_sound
#print axioms expandWith_sound
#print axioms expand_sound
#print axioms searchWith_false
#print axioms search_false
#print axioms sound
#print axioms inconsistent
end L4Factoidal.OWL.RdfBased.PointCheck
