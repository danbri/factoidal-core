/-
An incomplete search for aliases in a resource-only RDF graph.
Every occurrence of an IRI uses one name map, including occurrences
as a predicate. Blank nodes share an assignment within the graph.

The search can discard candidates. A separate membership check
validates a returned assignment against the facts proved from the
OWL 2 RDF-Based Semantics tables. Failure gives no semantic verdict.
-/
import L4Factoidal.OWL.RdfBased.AliasFacts
import L4Factoidal.OWL.RdfBased.Rename
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.AliasSearch
open L4Factoidal.RDF RL SharedRestrictionCheck

structure Plan where
  names : WfIri → WfIri
  blanks : BNodeId → WfIri

def Plan.change (plan : Plan) : Rename.Change := ⟨plan.names,false⟩

def ground (plan : Plan) (t : Triple) : Triple :=
  let name := Rename.target plan.change
  let s := match t.s with
    | .iri u => Subject.iri (name u)
    | .bnode b => Subject.iri (plan.blanks b)
  let o := match t.o with
    | .iri u => Term.iri (name u)
    | .bnode b => Term.iri (plan.blanks b)
    | other => other
  ⟨s,name t.p,o⟩

private structure Pool where
  facts : List Triple
  allowNothing : Bool
  extra : List WfIri := []

private def standard : Pool := ⟨AliasFacts.facts,false,[]⟩
private def extended : Pool := ⟨AliasFacts.extended,true,[]⟩

private def acceptsWith (pool : Pool) (plan : Plan) (xs : List Triple) : Bool :=
  xs.all fun t => decide (ground plan t ∈ pool.facts)

def accepts (plan : Plan) (xs : List Triple) : Bool := acceptsWith standard plan xs
def acceptsExtended (plan : Plan) (xs : List Triple) : Bool := acceptsWith extended plan xs

private theorem acceptsWith_congr (pool : Pool) (plan : Plan) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) : acceptsWith pool plan xs = acceptsWith pool plan ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsWith,List.all_eq_true,same]

theorem accepts_congr (plan : Plan) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) : accepts plan xs = accepts plan ys :=
  acceptsWith_congr standard plan same

theorem acceptsExtended_congr (plan : Plan) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) : acceptsExtended plan xs = acceptsExtended plan ys :=
  acceptsWith_congr extended plan same

/-! ## Candidate generation -/

/-- The search retains at most this many partial assignments between
triples. There is no such limit in the interpretation conditions. -/
def maxCandidates : Nat := 32

/-- The two constructors of Subject keep blank labels separate from
IRIs even when their strings are identical. -/
private abbrev Bindings := List (Subject × WfIri)

private def bind (bs : Bindings) (entry : Subject × WfIri) : Option Bindings :=
  match bs.lookup entry.1 with
  | some old => if old = entry.2 then some bs else none
  | none => some (entry :: bs)

private def fresh (pool : Pool) (bs : Bindings) (s : Subject) (u : WfIri) : Option Bindings :=
  if u = owlThing ∨ u = owlSameAs ∨ u = owlBottomDataProperty then bind bs (s,u)
  else if (pool.allowNothing && u == owlNothing) || pool.extra.contains u then bind bs (s,u)
  else none

/-- A protected name must match literally. Fresh names and blank
nodes can denote one of the fixed choices or a supplied alternative. -/
private def matchName (pool : Pool) (bs : Bindings) (s : Subject) (u : WfIri) : Option Bindings :=
  match s with
  | .iri x =>
    if Rename.keep x then if x = u then some bs else none
    else fresh pool bs s u
  | .bnode _ => fresh pool bs s u

/-- The bindings required for one triple to match one ground fact.
Repetition of a name within the triple imposes equality too. -/
private def requirements (pool : Pool) (t fact : Triple) : Option Bindings := do
  let .iri s := fact.s | none
  let .iri o := fact.o | none
  let obj ← t.o.toSubject?
  let bs ← matchName pool [] (.iri t.p) fact.p
  let bs ← matchName pool bs t.s s
  matchName pool bs obj o

private def extend (pool : Pool) : List Triple → List Bindings → List Bindings
  | [], candidates => candidates
  | _ :: _, [] => []
  | t :: ts, candidates =>
    let choices := pool.facts.filterMap (requirements pool t)
    let next := candidates.flatMap fun bs =>
      choices.filterMap fun extra => extra.foldlM bind bs
    extend pool ts (next.take maxCandidates)

private def complete (bs : Bindings) : Plan where
  names u := (bs.lookup (.iri u)).getD u
  blanks b := (bs.lookup (.bnode b)).getD owlThing

private def propose (xs : List Triple) (pool : Pool := standard) : List Plan :=
  (extend pool (Legacy.ordered xs) [[]]).map complete

private def search (pool : Pool) (xs : List Triple) : Option Plan :=
  if resourceOnly xs then (propose xs pool).find? (fun plan => acceptsWith pool plan xs)
  else none

/-- Search a deterministic, duplicate-free presentation and verify
the candidate on the input. -/
def find (xs : List Triple) : Option Plan :=
  if resourceOnly xs then (propose xs).find? (fun plan => accepts plan xs)
  else none

/-- Additional empty-class choices can change which branches survive
the candidate limit, so this search is opt-in. -/
def findExtended (xs : List Triple) : Option Plan := search extended xs

private theorem checked (pool : Pool) {xs : List Triple} {plan : Plan}
    (h : search pool xs = some plan) :
    resourceOnly xs = true ∧ acceptsWith pool plan xs = true := by
  unfold search at h
  split at h
  · have ok := List.find?_some h
    exact ⟨by assumption,ok⟩
  · contradiction

theorem accepted {xs : List Triple} {plan : Plan} (h : find xs = some plan) :
    accepts plan xs = true :=
  (checked standard h).2

theorem acceptedExtended {xs : List Triple} {plan : Plan} (h : findExtended xs = some plan) :
    acceptsExtended plan xs = true :=
  (checked extended h).2

theorem resource {xs : List Triple} {plan : Plan} (h : find xs = some plan) :
    resourceOnly xs = true :=
  (checked standard h).1

theorem resourceExtended {xs : List Triple} {plan : Plan} (h : findExtended xs = some plan) :
    resourceOnly xs = true :=
  (checked extended h).1

private theorem search_congr (pool : Pool) {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    search pool xs = search pool ys := by
  unfold search
  rw [← Legacy.resource_congr same]
  split
  · have eq : (fun plan => acceptsWith pool plan xs) = (fun plan => acceptsWith pool plan ys) :=
      funext fun plan => acceptsWith_congr pool plan same
    unfold propose
    rw [Legacy.ordered_congr same (by assumption),eq]
  · rfl

theorem find_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    find xs = find ys :=
  search_congr standard same

theorem findExtended_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    findExtended xs = findExtended ys :=
  search_congr extended same

/-- Try additional denotations and facts from a particular model.
This checks membership only. Any semantic use requires an independent
proof of the supplied facts for that model. -/
def findIn (facts : List Triple) (extra : List WfIri) (xs : List Triple) : Option Plan :=
  search ⟨facts,true,extra⟩ xs

theorem findIn_congr (facts : List Triple) (extra : List WfIri) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    findIn facts extra xs = findIn facts extra ys :=
  search_congr _ same

theorem acceptedIn {facts : List Triple} {extra : List WfIri} {xs : List Triple} {plan : Plan}
    (h : findIn facts extra xs = some plan) :
    (xs.all fun t => decide (ground plan t ∈ facts)) = true :=
  (checked (pool := ⟨facts,true,extra⟩) h).2

#print axioms findIn_congr
#print axioms acceptedIn

/-! ## Controls -/

private def x : WfIri := ⟨"urn:example:x",rfl⟩
private def r : WfIri := ⟨"urn:example:r",rfl⟩
private def edge : Triple := ⟨.iri x,r,.bnode "b"⟩
private def data : Triple := ⟨.iri r,rdfType,.iri owlDatatypeProperty⟩

#guard (find []).isSome
#guard (find [edge,⟨.iri r,rdfType,.iri owlSymmetricProperty⟩,edge]).isSome
#guard (find [data,⟨.bnode "urn:example:r",rdfType,.iri owlClass⟩]).isSome
-- Neither a name nor a blank can change its alias between two triples.
#guard (find [edge,data]).isNone
#guard (find [⟨.bnode "b",rdfType,.iri owlClass⟩,
  ⟨.bnode "b",rdfType,.iri owlDatatypeProperty⟩]).isNone
-- Protected names, literals and triple terms cannot pass as fresh names.
#guard (find [⟨.iri owlThing,rdfType,.iri owlDatatypeProperty⟩]).isNone
#guard (find [⟨.iri x,r,.literal (Literal.string "text")⟩]).isNone
#guard (find [⟨.iri x,r,.tripleTerm (.iri x) r (.bnode "b")⟩]).isNone

-- Two disjoint ranges can both be empty. Neither the range of an
-- asserted edge nor the universal class can be disjoint from itself.
private def disjointRanges : List Triple :=
  [ ⟨.bnode "p",rdfType,.iri owlObjectProperty⟩,
    ⟨.bnode "p",rdfsSubPropertyOf,.iri r⟩,⟨.bnode "p",rdfsRange,.bnode "A"⟩,
    ⟨.bnode "q",rdfType,.iri owlObjectProperty⟩,
    ⟨.bnode "q",rdfsSubPropertyOf,.iri r⟩,⟨.bnode "q",rdfsRange,.bnode "B"⟩,
    ⟨.iri r,rdfType,.iri owlObjectProperty⟩,⟨.bnode "A",rdfType,.iri owlClass⟩,
    ⟨.bnode "B",rdfType,.iri owlClass⟩,⟨.bnode "A",owlDisjointWith,.bnode "B"⟩ ]

#guard (find disjointRanges).isNone
#guard (findExtended disjointRanges).isSome
#guard (findExtended [edge,⟨.iri r,rdfsRange,.iri x⟩,⟨.iri x,owlDisjointWith,.iri x⟩]).isNone
#guard (findExtended [⟨.iri owlThing,owlDisjointWith,.iri owlThing⟩]).isNone
#guard (findExtended [⟨.iri x,r,.literal (Literal.string "text")⟩]).isNone

#print axioms accepted
#print axioms resource
#print axioms find_congr
#print axioms acceptedExtended
#print axioms resourceExtended
#print axioms findExtended_congr
end L4Factoidal.OWL.RdfBased.AliasSearch
