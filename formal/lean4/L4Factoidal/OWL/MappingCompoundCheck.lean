/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5, Tables 16 and 18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Match a compound axiom or an OWL 1 compatibility axiom. Each result
carries its derivation for the given main triple and the exact graph
of side triples. The caller checks membership in the residual graph,
applies annotation priority and enforces the parsing phases.
-/
import L4Factoidal.OWL.MappingMatch
import L4Factoidal.OWL.MappingSequenceCheck
import L4Factoidal.OWL.MappingCompoundAxioms

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Axioms

theorem compound_full {a r g} (h : Axioms.Compound a r g) : annotations r.body = [] := by
  cases h <;> rfl

private abbrev PatternMatch (rule : Occurrence → GraphDen → Prop) (t : Triple) :=
  Σ body : Axiom, {ts : List Triple // rule ⟨t,body⟩ (.ofList ts)}

private theorem members_graph (b : BNodeId) (p : WfIri) (h : Term) (ts : List Triple) :
    GraphDen.ofList (⟨.bnode b,p,h⟩ :: ts) = membersSide b p h (.ofList ts) := by
  apply GraphDen.ext
  intro t
  simp [membersSide]

private def negativeTriples (b : BNodeId) (w y : Subject) (p : WfIri) (z : Term) : List Triple :=
  [⟨.bnode b,owlSourceIndividual,w.toTerm⟩, ⟨.bnode b,owlAssertionProperty,y.toTerm⟩, ⟨.bnode b,p,z⟩]

private theorem negative_graph (b : BNodeId) (w y : Subject) (p : WfIri) (z : Term) :
    GraphDen.ofList (negativeTriples b w y p z) = negativeSide b w y p z := by
  apply GraphDen.ext
  intro t
  simp [negativeTriples, negativeSide, or_assoc]

private theorem empty_graph : GraphDen.ofList [] = ∅ := GraphDen.ext fun _ => by simp

private def values {α : Type} (f : Subject → Option α) (xs : List Triple) (h : Term) :
    Option (Σ vs : List α, {ts : List Triple // Axioms.Assigned f h vs (.ofList ts)}) := do
  let ⟨ys,ts⟩ ← subjects xs h
  let vs ← assign f ys
  return ⟨vs.val,ts.val,ys,ts.property,vs.property⟩

/-- The position of a key property in its subsequence is fixed by the
assignment. A missing role prevents the whole match. -/
private def partition (a : Assignments) : (ys : List Subject) →
    Option (Σ ps : List ObjPropExpr, {ds : List WfIri // KeyPartition a ys ps ds})
  | [] => some ⟨[],[],.nil⟩
  | y :: ys => do
    let ⟨ps,ds⟩ ← partition a ys
    match hp : a.OPE y with
    | some p => return ⟨p :: ps,ds.val,.obj hp ds.property⟩
    | none =>
      match hd : a.DPE y with
      | some d => return ⟨ps,d :: ds.val,.data hd ds.property⟩
      | none => none

private def key (a : Assignments) (xs : List Triple) (x : Subject) (h : Term) :
    Option (PatternMatch (Compound a) ⟨x,owlHasKey,h⟩) := do
  match hx : a.CE x with
  | some c =>
    let ⟨ys,ts⟩ ← subjects xs h
    let ⟨ps,ds⟩ ← partition a ys
    if ne : 0 < ps.length ∨ 0 < ds.val.length then
      return ⟨.hasKey [] c ps ds.val,ts.val,.hasKey ys hx ts.property ds.property ne⟩
    else none
  | _ => none

private def chain (a : Assignments) (xs : List Triple) (x : Subject) (h : Term) :
    Option (PatternMatch (Compound a) ⟨x,owlPropertyChainAxiom,h⟩) := do
  match hx : a.OPE x with
  | some p =>
    let ⟨ps,ts⟩ ← values a.OPE xs h
    if arity : 2 ≤ ps.length then
      return ⟨.subObjectPropertyOf [] (.chain ps) p,ts.val,
        .propertyChain hx ts.property arity⟩
    else none
  | _ => none

private def disjointUnion (a : Assignments) (xs : List Triple) (x : WfIri) (h : Term) :
    Option (PatternMatch (Compound a) ⟨.iri x,owlDisjointUnionOf,h⟩) := do
  match hx : a.CE (.iri x) with
  | some (.cls c) =>
    let ⟨cs,ts⟩ ← values a.CE xs h
    if arity : 2 ≤ cs.length then
      return ⟨.disjointUnion [] c cs,ts.val,.disjointUnion hx ts.property arity⟩
    else none
  | _ => none

private def disjointClasses (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (PatternMatch (Compound a) (typeTriple (.bnode b) owlAllDisjointClasses)) := do
  let h ← first xs (.bnode b) owlMembers
  let ⟨cs,ts⟩ ← values a.CE xs h
  if arity : 2 ≤ cs.length then
    return ⟨.disjointClasses [] cs,⟨.bnode b,owlMembers,h⟩ :: ts.val,by
      rw [members_graph]
      exact .disjointClasses b ts.property arity⟩
  else none

private def disjointProperties (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (PatternMatch (Compound a) (typeTriple (.bnode b) owlAllDisjointProperties)) := do
  let h ← first xs (.bnode b) owlMembers
  let ⟨ys,ts⟩ ← subjects xs h
  let side : List Triple := ⟨.bnode b,owlMembers,h⟩ :: ts.val
  if let some ps := assign a.OPE ys then
    if arity : 2 ≤ ps.val.length then
      return ⟨.disjointObjectProperties [] ps.val,side,by
        simp only [side, members_graph]
        exact .disjointObjectProperties b ⟨ys,ts.property,ps.property⟩ arity⟩
  let ds ← assign a.DPE ys
  if arity : 2 ≤ ds.val.length then
    return ⟨.disjointDataProperties [] ds.val,side,by
      simp only [side, members_graph]
      exact .disjointDataProperties b ⟨ys,ts.property,ds.property⟩ arity⟩
  else none

private def different (a : Assignments) (xs : List Triple) (b : BNodeId) (p : WfIri)
    (spell : p = owlMembers ∨ p = owlDistinctMembers) :
    Option (PatternMatch (Compound a) (typeTriple (.bnode b) owlAllDifferent)) := do
  let h ← first xs (.bnode b) p
  let ⟨ys,ts⟩ ← subjects xs h
  if arity : 2 ≤ ys.length then
    return ⟨.differentIndividuals [] (ys.map ANN.individual),⟨.bnode b,p,h⟩ :: ts.val,by
      rw [members_graph]
      exact .differentIndividuals b ys spell ts.property arity⟩
  else none

private def negative (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (PatternMatch (Compound a) (typeTriple (.bnode b) owlNegativePropertyAssertion)) := do
  let w ← subject xs (.bnode b) owlSourceIndividual
  let y ← subject xs (.bnode b) owlAssertionProperty
  match hp : a.OPE y with
  | some p =>
    let z ← subject xs (.bnode b) owlTargetIndividual
    return ⟨.negativeObjectPropertyAssertion [] p (ANN.individual w) (ANN.individual z),
      negativeTriples b w y owlTargetIndividual z.toTerm,by
        rw [negative_graph]
        exact .negativeObject b w z hp⟩
  | none =>
    match hd : a.DPE y with
    | some d =>
      let .literal l ← first xs (.bnode b) owlTargetValue | none
      if plain : l.val.direction = none then
        return ⟨.negativeDataPropertyAssertion [] d (ANN.individual w) l,
          negativeTriples b w y owlTargetValue (.literal l),by
            rw [negative_graph]
            exact .negativeData b w l hd plain⟩
      else none
    | none => none

private def carrierBody (a : Assignments) (xs : List Triple) (b : BNodeId) (k : WfIri) :
    Option (PatternMatch (Compound a) (typeTriple (.bnode b) k)) :=
  if eq : k = owlAllDisjointClasses then eq.symm ▸ disjointClasses a xs b
  else if eq : k = owlAllDisjointProperties then eq.symm ▸ disjointProperties a xs b
  else if eq : k = owlAllDifferent then
    eq.symm ▸ (different a xs b owlMembers (.inl rfl) <|>
      different a xs b owlDistinctMembers (.inr rfl))
  else if eq : k = owlNegativePropertyAssertion then eq.symm ▸ negative a xs b
  else none

/-- Table 16, the ten multi-triple or sequence rows. -/
def compound (a : Assignments) (xs : List Triple) (t : Triple) :
    Option (Σ body : Axiom, {ts : List Triple // Compound a ⟨t,body⟩ (.ofList ts)}) :=
  match t with
  | ⟨x,p,h⟩ =>
    if eq : p = owlPropertyChainAxiom then eq.symm ▸ chain a xs x h
    else if eq : p = owlHasKey then eq.symm ▸ key a xs x h
    else
      match x with
      | .iri i => if eq : p = owlDisjointUnionOf then eq.symm ▸ disjointUnion a xs i h else none
      | .bnode b =>
        match h with
        | .iri k => if eq : p = rdfType then eq.symm ▸ carrierBody a xs b k else none
        | _ => none

private def complement (a : Assignments) (x : WfIri) (y : Subject) :
    Option (PatternMatch (Legacy a) ⟨.iri x,owlComplementOf,y.toTerm⟩) :=
  match hx : a.CE (.iri x), hy : a.CE y with
  | some c, some d =>
    some ⟨.equivalentClasses [] [c,.complement d],[],by
      rw [empty_graph]
      exact .complement hx hy⟩
  | _, _ => none

private def booleanClass (a : Assignments) (xs : List Triple) (x p : WfIri) (h : Term)
    (op : p = owlUnionOf ∨ p = owlIntersectionOf) :
    Option (PatternMatch (Legacy a) ⟨.iri x,p,h⟩) := do
  match hx : a.CE (.iri x) with
  | none => none
  | some c =>
    if hn : h = .iri rdfNil then
      return ⟨.equivalentClasses [] [c,.cls (if p = owlUnionOf then owlNothing else owlThing)],
        [],by
          rw [empty_graph, hn]
          split
          next hp => subst p; exact .unionEmpty hx
          next hp => rw [op.resolve_left hp]; exact .intersectionEmpty hx⟩
    let ⟨ds,ts⟩ ← values a.CE xs h
    match ds, ts with
    | [], _ => none
    | [d], ts => return ⟨.equivalentClasses [] [c,d],ts.val,by
        rcases op with rfl | rfl
        · exact .unionSingle hx ts.property
        · exact .intersectionSingle hx ts.property⟩
    | d :: e :: rest, ts =>
      if hp : p = owlUnionOf then
        return ⟨.equivalentClasses [] [c,.union (d :: e :: rest)],ts.val,by
          rw [hp]
          exact .union hx ts.property (by simp)⟩
      else
        return ⟨.equivalentClasses [] [c,.intersection (d :: e :: rest)],ts.val,by
          rw [op.resolve_left hp]
          exact .intersection hx ts.property (by simp)⟩

private def enumeration (a : Assignments) (xs : List Triple) (x : WfIri) (h : Term) :
    Option (PatternMatch (Legacy a) ⟨.iri x,owlOneOf,h⟩) := do
  match hx : a.CE (.iri x) with
  | none => none
  | some c =>
    if hn : h = .iri rdfNil then
      return ⟨.equivalentClasses [] [c,.cls owlNothing],[],by
        rw [empty_graph, hn]
        exact .oneOfEmpty hx⟩
    let ⟨ys,ts⟩ ← iris xs h
    if arity : 1 ≤ ys.length then
      return ⟨.equivalentClasses [] [c,.oneOf (ys.map Individual.named)],ts.val,
        .oneOf ys hx ts.property arity⟩
    else none

/-- Table 18 applies only to named subjects. Empty and singleton
lists have distinct productions for union, intersection and oneOf. -/
def legacy (a : Assignments) (xs : List Triple) (t : Triple) :
    Option (Σ body : Axiom, {ts : List Triple // Legacy a ⟨t,body⟩ (.ofList ts)}) :=
  match t with
  | ⟨.iri x,p,h⟩ =>
    if op : p = owlUnionOf ∨ p = owlIntersectionOf then booleanClass a xs x p h op
    else if eq : p = owlOneOf then eq.symm ▸ enumeration a xs x h
    else if eq : p = owlComplementOf then
      match h with
      | .iri y => eq.symm ▸ complement a x (.iri y)
      | .bnode b => eq.symm ▸ complement a x (.bnode b)
      | _ => none
    else none
  | _ => none

#print axioms compound_full

end L4Factoidal.OWL.Mapping.Match
