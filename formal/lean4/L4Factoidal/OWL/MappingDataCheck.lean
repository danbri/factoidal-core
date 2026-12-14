/-
Proof-producing matches for OWL 2 Mapping to RDF Graphs §3.2.4,
Tables 12 and 14. The proof records the exact consumed triples.
Graph inclusion, assignment checks, cross-list interference and
exhaustion are obligations of the surrounding parsing step.
-/
import L4Factoidal.OWL.MappingMatch
import L4Factoidal.OWL.MappingSequenceCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct

private def dataTriples (b : BNodeId) (ty p : WfIri) (o : Term) : List Triple :=
  [typeTriple (.bnode b) ty, ⟨.bnode b, p, o⟩]

private theorem dataTriples_eq (b : BNodeId) (ty p : WfIri) (o : Term) :
    GraphDen.ofList (dataTriples b ty p o) = dataEdges b ty p o :=
  GraphDen.ext fun _ => by simp [dataTriples, dataEdges]

private def listRange {xs : List Triple} {a : Assignments} {b : BNodeId} {ty p : WfIri}
    {h : Term} {side : List Triple} {d : DataRange}
    (ok : DataRule a b d (dataEdges b ty p h ∪ .ofList side) (.ofList xs)) : DataMatch a b xs :=
  ⟨d, dataTriples b ty p h ++ side, by rw [GraphDen.ofList_append, dataTriples_eq]; exact ok⟩

private theorem zip_dr {a : Assignments} {ys : List Subject} {ds : List DataRange}
    (ok : ys.map a.DR = ds.map some) :
    (ys.zip ds).map Prod.fst = ys ∧ ∀ y ∈ ys.zip ds, a.DR y.1 = some y.2 := by
  induction ys generalizing ds with
  | nil => simp
  | cons y ys ih =>
    cases ds with
    | nil => simp at ok
    | cons d ds =>
      obtain ⟨known, rest⟩ := List.cons.inj ok
      obtain ⟨eq, all⟩ := ih rest
      simp [eq, known]
      exact fun y d => all (y, d)

private def junction (a : Assignments) (xs : List Triple) (b : BNodeId)
    (intersect : Bool) : Option (DataMatch a b xs) := do
  let h ← first xs (.bnode b) (if intersect then owlIntersectionOf else owlUnionOf)
  let ⟨ys, side⟩ ← subjects xs h
  let ds ← assign a.DR ys
  let pairs := ys.zip ds.val
  if arity : 2 ≤ pairs.length then
    have zip := zip_dr (a := a) ds.property
    have seq : Sequence h (pairs.map fun y => y.1.toTerm) (.ofList side.val) := by
      have eq : pairs.map Prod.fst = ys := zip.1
      change Sequence h (pairs.map (Subject.toTerm ∘ Prod.fst)) _
      rw [← List.map_map, eq]
      exact side.property
    if intersect then
      return listRange (.intersection seq arity zip.2)
    else
      return listRange (.union seq arity zip.2)
  else none

private def dataComplement (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (DataMatch a b xs) := do
  let y ← subject xs (.bnode b) owlDatatypeComplementOf
  match e : a.DR y with
  | none => none
  | some d =>
    return ⟨.complement d, dataTriples b rdfsDatatype owlDatatypeComplementOf y.toTerm,
      by rw [dataTriples_eq]; exact .complement e⟩

private def dataOneOf (a : Assignments) (xs : List Triple) (b : BNodeId)
    (legacy : Bool) : Option (DataMatch a b xs) := do
  let h ← first xs (.bnode b) owlOneOf
  let ⟨ls, side⟩ ← literals xs h
  if arity : 1 ≤ ls.length then
    if legacy then return listRange (.legacyOneOf side.property arity)
    else return listRange (.oneOf side.property arity)
  else if legacy then
    have empty : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    have seq : Sequence h [] (.ofList side.val) := by simpa [empty] using side.property
    return listRange (.legacyEmpty seq)
  else none

private abbrev Facet := BNodeId × WfIri × WfLiteral

private def facetTriple (f : Facet) : Triple := ⟨.bnode f.1, f.2.1, .literal f.2.2⟩

private theorem facetTriples_eq (fs : List Facet) :
    GraphDen.ofList (fs.map facetTriple) = facetEdges fs := by
  apply GraphDen.ext
  intro t
  rw [GraphDen.mem_ofList, List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private def asFacet : Triple → Option Facet
  | ⟨.bnode z, p, .literal l⟩ => some (z, p, l)
  | _ => none

/-- Prefer a distinct edge for each repeated position. The coverage
check below declines competing edges in excess of the positions.
Facet admissibility in a datatype map is a separate question. -/
private def facets (edges : List Facet) : List Subject → Option (List Facet)
  | [] => some []
  | .iri _ :: _ => none
  | .bnode z :: ys => do
    let fs ← facets edges ys
    let candidates := edges.filter (fun f => f.1 == z)
    let f ← (candidates.find? fun f => !fs.contains f) <|> candidates.head?
    return f :: fs

private theorem maximal {xs : List Triple} {fs : List Facet} {fixed : GraphDen}
    (all : ∀ f ∈ xs.filterMap asFacet, f.1 ∈ fs.map Prod.fst → f ∈ fs) :
    MaximalFacets (.ofList xs) fixed fs := by
  intro gs same _ sub
  rintro t (mem | ⟨f, hf, rfl⟩)
  · exact .inl mem
  · have edge : facetTriple f ∈ xs := sub (.inr ⟨f, hf, rfl⟩)
    have found : f ∈ xs.filterMap asFacet :=
      List.mem_filterMap.mpr ⟨facetTriple f, edge, rfl⟩
    exact .inr ⟨f, all f found (by rw [← same]; exact List.mem_map_of_mem hf), rfl⟩

private def restricted (a : Assignments) (xs : List Triple) (b : BNodeId) :
    Option (DataMatch a b xs) := do
  let .iri y ← first xs (.bnode b) owlOnDatatype | none
  match e : a.DR (.iri y) with
  | some (.datatype dt) =>
    let h ← first xs (.bnode b) owlWithRestrictions
    let ⟨ys, side⟩ ← subjects xs h
    let edges := xs.filterMap asFacet
    let fs ← facets edges ys
    if ok : fs.map (fun f => Term.bnode f.1) = ys.map Subject.toTerm ∧
        ∀ f ∈ edges, f.1 ∈ fs.map Prod.fst → f ∈ fs then
      let root := dataTriples b rdfsDatatype owlOnDatatype (.iri y)
      let link : Triple := ⟨.bnode b, owlWithRestrictions, h⟩
      let matched := root ++ [link] ++ side.val ++ fs.map facetTriple
      return ⟨.restriction dt (fs.map Prod.snd), matched, by
        simp only [matched, root, GraphDen.ofList_append, dataTriples_eq, ofList_one, facetTriples_eq]
        exact DataRule.restriction (fs := fs) e
          (by rw [ok.1]; exact side.property) (maximal ok.2)⟩
    else none
  | _ => none

/-- Table 14 allows an empty enumeration on owl:DataRange.
On rdfs:Datatype the Table 12 enumeration must be nonempty. -/
def dataRange (a : Assignments) (xs : List Triple) (b : BNodeId) : Option (DataMatch a b xs) :=
  if xs.contains (typeTriple (.bnode b) rdfsDatatype) then
    dataComplement a xs b <|> restricted a xs b <|> dataOneOf a xs b false <|>
      junction a xs b true <|> junction a xs b false
  else if xs.contains (typeTriple (.bnode b) owlDataRange) then
    dataOneOf a xs b true
  else none

#print axioms dataRange

end L4Factoidal.OWL.Mapping.Match
