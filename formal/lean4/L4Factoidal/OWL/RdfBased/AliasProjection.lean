/-
OWL 2 RDF-Based Semantics (2012), §2.1. RDF Concepts (2004), §6.5.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-Graph-Literal

Recover an RDF 2004 graph from an already parsed list of triples.
Shared xsd:string terms lose the distinction between a bare plain
literal and an explicitly typed string. The supported test requires a
unique reading. The compatible test allows all readings. Both reject
direction markers and triple terms. A datatype's lexical space does
not enter the projection, since RDF allows ill-typed literals.
-/
import L4Factoidal.OWL.RdfBased.AliasInput

namespace L4Factoidal.OWL.RdfBased.AliasProjection
open L4Factoidal.RDF Spec2004 AliasInput

/-- RFC 3066 §2.1 subtag shape. This does not check registration.
Canonical lower case is already required by WfLiteral. -/
def language (tag : String) : Bool :=
  let part (cs : List Char) := decide (1 ≤ cs.length ∧ cs.length ≤ 8)
  match tag.toList.splitOn '-' with
  | [] => false
  | first :: rest => part first && first.all Char.isAlpha &&
      rest.all (fun cs => part cs && cs.all Char.isAlphanum)

private def object : Term → Bool
  | .iri u => input u
  | .bnode _ => true
  | .literal l => l.val.direction.isNone && input l.val.datatype && l.val.langTag.all language
  | .tripleTerm .. => false

private def accepts (t : Triple) : Bool :=
  input t.p && (match t.s with | .iri u => input u | .bnode _ => true) && object t.o

/-- Require a reading, allowing several 2004 statements to project
to the same triple. Evidence using this guard must handle every reading. -/
def compatible (ys : List Triple) : Bool := ys.all accepts

private def distinct : Term → Bool
  | .literal l => l.val.datatype != xsdString
  | _ => true

/-- Restrict to presentations whose reading is unique. -/
def supported (ys : List Triple) : Bool := ys.all fun t => accepts t && distinct t.o

theorem supported_compatible {ys : List Triple} (h : supported ys = true) :
    compatible ys = true :=
  List.all_eq_true.mpr fun t mem => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t mem)).1

theorem compatible_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    compatible xs = compatible ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatible,List.all_eq_true,same]

theorem supported_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    supported xs = supported ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [supported,List.all_eq_true,same]

private theorem preimage {o : Term} (ok : object o = true) :
    ∃ a : Object, ∃ h : a.Projectable, a.project h = o := by
  cases o with
  | iri u => exact ⟨.iri u,True.intro,rfl⟩
  | bnode b => exact ⟨.bnode b,True.intro,rfl⟩
  | tripleTerm => contradiction
  | literal l =>
    obtain ⟨⟨s,d,tag,dir⟩,wf⟩ := l
    cases dir with
    | some _ => contradiction
    | none =>
      cases tag with
      | none =>
        exact ⟨.typed ⟨s,d⟩,by simpa [Object.Projectable,literalWf] using wf,rfl⟩
      | some t =>
        simp only [literalWf,Bool.and_eq_true,beq_iff_eq] at wf
        obtain ⟨rfl,canonical⟩ := wf
        exact ⟨.plain ⟨s,some t⟩,canonical,rfl⟩

/-- Every triple has an exact preimage, including the same blank
nodes in subject and object position. The witness contains every
projectable statement mapping to a triple in the presentation. -/
theorem exists_compatible {ys : List Triple} (h : compatible ys = true) :
    ∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList ys := by
  let g : Graph2004 := fun t => ∃ ok : t.o.Projectable, t.project ok ∈ ys
  have pg : g.Projectable := fun _ mem => mem.choose
  refine ⟨g,pg,?_⟩
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff,GraphDen.mem_ofList]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact hs.choose_spec
  · intro mem
    have ok := List.all_eq_true.mp h t mem
    obtain ⟨s,p,o⟩ := t
    obtain ⟨a,ha,rfl⟩ := preimage (o := o) (Bool.and_eq_true_iff.mp ok).2
    exact ⟨⟨s,p,a⟩,⟨ha,mem⟩,rfl⟩

variable {ys : List Triple} {g : Graph2004} {pg : g.Projectable}

theorem exists_project (h : supported ys = true) :
    ∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList ys :=
  exists_compatible (supported_compatible h)

private theorem projected (eq : g.project pg = .ofList ys)
    {t : Statement} (ht : g t) : t.project (pg t ht) ∈ ys := by
  rw [← GraphDen.mem_ofList,← eq]
  exact Graph2004.mem_project_iff.mpr ⟨t,ht,rfl⟩

theorem unambiguous (h : supported ys = true) (eq : g.project pg = .ofList ys) :
    g.Unambiguous := by
  rintro ⟨s,p,o⟩ ht
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (projected eq ht))).2
  cases o with
  | typed l => exact bne_iff_ne.mp ok
  | _ => trivial

theorem unique_project (h : supported ys = true) (eq : g.project pg = .ofList ys)
    {g' : Graph2004} {pg' : g'.Projectable} (eq' : g'.project pg' = .ofList ys) : g = g' :=
  Graph2004.project_injective pg pg' (unambiguous h eq) (unambiguous h eq') (eq.trans eq'.symm)

/-- Every reading satisfies the syntax conditions when the IRI recogniser
and the language guard imply the corresponding external predicates. -/
theorem valid_compatible {σ : Syntax}
    (syntaxOk : ∀ u : WfIri, isAbsoluteIri u.val = true → σ.absolute u)
    (tagOk : ∀ t, language t = true → σ.languageTag t)
    (h : compatible ys = true) (eq : g.project pg = .ofList ys) : g.Valid σ := by
  have ref (u : WfIri) (ok : input u = true) : σ.Reference u := by
    simp only [input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.2,syntaxOk u ok.1⟩
  let v : Vocabulary := ⟨σ.Reference,fun a => a.Valid σ,fun l => l.Valid σ⟩
  have hv : v.Valid σ := ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩
  apply hv.graph
  rintro ⟨s,p,o⟩ ht
  have ok := List.all_eq_true.mp h _ (projected eq ht)
  have proj := pg _ ht
  simp only [accepts,Statement.project,Bool.and_eq_true] at ok
  obtain ⟨⟨pred,sub⟩,obj⟩ := ok
  refine ⟨?_,ref _ pred,?_⟩
  · cases s with
    | iri => exact ref _ sub
    | bnode => trivial
  · cases o with
    | iri => exact ref _ obj
    | bnode => trivial
    | typed l =>
      simp only [Object.project,object,Bool.and_eq_true] at obj
      exact ref _ obj.1.2
    | plain l =>
      obtain ⟨a,_ | t⟩ := l
      · intro tag mem
        cases mem
      · intro tag mem
        cases mem
        exact ⟨tagOk _ (Bool.and_eq_true_iff.mp obj).2,proj⟩

theorem valid_project {σ : Syntax}
    (syntaxOk : ∀ u : WfIri, isAbsoluteIri u.val = true → σ.absolute u)
    (tagOk : ∀ t, language t = true → σ.languageTag t)
    (h : supported ys = true) (eq : g.project pg = .ofList ys) : g.Valid σ :=
  valid_compatible syntaxOk tagOk (supported_compatible h) eq

#print axioms compatible_congr
#print axioms exists_compatible
#print axioms valid_compatible
#print axioms supported_compatible
#print axioms supported_congr
#print axioms exists_project
#print axioms unambiguous
#print axioms unique_project
#print axioms valid_project

end L4Factoidal.OWL.RdfBased.AliasProjection
