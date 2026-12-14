import L4Factoidal.OWL.MappingFamily

/-! CP 2–3. The root imports B, B imports C, and C imports B.
A fourth document D is available but unreachable from the root.
Each document introduces its own property by Table 6. -/
namespace L4Factoidal.OWL.Mapping.FamilyTests
open L4Factoidal.RDF Struct Struct.Structural Struct.Imports

private inductive Doc where
  | root | b | c | d

private def name : Doc → WfIri
  | .root => ⟨"urn:doc:A",rfl⟩
  | .b => ⟨"urn:doc:B",rfl⟩
  | .c => ⟨"urn:doc:C",rfl⟩
  | .d => ⟨"urn:doc:D",rfl⟩

private def prop : Doc → WfIri
  | .root => ⟨"urn:prop:A",rfl⟩
  | .b => ⟨"urn:prop:B",rfl⟩
  | .c => ⟨"urn:prop:C",rfl⟩
  | .d => ⟨"urn:prop:D",rfl⟩

private def target : Doc → Doc
  | .b => .c
  | _ => .b

private def graph (o : Doc) : GraphDen :=
  .ofList [typeTriple (.iri (name o)) owlOntology,
    ⟨.iri (name o),owlImports,.iri (name (target o))⟩,
    typeTriple (.iri (prop o)) owlTransitiveProperty]

private def family : Index Doc where
  resolve i := if i = name .root then some .root else if i = name .b then some .b
    else if i = name .c then some .c else if i = name .d then some .d else none
  raw := graph
  expanded := graph
  header o := ⟨.iri (name o),none,fun i => i = name (target o)⟩

private theorem resolves (o : Doc) : family.resolve (name o) = some o := by
  cases o <;> rfl

private theorem direct (o : Doc) : family.imports o (target o) :=
  ⟨o,.self,name (target o),rfl,resolves _⟩

private theorem chain : family.imports .root .c := (direct .root).trans (direct .b)
private theorem cycle : family.imports .b .b := (direct .b).trans (direct .c)

example : Closure family.edge .root .c := chain.path
example : Closure family.edge .b .b := cycle.path

private theorem localProp (o : Doc) : Decl (family.body o) .objectProperty (prop o) := by
  refine .inl ⟨typeTriple (.iri (prop o)) owlTransitiveProperty,
    ⟨⟨?_,?_⟩,?_⟩,.inr (.inr ⟨⟨⟨trivial,rfl⟩,by simp [typeTriple]⟩,rfl⟩)⟩
  · change _ ∈ graph o
    simp [graph]
  · intro h
    have eq : prop o = name o := Subject.iri.inj h.1
    cases o <;> contradiction
  · rintro ⟨_,h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;>
      exact absurd h (by change Term.iri owlTransitiveProperty ≠ _; decide)

example : family.imported .root .objectProperty (prop .c) := ⟨.c,chain,localProp .c⟩
example : family.imported .b .objectProperty (prop .b) := ⟨.b,cycle,localProp .b⟩
example : AllDecl (family.body .root) (family.imported .root) .objectProperty (prop .root) :=
  (family.allDecl_iff ..).mpr (.inl ⟨.root,.self,localProp .root⟩)

-- The only subjects surviving header removal are local property IRIs.
private theorem subject_of_mem {o : Doc} {t : Triple} (h : t ∈ family.body o) :
    t.s = .iri (prop o) := by
  obtain ⟨u,⟨⟨mem,keep⟩,_⟩,rep⟩ := h
  have eq : t.s = u.s := by
    rcases rep with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  rw [eq]
  change u ∈ graph o at mem
  simp only [graph,GraphDen.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact False.elim (keep ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  · exact False.elim (keep ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)
  · rfl

private theorem onlyBC {o : Doc} {i : WfIri} (h : family.imported o .objectProperty i) :
    i = prop .b ∨ i = prop .c := by
  obtain ⟨p,⟨q,_,x,hx,eq⟩,decl⟩ := h
  change x = name (target q) at hx
  rw [hx,resolves] at eq
  cases Option.some.inj eq
  rcases decl with mem | ⟨b,reif⟩
  · have same : i = prop (target q) := Subject.iri.inj (subject_of_mem mem)
    cases q <;> simp [same,target]
  · have bad := subject_of_mem ((reifies_iff ..).mp reif).1
    contradiction

example : ¬ family.imported .root .objectProperty (prop .d) :=
  fun h => absurd (onlyBC h) (by decide)
example : ¬ family.imported .b .objectProperty (prop .root) :=
  fun h => absurd (onlyBC h) (by decide)
example : ¬ family.imported .root .objectProperty (prop .root) :=
  fun h => absurd (onlyBC h) (by decide)

-- A missing resolution at depth two is still an outstanding request.
private def missing : Index Doc :=
  { family with resolve := fun i => if i = name .c then none else family.resolve i }

example (fetch : WfIri → Option GraphDen) : ¬ missing.Analyzed fetch (name .root) .root := by
  intro ok
  have ab : missing.edge .root .b := ⟨name .b,rfl,rfl⟩
  obtain ⟨p,res,_⟩ := ok.resolved (name .c) (.inr ⟨.b,.step .self ab,rfl⟩)
  change none = some p at res
  contradiction

-- An available graph cannot become an import without a request.
example : ¬ family.requested (name .root) .root (name .d) := by
  rintro (eq | ⟨o,_,eq⟩)
  · contradiction
  · change name .d = name (target o) at eq
    cases o <;> contradiction

-- Resolving an identifier is insufficient if retrieval failed.
example (fetch : WfIri → Option GraphDen) (miss : fetch (name .c) = none)
    (doc : Doc → StructuralOntology) : ¬ family.Populated fetch (name .root) .root doc := by
  intro ok
  obtain ⟨_,_,retrieved,_⟩ := ok.requires (direct .root).path (i := name .c) (by
    rw [(ok.header (direct .root).path).2.2]
    rfl)
  rw [miss] at retrieved
  contradiction

end L4Factoidal.OWL.Mapping.FamilyTests
