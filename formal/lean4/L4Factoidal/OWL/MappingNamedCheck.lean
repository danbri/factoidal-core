/-
Sound, incomplete OWL 2 RDF mapping client. After Tables 4–10,
only IRI subjects and single-triple Table 16 matches are accepted.
A successful read gives a derivation of Mapping.Maps on the input
graph, without a call to the general candidate reader or a premise
about how it parsed a class expression. No byte parser is certified.
-/
import L4Factoidal.OWL.MappingNamed
import L4Factoidal.OWL.MappingPrepareCheck
import L4Factoidal.OWL.MappingAnnotationAssertions
import L4Factoidal.OWL.MappingBinaryCheck
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.Mapping.NamedCheck
open L4Factoidal.RDF Struct Struct.Structural

def named (t : Triple) : Bool :=
  match t.s with
  | .iri _ => true
  | .bnode _ => false

private theorem named_iff (xs : List Triple) :
    xs.all named = true ↔ NamedSubjects (.ofList xs) := by
  have eq (t : Triple) : named t = true ↔ ∃ i, t.s = .iri i := by
    cases h : t.s <;> simp [named,h]
  simp only [NamedSubjects, List.all_eq_true, eq, GraphDen.mem_ofList]

private theorem nil : GraphDen.ofList [] = ∅ := by
  apply GraphDen.ext
  intro t
  simp

private theorem remove_head {t : Triple} {ts : List Triple} (fresh : t ∉ ts) :
    remove (.ofList (t :: ts)) {t} = .ofList ts := by
  apply GraphDen.ext
  intro u
  change (u ∈ t :: ts ∧ u ≠ t) ↔ u ∈ ts
  simp only [List.mem_cons]
  grind

private theorem parse_rows {ts : List Triple} {a : Assignments} {bs : List Axiom}
    (ann : ANN.Store) (ok : NamedSubjects (.ofList ts)) (unique : ts.Nodup)
    (rows : ts.mapM (Axioms.binary a) = some bs) :
    Axioms.Run a ann (.ofList ts) (images axiomId bs) ∅ := by
  induction ts generalizing bs with
  | nil =>
    simp at rows
    subst bs
    have none : images axiomId [] = fun _ => False := by
      funext y
      simp [images, image, members]
    rw [nil, none]
    exact .done fun _ h => h.removes.1
  | cons t ts ih =>
    rw [List.mapM_cons] at rows
    obtain ⟨b,hb,tail⟩ := Option.bind_eq_some_iff.mp rows
    obtain ⟨ys,hy,e⟩ := Option.bind_eq_some_iff.mp tail
    change some (b :: ys) = some bs at e
    cases e
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
    have namedTail : NamedSubjects (.ofList ts) :=
      fun u h => ok u (List.mem_cons_of_mem _ h)
    have eq : images axiomId (b :: ys) = Axioms.insertId (axiomId b) (images axiomId ys) := by
      funext y
      simp [images,image,members,Axioms.insertId,or_and_right,exists_or,eq_comm]
    rw [eq]
    exact ok.prepend (List.mem_cons_self ..) (Axioms.binary_sound hb) (remove_head fresh)
      (ih namedTail uniq hy)

private theorem same (xs : List Triple) : GraphDen.ofList xs.eraseDups = .ofList xs :=
  GraphDen.ofList_eq_iff.mpr fun _ => List.mem_eraseDups

def assemble (p : Preparation) (bs : List Axiom) : Ontology where
  iri := p.header.header.iri
  versionIri := p.header.version
  imports := p.header.imports
  annotations := p.result.onNode p.header.node
  axioms := bs ++ p.result.assertions p.original

def finish (p : Preparation) (imp : List (EntityKind × WfIri)) : Option Ontology :=
  let ts := p.result.rest
  if ts.all named then
    (ts.eraseDups.mapM (Axioms.binary (initialMaps p.original imp))).map (assemble p)
  else none

theorem finish_sound {g : List Triple} {p : Preparation} {imp : List (EntityKind × WfIri)}
    {o : Ontology} (input : Input (.ofList g)) (prep : prepare g imp = some p)
    (out : finish p imp = some o) :
    Parses (.ofList g) (ofDeclarations imp) (o.denote axiomId annotationId) := by
  unfold finish at out
  dsimp only at out
  split at out
  · rename_i ok
    obtain ⟨bs,rows,rfl⟩ := Option.map_eq_some_iff.mp out
    have namedRest := (named_iff _).mp ok
    have run := parse_rows p.result.den.ann (by rw [same]; exact namedRest)
      (eraseDups_nodup _) rows
    obtain ⟨res,ready⟩ := prepare_sound prep
    rw [same, initialMaps_eq, res] at run
    let d : Derivation (.ofList g) (ofDeclarations imp) :=
      ⟨p.header.header, p.result.den, _, p.result.den.graph, ∅, images axiomId bs, _,
        input, ready, namedRest.separate,
        .done ready.assignments (namedRest.exhausted _), run, .done⟩
    refine ⟨d, ?_⟩
    have axs : (fun y => images axiomId bs y ∨ ANN.Assertion (.ofList p.original)
          p.result.den y ∨ False) = images axiomId (bs ++ p.result.assertions p.original) := by
      funext y
      rw [← ANN.Rows.assertions_iff]
      simp only [images,image,members,List.mem_append,or_and_right,exists_or,or_false]
    rw [res] at axs
    exact congrArg (fun ys => OntologyDen.mk p.header.header.iri p.header.version
      p.header.header.imports (images annotationId (p.result.onNode p.header.node)) ys) axs
  · contradiction

/-- Reject any imports and syntax outside the RDF term fragment. -/
def standalone (g : List Triple) : Bool :=
  g.all fun t => t.p != owlImports && (ANN.value t.o).isSome

theorem standalone_input {g : List Triple} (ok : standalone g = true) :
    Input (.ofList g) := by
  intro t mem
  have v := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t mem)).2
  cases e : t.o <;> simp [e, ANN.value, Spec11.Term11] at v ⊢
  exact v

theorem standalone_maps {g : List Triple} {o : StructuralOntology} (ok : standalone g = true)
    (fetch : WfIri → Option GraphDen) (parsed : Parses (.ofList g) (ofDeclarations []) o) :
    Maps fetch (.ofList g) (ofDeclarations []) o := by
  have no : ∀ x i, (⟨x, owlImports, .iri i⟩ : Triple) ∉ GraphDen.ofList g := by
    intro x i mem
    exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).1) rfl
  rw [Maps.no_imports no]
  exact parsed

def read (g : List Triple) : Option Ontology :=
  if standalone g then (prepare g []).bind (finish · []) else none

theorem read_sound {g : List Triple} {o : Ontology} (h : read g = some o)
    (fetch : WfIri → Option GraphDen) :
    Maps fetch (.ofList g) (ofDeclarations []) (o.denote axiomId annotationId) := by
  unfold read at h
  split at h
  · rename_i ok
    obtain ⟨p,prepared,done⟩ := Option.bind_eq_some_iff.mp h
    apply standalone_maps ok fetch
    exact finish_sound (standalone_input ok) prepared done
  · contradiction

#print axioms finish_sound
#print axioms read_sound

end L4Factoidal.OWL.Mapping.NamedCheck
