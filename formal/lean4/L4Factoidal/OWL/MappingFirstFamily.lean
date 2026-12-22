/-
OWL 2 Mapping to RDF Graphs (2012), §3.1.1 and Table 5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Two sufficient conditions on raw RDF retrievals for the Table 5
readings to agree throughout canonical parsing (CP 1–5).
-/
import L4Factoidal.OWL.MappingFirstReading
import L4Factoidal.OWL.MappingListHeader

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports
open RedundantListTypes (clean mem_clean)

variable {g expanded : GraphDen} {fetch : WfIri → Option GraphDen}

def NoListType (g : GraphDen) : Prop :=
  ∀ s, (⟨s,rdfType,.iri rdfList⟩ : Triple) ∉ g

theorem NoListType.fixed (absent : NoListType g) : clean g = g := by
  apply GraphDen.ext
  rintro ⟨s,p,o⟩
  refine ⟨fun h => RedundantListTypes.subset _ h, fun h => mem_clean.mpr ⟨h,?_⟩⟩
  rintro ⟨rfl,rfl,_⟩
  exact absent s h

/-- A fresh copy maps blank nodes to blank nodes. It cannot create
a new occurrence of the IRI rdf:List in object position. -/
theorem NoListType.fresh {base copy : GraphDen} (absent : NoListType g)
    (copyOf : Include.FreshCopy base g copy) : NoListType copy := by
  intro s hit
  obtain ⟨f,_,_,back⟩ := copyOf.rename
  obtain ⟨⟨u,p,o⟩,mem,hp,_,ho⟩ := back _ hit
  change p = rdfType at hp
  subst p
  cases o <;> simp [TermInst] at ho
  subst_vars
  exact absent u mem

/-- Includes may be nested. Every incoming copy is covered by the
same hypothesis about successful retrievals. -/
theorem NoListType.run {seen : Include.Seen}
    (absent : NoListType g) (all : ∀ i d, fetch i = some d → NoListType d)
    (steps : Include.Run fetch g seen expanded) : NoListType expanded := by
  induction steps with
  | done => exact absent
  | step _ _ action _ ih =>
    apply ih
    cases action with
    | unresolved | imported => exact absent
    | merged found _ fresh =>
      intro s hit
      exact hit.1.elim (absent s) (((all _ _ found).fresh fresh) s)

/-- The alternatives apply to the family as a whole. When merging is
possible, separate documents can supply different edges of one cell
with a shared IRI as subject. Checking each document for complete cells
alone would miss these cases. -/
def FamilySame (fetch : WfIri → Option GraphDen) : Prop :=
  (∀ i g, fetch i = some g → clean g = g ∧ ¬ Include.Headerless g) ∨
  (∀ i g, fetch i = some g → NoListType g)

theorem FamilySame.fixed (same : FamilySame fetch) {i : WfIri}
    (found : fetch i = some g) (inc : Includes fetch g expanded) :
    clean expanded = expanded := by
  rcases same with keep | absent
  · rw [Include.Run.unchanged inc (fun _ _ _ _ h => (keep _ _ h).2)]
    exact (keep _ _ found).1
  · exact ((absent _ _ found).run absent inc).fixed

theorem same_of_clean (fixed : clean g = g) (h : Header) : Same (h.residual g) := by
  apply (same_iff _).mpr
  rw [anyObject_eq,← clean_residual,fixed]
  rfl

variable {Id : Type} {F : Index Id} {start : WfIri} {root : Id}
  {doc : Id → StructuralOntology}

/-- The start IRI witnesses retrieval of the root, even when there
are no import edges. Other documents have an incoming resolved edge. -/
private theorem retrieved (index : F.Analyzed fetch start root)
    {x : Id} (path : Closure F.edge root x) : ∃ i, fetch i = some (F.raw x) := by
  have request : ∃ i, F.requested start root i ∧ F.resolve i = some x := by
    cases path with
    | self => exact ⟨start,.inl rfl,index.entry⟩
    | step pre edge =>
      obtain ⟨i,used,resolved⟩ := edge
      exact ⟨i,.inr ⟨_,pre,used⟩,resolved⟩
  obtain ⟨i,req,res⟩ := request
  obtain ⟨p,other,found⟩ := index.resolved i req
  cases Option.some.inj (other.symm.trans res)
  exact ⟨i,found⟩

theorem FamilySame.residual (same : FamilySame fetch) (index : F.Analyzed fetch start root)
    (x : Id) (path : Closure F.edge root x) :
    Same ((F.header x).residual (F.expanded x)) := by
  obtain ⟨i,found⟩ := retrieved index path
  exact same_of_clean (same.fixed found (index.document x path).2.1) _

theorem populated_of_family (F : Index Id) (same : FamilySame fetch) :
    Populated .anyObject F fetch start root doc ↔ F.Populated fetch start root doc := by
  constructor
  · intro h
    exact (populated_same F (same.residual h.1)).mp h
  · intro h
    exact (populated_same F (same.residual h.toAnalyzed)).mpr h

#print axioms NoListType.fixed
#print axioms NoListType.fresh
#print axioms NoListType.run
#print axioms FamilySame.fixed
#print axioms same_of_clean
#print axioms FamilySame.residual
#print axioms populated_of_family
end L4Factoidal.OWL.Mapping.FirstReading
