/-
OWL 2 Profiles §4.3 after Table 9. RDF Semantics (2004) §§3.1 and 4.1.
Implementations may add axiomatic triples. An individual selection
can be infinite. No extra triples enter the definition of R.
-/
import L4Factoidal.OWL.RLCanonicalModel
import L4Factoidal.OWL.RLConsistency

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004
open RdfBased.Rdf2004 (Specification)

/-- A set of ground axiomatic triples with named subjects and objects.
The choice of which additional implications to impose is separate. -/
abbrev Axioms := WfIri → WfIri → WfIri → Prop

namespace Axioms

def rdf : Axioms := fun s p o => ⟨.iri s,p,.iri o⟩ ∈ rdfAxioms
def rdfs : Axioms := fun s p o => ⟨.iri s,p,.iri o⟩ ∈ rdfsAxioms

/-- Either table can be selected independently. The last argument
allows individual instances, e.g. of the container membership family. -/
def selected (useRdf useRdfs : Bool) (take : Axioms := fun _ _ _ => True) : Axioms :=
  fun s p o => take s p o ∧ ((useRdf ∧ rdf s p o) ∨ (useRdfs ∧ rdfs s p o))

variable {A D : Type} {d : Specification A} {g h : Graph2004}
  (x : Axioms)

def graph : Graph2004
  | ⟨.iri s,p,.iri o⟩ => x s p o
  | _ => False

def require : Extra := fun m => ∀ s p o, x s p o → m.T (m.iri s) (m.iri p) (m.iri o)

theorem named_only (m : Model D) (a : BNodeId → D) :
    (∀ t, x.graph t → m.atom a t) ↔ x.require m := by
  constructor
  · exact fun sat s p o mem => sat ⟨.iri s,p,.iri o⟩ mem
  · rintro all ⟨s,p,o⟩ mem
    cases s <;> cases o <;> first | exact all _ _ _ mem | exact False.elim mem

theorem augment (m : Model D) :
    m.Satisfies (g.union x.graph) ↔ m.Satisfies g ∧ x.require m := by
  rw [m.satisfies_union]
  constructor
  · rintro ⟨a,sat,all⟩
    exact ⟨⟨a,sat⟩,(x.named_only m a).mp all⟩
  · rintro ⟨⟨a,sat⟩,all⟩
    exact ⟨a,sat,(x.named_only m a).mpr all⟩

theorem consequence_iff :
    Consequence d g h x.require ↔ Consequence d (g.union x.graph) h := by
  constructor
  · intro ent D m r _ sat
    obtain ⟨src,ax⟩ := (x.augment m).mp sat
    exact ent m r ax src
  · exact fun ent {_} m r ax sat => ent m r trivial ((x.augment m).mpr ⟨sat,ax⟩)

theorem consistent_iff :
    Consistent d g x.require ↔ Consistent d (g.union x.graph) := by
  constructor
  · rintro ⟨D,m,r,ax,sat⟩
    exact ⟨D,m,r,trivial,(x.augment m).mpr ⟨sat,ax⟩⟩
  · rintro ⟨D,m,r,_,sat⟩
    obtain ⟨src,ax⟩ := (x.augment m).mp sat
    exact ⟨D,m,r,ax,src⟩

theorem canonical_iff : Consequence d g h x.require ↔
    (canonical d (g.union x.graph)).Satisfies h :=
  x.consequence_iff.trans canonical.consequence_iff

theorem none_iff :
    Consequence d g h (selected false false).require ↔ Consequence d g h := by
  constructor
  · exact fun ent {_} m r _ => ent m r (by simp [require,selected])
  · exact fun ent {_} m r _ => ent m r trivial

theorem rdf_only (m : Model D) :
    (selected true false).require m ↔ EmptyModel.withRdfAxioms m := by
  simp [require,selected,rdf,EmptyModel.withRdfAxioms]

/-- Selecting just the RDF table strictly increases the consequence
relation, while leaving the empty graph consistent. -/
theorem strict (d : Specification A) :
    Consistent d EmptyModel.empty (selected true false).require ∧
    Consequence d EmptyModel.empty EmptyModel.rdfAxiom (selected true false).require ∧
    ¬ Consequence d EmptyModel.empty EmptyModel.rdfAxiom := by
  obtain ⟨D,m,r,ax,sat⟩ := EmptyModel.extended_consistent d
  exact ⟨⟨D,m,r,(rdf_only m).mpr ax,sat⟩,
    fun m r ax => EmptyModel.extended_consequence d m r ((rdf_only m).mp ax),
    EmptyModel.not_consequence d⟩

#print axioms named_only
#print axioms augment
#print axioms consequence_iff
#print axioms consistent_iff
#print axioms canonical_iff
#print axioms none_iff
#print axioms rdf_only
#print axioms strict
end Axioms
end L4Factoidal.OWL.RL.FO
