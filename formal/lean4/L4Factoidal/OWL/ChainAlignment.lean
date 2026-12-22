/-
Sufficient comparison of parsed OWL 2 documents under Direct Semantics.
OWL 2 Mapping to RDF Graphs (2012), Table 1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Compare the original axiom sets and also the sets obtained by replacing
each equivalence axiom with adjacent pairs in its written enumeration.
This recognises a mapping convention. Other sets of links may induce the
same equivalence relation. Failure leaves that question open. Parsing,
the grammar of each document and OWL 2 DL eligibility are separate.
-/
import L4Factoidal.OWL.DirectEquivalenceChains
import L4Factoidal.OWL.AxiomAlignment

namespace L4Factoidal.OWL.ChainAlignment
open Struct Struct.Structural

-- Each pair inherits the annotations on the source axiom. A sequence of
-- properties in a SubObjectPropertyOf axiom stays in its original order.
private def links : Axiom → List Axiom
  | .equivalentClasses ann cs =>
    (cs.zip cs.tail).map fun pair => .equivalentClasses ann [pair.1,pair.2]
  | .equivalentObjectProperties ann ps =>
    (ps.zip ps.tail).map fun pair => .equivalentObjectProperties ann [pair.1,pair.2]
  | .equivalentDataProperties ann ps =>
    (ps.zip ps.tail).map fun pair => .equivalentDataProperties ann [pair.1,pair.2]
  | .sameIndividual ann is =>
    (is.zip is.tail).map fun pair => .sameIndividual ann [pair.1,pair.2]
  | a => [a]

private def expand (p : Ontology) : Ontology :=
  { p with axioms := p.axioms.flatMap links }

def check (p q : Ontology) : Bool :=
  (AxiomAlignment.check p q).accepts ||
  (AxiomAlignment.check (expand p) (expand q)).accepts

variable {p q p' q' : Ontology}

theorem no_imports (ok : check p q = true) : p.imports = [] ∧ q.imports = [] := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  all_goals
    obtain ⟨a,b,_⟩ := AxiomAlignment.accepts_iff.mp h
    exact ⟨a,b⟩

private theorem expand_congr (h : p.written.axioms = p'.written.axioms) :
    (expand p).written.axioms = (expand p').written.axioms := by
  have mem (a : Axiom) : a ∈ p.axioms ↔ a ∈ p'.axioms := by
    change p.written.axioms a ↔ p'.written.axioms a
    rw [h]
  funext a
  apply propext
  simp only [Ontology.written, expand, List.mem_flatMap, mem]

private theorem structural_congr (h : p.written.axioms = p'.written.axioms) :
    p.structural.axioms = p'.structural.axioms :=
  congrArg (image axiomId) h

/-- Repeating or reordering the documents' axioms cannot change the answer. -/
theorem check_congr (pi : p.imports.isEmpty = p'.imports.isEmpty)
    (qi : q.imports.isEmpty = q'.imports.isEmpty)
    (hp : p.written.axioms = p'.written.axioms)
    (hq : q.written.axioms = q'.written.axioms) :
    check p q = check p' q' := by
  unfold check
  rw [AxiomAlignment.check_congr pi qi (structural_congr hp) (structural_congr hq),
    AxiomAlignment.check_congr (p := expand p) (p' := expand p') (q := expand q) (q' := expand q')
      pi qi (structural_congr (expand_congr hp)) (structural_congr (expand_congr hq))]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

private theorem holds_links (a : Axiom) : I.holds a ↔ ∀ b ∈ links a, I.holds b := by
  unfold links
  split
  · rw [List.forall_mem_map]
    exact I.equivalentClasses_iff_chain ..
  · rw [List.forall_mem_map]
    exact I.equivalentObjectProperties_iff_chain ..
  · rw [List.forall_mem_map]
    exact I.equivalentDataProperties_iff_chain ..
  · rw [List.forall_mem_map]
    exact I.sameIndividual_iff_chain ..
  · simp

private theorem satisfies_expand (p : Ontology) :
    I.Satisfies p.written.axioms ↔ I.Satisfies (expand p).written.axioms := by
  constructor
  · intro h b hb
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hb
    exact (holds_links I a).mp (h a ha) b mem
  · intro h a ha
    exact (holds_links I a).mpr fun b hb => h b (List.mem_flatMap.mpr ⟨a,ha,hb⟩)

private theorem model_expand (p : Ontology) :
    I.Model p.written.axioms ↔ I.Model (expand p).written.axioms :=
  exists_congr fun σ => satisfies_expand (I.reassign σ) p

theorem equivalent (v : DS.Vocabulary D) {p q : Ontology} (ok : check p q = true) :
    DS.Equivalent v p.written.axioms q.written.axioms := by
  rcases Bool.or_eq_true_iff.mp ok with same | expanded
  · exact AxiomAlignment.equivalent v same
  have both := AxiomAlignment.equivalent v expanded
  exact ⟨fun U W J h => (model_expand J q).mpr (both.1 U W J ((model_expand J p).mp h)),
    fun U W J h => (model_expand J p).mpr (both.2 U W J ((model_expand J q).mp h))⟩

#print axioms no_imports
#print axioms check_congr
#print axioms equivalent
end L4Factoidal.OWL.ChainAlignment
