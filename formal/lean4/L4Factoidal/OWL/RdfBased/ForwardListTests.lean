/-
Structural readings of four OWL 2 Approved Functional Syntax inputs.
The checks below keep the IRI assumption, graph existence and universal
inconsistency together. Text recovery is tested in the catalogue replay.
-/
import L4Factoidal.OWL.RdfBased.ForwardListDocument
import L4Factoidal.OWL.MappingForwardListInputs

namespace L4Factoidal.OWL.RdfBased.ForwardListCheck.Tests
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardLists JointDatatypes
open Mapping.ForwardData.Examples Mapping.ForwardLists.Examples

def Refuted (u : Ontology) : Prop :=
  (∃ g, Maps u.written g) ∧ ∀ (o : Options) (iri : WfIri → Prop) tag r multiple,
    (∀ i, Check.Required u.written i → isAbsoluteIri i.val = true → iri i) →
    ∀ g, Maps u.written g → g.Valid (rdf o iri tag r).syntaxRules ∧
      ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g)

private theorem proved {u : Ontology} {why : Reason}
    (ok : check u why = true) (guarded : Check.iris u = true) : Refuted u := by
  refine ⟨Check.exists_map (Bool.and_eq_true_iff.mp ok).1,?_⟩
  intro o iri tag r multiple accept g m
  exact ⟨Check.valid accept guarded m,(sound o iri tag r multiple ok).2 g m⟩

/-- The only possible integer exceeds the upper bound on xsd:byte. -/
theorem byte_limit : Refuted byteFiller :=
  proved (why := .range) (by decide +kernel) (by decide +kernel)

/-- The property cannot take either value. Float minus infinity is
outside owl:real. Integer minus zero equals the prohibited unsigned zero. -/
theorem two_alternatives : Refuted infinities :=
  proved (why := .negative) (by decide +kernel) (by decide +kernel)

/-- The two enumerations share exactly the value 3. The existential
requires a value outside its singleton enumeration in both cases. -/
theorem excluded_common (mixed : Bool) : Refuted (excluded mixed) := by
  cases mixed <;> apply proved (why := .intersection) <;> decide +kernel

#guard !check (filler dp (integer "127")) .range
#guard !check (filler dp (integer "-128")) .range
#guard check (filler dp (integer "-129")) .range
#guard !check (filler p (integer "6542145")) .range
#guard !check infinities .range
#guard !check (alternatives dp [single "-INF",integer "1"] (unsignedInt "0")) .negative
#guard !check (alternatives p [single "-INF",integer "-0"] (unsignedInt "0")) .negative
#guard !check (alternatives dp [single "-INF",integer "bad"] (unsignedInt "0")) .negative
#guard !check (alternatives dp [] (integer "0")) .negative
#guard check (alternatives dp [integer "+00",integer "-0",integer "-0"]
  (unsignedInt "0")) .negative

private def left := [integer "3",int "4"]
private def right := [short "2",integer "3"]
#guard check (overlap dp left right [short "03"]) .intersection
#guard check (overlap dp right.reverse (left ++ left) [integer "+3"]) .intersection
#guard !check (overlap dp left right [integer "4"]) .intersection
#guard !check (overlap dp left (int "+04" :: right) [integer "3"]) .intersection
#guard !check (overlap dp left right [integer "bad"]) .intersection
#guard !check (overlap p left right [integer "3"]) .intersection
#guard !check { infinities with imports := [a] } .negative
#guard !check { byteFiller with axioms := .declaration [] .objectProperty p ::
  byteFiller.axioms } .range
#guard !Check.iris (overlap dp left [integer "1",⟨⟨"2",ex "bad iri",none,none⟩,rfl⟩] right)
#guard Check.sameRows infinities { infinities with axioms := infinities.axioms.reverse ++
  infinities.axioms }
#guard !Check.sameRows (overlap dp left right [integer "3"])
  (overlap dp left.reverse right [integer "3"])

#print axioms byte_limit
#print axioms two_alternatives
#print axioms excluded_common
end L4Factoidal.OWL.RdfBased.ForwardListCheck.Tests
