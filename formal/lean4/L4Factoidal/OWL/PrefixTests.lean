import L4Factoidal.OWL.PrefixRefinement

/-! Boundary cases for OWL 2 Structural Specification §§2.4 and 3.7. -/
namespace L4Factoidal.OWL.FS.Prefix

-- §3.7's empty stem and implicit standard binding.
example : Expands (fun s => RDF.isAbsoluteIri s = true)
    [("", "http://www.example.com/ontology1#")] "" "Child"
    "http://www.example.com/ontology1#Child" :=
  ⟨"http://www.example.com/ontology1#", .inl (by simp), rfl, by decide +kernel⟩
example : Binds [] "owl" "http://www.w3.org/2002/07/owl#" :=
  .inr (by simp [standard])
example : ¬ Binds [] "ex" "urn:example" := by simp [Binds, standard]

-- PN_PREFIX admits Unicode and internal dots, and is case sensitive.
example : Stem [Char.ofNat 0xEFFFF] := by decide +kernel
example : ¬ Stem [Char.ofNat 0xF0000] := by decide +kernel
example : ¬ Stem [Char.ofNat 0x037E] := by decide +kernel
example : Stem ['p', '.', '.', Char.ofNat 0xB7] := by decide +kernel
#guard diagnose "Ontology()" == some true
#guard diagnose "Prefix(:=<http://www.example.com/ontology1#>) Ontology()" == some true
#guard diagnose "Prefix(Δ.2_:=<urn:example>) Ontology()" == some true
#guard diagnose "Prefix(OWL:=<urn:A>) Prefix(x:=<urn:A>) Ontology()" == some true
#guard diagnose "Prefix(_x:=<urn:A>) Ontology()" == some false
#guard diagnose "Prefix(1x:=<urn:A>) Ontology()" == some false
#guard diagnose "Prefix(x.:=<urn:A>) Ontology()" == some false
#guard diagnose "Prefix(x:y:=<urn:A>) Ontology()" == some false
#guard diagnose "Prefix(x:=<relative>) Ontology()" == some false
#guard diagnose "Prefix(x:=<urn:bad space>) Ontology()" .tolerant == some false
#guard diagnose "Prefix(x:=<urn:bad%XY>) Ontology()" == some false

-- Identity of the written name, even with the same IRI.
example : ¬ Valid (fun s => RDF.isAbsoluteIri s = true)
    [("", "urn:A"), ("", "urn:A")] :=
  mt (check_strict_iff _).mpr (by decide +kernel)
example : Accepts (fun s => RDF.isAbsoluteIri s = true) .tolerant
    [("", "urn:A"), ("", "urn:A")] :=
  (check_iff .tolerant _).mp (by decide +kernel)
private def duplicate := "Prefix(:=<urn:A>) Prefix(:=<urn:A>) Ontology()"
private def conflict := "Prefix(x:=<urn:A>) Prefix(x:=<urn:B>) Ontology()"
private def canonical := "Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology()"
private def rebound := "Prefix(owl:=<urn:other>) Ontology()"
#guard extract duplicate == some [("", "urn:A"), ("", "urn:A")]
#guard diagnose duplicate == some false
#guard diagnose duplicate .tolerant == some true
#guard diagnose conflict == some false
#guard diagnose conflict .tolerant == some false
#guard diagnose canonical == some false
#guard diagnose canonical .tolerant == some true
#guard diagnose rebound == some false
#guard diagnose rebound .tolerant == some false

-- Existing reader behavior remains observable independently of both policies.
#guard (parseOntology conflict).isSome
#guard (parseOntology rebound).isSome
#guard lookupPfx ([("owl", "urn:other")] ++ defaultPrefixes) "owl" == some "urn:other"

-- No header, malformed declarations, failed tokenization, and a valid
-- header with an incomplete body are separate situations.
#guard diagnose "Prefix(p:=<urn:A>)" == none
#guard diagnose "Prefix(p=<urn:A>) Ontology()" == none
#guard diagnose "Ontology(<urn:A)" == none
#guard diagnose "Ontology(" == some true
#guard (parseOntology "Ontology(").isNone

end L4Factoidal.OWL.FS.Prefix
