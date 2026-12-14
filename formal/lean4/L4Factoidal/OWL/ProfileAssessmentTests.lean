import L4Factoidal.OWL.ProfileAssessment

namespace L4Factoidal.OWL.Profiles.Assessment.Tests
open Struct Identification

#guard combine [] == none
#guard combine [none] == none
#guard combine [some true, none] == none
#guard combine [none, some true, some true] == none
#guard combine [some true, some true] == some true
#guard combine [some false] == some false
#guard combine [some true, none, some false] == some false
#guard combine [some false, some false, none, some true] == some false

private def a : Input Unit := ⟨.premise, .rdfXml True True, (), True⟩
private def b : Input Unit := ⟨.conclusion, .owlXml False, (), True⟩
private def pair : Test Unit := ⟨fun d => d = a ∨ d = b, fun _ => True⟩
private def read (d : Input Unit) : Option Bool :=
  match d.purpose with
  | .conclusion => some false
  | _ => none

/-- The premise was not checked. The conclusion's schema failure is
enough to establish the explicit negative profile label. -/
theorem failed_schema {V : Type} (iri : String → Prop) (F : DL.Family Unit)
    (standard : DS.DatatypeMap V) (p : Profile) :
    Accurate iri F standard p pair ⟨fun _ => False, fun _ => True⟩ false := by
  apply accurate (inputs := [a,b]) (read := read)
  · simp [pair, Test.Required]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact unknown _
    · exact outside_dl (d := b) (fun h => h.1.1)
  · exact ⟨trivial, id⟩
  · rfl

#print axioms failed_schema

end L4Factoidal.OWL.Profiles.Assessment.Tests
