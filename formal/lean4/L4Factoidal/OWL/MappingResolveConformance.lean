/-
Sound use of a finite family result in the OWL 2 Conformance §2.1
document predicates. The syntax premise refers to the input RDF/XML,
before any include processing. A single witness suffices for membership.
No failure of this reader establishes nonmembership.
-/
import L4Factoidal.OWL.MappingConformance
import L4Factoidal.OWL.MappingResolveCheck

namespace L4Factoidal.OWL.Mapping.Resolve
open L4Factoidal.RDF Struct Struct.Structural

def Retrieval.source (r : Retrieval) (start : WfIri) (xml : Prop) : RdfInput WfIri :=
  ⟨xml,start,r.resolve,r.fetch⟩

namespace Result
variable {V : Type} {standard : DS.DatatypeMap V} {r : Retrieval} {start : WfIri}
    (out : Result r start) {xml : Prop}

theorem admits (P : DL.Family WfIri → WfIri → Prop) (valid : P out.family out.root) :
    (r.source start xml).admits P :=
  ⟨out.index,out.root,_,out.family,out.resolution,out.linked,valid⟩

theorem dl (syntaxOk : xml) (valid : out.family.Conditions standard out.root) :
    ((r.source start xml).document standard).inLanguage .dl :=
  ⟨syntaxOk,out.admits (fun S root => S.Conditions standard root) valid⟩

theorem profile (p : Profiles.Profile) (syntaxOk : xml)
    (valid : p.Conditions out.family standard out.root) :
    ((r.source start xml).document standard).inLanguage p.language :=
  ((r.source start xml).profile_iff standard p).mpr
    ⟨syntaxOk,out.admits (fun S root => p.Conditions S standard root) valid⟩

#print axioms dl
#print axioms profile

end Result
end L4Factoidal.OWL.Mapping.Resolve
