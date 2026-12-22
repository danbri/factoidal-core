/-
Use the same OWL 2 datatype parameters for documents and certificates.
The unrestricted JointScope.check remains available. This additional
client also accepts canonical XML forests and pattern restrictions
where the parameters honour the respective grammar fragments.
-/
import L4Factoidal.OWL.JointScopeRefusal
import L4Factoidal.OWL.JointGrammarMap
import L4Factoidal.OWL.XmlContentCheck
import L4Factoidal.OWL.VerifiedJoint

namespace L4Factoidal.OWL.JointFragments
open DS RdfBased.JointDatatypes JointScope

def covers : Requirement → Bool
  | .patterns => true
  | .xml t => XmlContentCheck.check t
  | .langtag _ | .unsupported => false

def check (p : Struct.Ontology) := (requirements p).all covers

theorem check_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,requirements_congr same]

theorem preserves {p : Struct.Ontology} (ok : JointScope.check p = true) : check p = true := by
  simp [check,List.isEmpty_iff.mp ok]

variable {o : Options} {p : Struct.Ontology} (law : Laws o)

include law

theorem met (ok : check p = true) : Met o (requirements p) := by
  intro r hr
  have hit := List.all_eq_true.mp ok r hr
  cases r with
  | patterns => exact law.supports
  | xml text => exact XmlContentCheck.sound_in law.content hit
  | langtag | unsupported => contradiction

theorem sound (ok : check p = true) : StructuralCheck.InScope (vocab o) p :=
  scope o (met law ok)

theorem certificates (ev : Mapping.Resolve.Direct.Evidence) : ev.requires (direct o) :=
  (ev.joint_iff o).mpr (fun _ => law.supports)

theorem outside (v : Vocabulary (direct o)) {s : String} (h : s ∈ rejectedXml p) :
    ¬ StructuralCheck.InScope v p :=
  JointScope.outside o law.start v h

omit law in
theorem disjoint (ok : check p = true) : rejectedXml p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s bad
  obtain ⟨q,h⟩ := realised
  exact outside h (vocab q) bad (sound h ok)

#print axioms check_congr
#print axioms preserves
#print axioms met
#print axioms sound
#print axioms certificates
#print axioms outside
#print axioms disjoint
end L4Factoidal.OWL.JointFragments
