import LabHygiene
import L4Factoidal.HTTP.ClientH1Wire
import L4Factoidal.HTTP.ClientH2Wire

/-! The native HTTP closure uses the same ratchet ceilings as the renderer.
The shared renderer can still build without importing the native codec. -/

namespace WebHttp1Hygiene

#hygiene_counts

private def within (current limit : LabHygiene.Part) : Prop :=
  current.modules ≥ limit.modules ∧
  current.unsafeDecls ≤ limit.unsafeDecls ∧
  current.implementedBy ≤ limit.implementedBy ∧
  current.partialDefs ≤ limit.partialDefs ∧
  current.extern ≤ limit.extern ∧
  current.opaques ≤ limit.opaques

/-- Kind: hygiene theorem. Says: native HTTP integration stays within the
existing renderer ceilings for project and lab declarations.
Does not say: that the upstream standard library codec is total. -/
theorem native_ratchet :
    within counts.lab (_root_.baseline).lab ∧ within counts.formal (_root_.baseline).formal := by
  unfold within
  decide +kernel

end WebHttp1Hygiene
