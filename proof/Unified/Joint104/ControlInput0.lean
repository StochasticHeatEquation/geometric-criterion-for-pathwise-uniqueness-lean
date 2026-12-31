import Unified.Joint104.ControlBand0
import Unified.Joint104.ControlBand1
import Unified.Joint104.ControlBand2
import Unified.Joint104.ControlBand3
import Unified.Joint104.ControlBand4

-- Upstream/Ready0
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre0 : prepared base0 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link0
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input0 : Input 0 base0 := by
  refine ⟨pre0,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource0
  · exact rawSource1
  · exact rawSource2
  · exact rawSource3
  · exact rawSource4
#print axioms input0
end Joint104.Literal.ControlPack
