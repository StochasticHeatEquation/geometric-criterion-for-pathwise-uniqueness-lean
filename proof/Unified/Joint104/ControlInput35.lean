import Unified.Joint104.ControlBand35
import Unified.Joint104.ControlBand36
import Unified.Joint104.ControlBand37
import Unified.Joint104.ControlBand38
import Unified.Joint104.ControlBand39

-- Upstream/Ready35
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre35 : prepared base35 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link35
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input35 : Input 35 base35 := by
  refine ⟨pre35,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource35
  · exact rawSource36
  · exact rawSource37
  · exact rawSource38
  · exact rawSource39
#print axioms input35
end Joint104.Literal.ControlPack
