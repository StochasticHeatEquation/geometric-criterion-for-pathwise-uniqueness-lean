import Unified.Joint104.ControlBand50
import Unified.Joint104.ControlBand51
import Unified.Joint104.ControlBand52
import Unified.Joint104.ControlBand53
import Unified.Joint104.ControlBand54

-- Upstream/Ready50
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre50 : prepared base50 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link50
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input50 : Input 50 base50 := by
  refine ⟨pre50,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource50
  · exact rawSource51
  · exact rawSource52
  · exact rawSource53
  · exact rawSource54
#print axioms input50
end Joint104.Literal.ControlPack
