import Unified.Joint104.ControlBand20
import Unified.Joint104.ControlBand21
import Unified.Joint104.ControlBand22
import Unified.Joint104.ControlBand23
import Unified.Joint104.ControlBand24

-- Upstream/Ready20
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre20 : prepared base20 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link20
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input20 : Input 20 base20 := by
  refine ⟨pre20,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource20
  · exact rawSource21
  · exact rawSource22
  · exact rawSource23
  · exact rawSource24
#print axioms input20
end Joint104.Literal.ControlPack
