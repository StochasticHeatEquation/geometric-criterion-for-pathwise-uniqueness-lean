import Unified.Joint104.ControlBand5
import Unified.Joint104.ControlBand6
import Unified.Joint104.ControlBand7
import Unified.Joint104.ControlBand8
import Unified.Joint104.ControlBand9

-- Upstream/Ready5
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre5 : prepared base5 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link5
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input5 : Input 5 base5 := by
  refine ⟨pre5,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource5
  · exact rawSource6
  · exact rawSource7
  · exact rawSource8
  · exact rawSource9
#print axioms input5
end Joint104.Literal.ControlPack
