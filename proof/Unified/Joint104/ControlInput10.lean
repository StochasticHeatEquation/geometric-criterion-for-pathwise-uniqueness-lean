import Unified.Joint104.ControlBand10
import Unified.Joint104.ControlBand11
import Unified.Joint104.ControlBand12
import Unified.Joint104.ControlBand13
import Unified.Joint104.ControlBand14

-- Upstream/Ready10
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre10 : prepared base10 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link10
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input10 : Input 10 base10 := by
  refine ⟨pre10,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource10
  · exact rawSource11
  · exact rawSource12
  · exact rawSource13
  · exact rawSource14
#print axioms input10
end Joint104.Literal.ControlPack
