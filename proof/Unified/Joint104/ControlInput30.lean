import Unified.Joint104.ControlBand30
import Unified.Joint104.ControlBand31
import Unified.Joint104.ControlBand32
import Unified.Joint104.ControlBand33
import Unified.Joint104.ControlBand34

-- Upstream/Ready30
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre30 : prepared base30 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link30
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input30 : Input 30 base30 := by
  refine ⟨pre30,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource30
  · exact rawSource31
  · exact rawSource32
  · exact rawSource33
  · exact rawSource34
#print axioms input30
end Joint104.Literal.ControlPack
