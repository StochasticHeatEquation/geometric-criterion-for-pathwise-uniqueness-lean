import Unified.Joint104.ControlBand45
import Unified.Joint104.ControlBand46
import Unified.Joint104.ControlBand47
import Unified.Joint104.ControlBand48
import Unified.Joint104.ControlBand49

-- Upstream/Ready45
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre45 : prepared base45 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link45
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input45 : Input 45 base45 := by
  refine ⟨pre45,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource45
  · exact rawSource46
  · exact rawSource47
  · exact rawSource48
  · exact rawSource49
#print axioms input45
end Joint104.Literal.ControlPack
