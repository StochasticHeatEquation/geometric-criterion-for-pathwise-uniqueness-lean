import Unified.Joint104.ControlBand25
import Unified.Joint104.ControlBand26
import Unified.Joint104.ControlBand27
import Unified.Joint104.ControlBand28
import Unified.Joint104.ControlBand29

-- Upstream/Ready25
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre25 : prepared base25 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link25
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input25 : Input 25 base25 := by
  refine ⟨pre25,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource25
  · exact rawSource26
  · exact rawSource27
  · exact rawSource28
  · exact rawSource29
#print axioms input25
end Joint104.Literal.ControlPack
