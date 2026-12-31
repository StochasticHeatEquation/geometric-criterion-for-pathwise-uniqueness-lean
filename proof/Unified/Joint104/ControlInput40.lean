import Unified.Joint104.ControlBand40
import Unified.Joint104.ControlBand41
import Unified.Joint104.ControlBand42
import Unified.Joint104.ControlBand43
import Unified.Joint104.ControlBand44

-- Upstream/Ready40
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre40 : prepared base40 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link40
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input40 : Input 40 base40 := by
  refine ⟨pre40,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource40
  · exact rawSource41
  · exact rawSource42
  · exact rawSource43
  · exact rawSource44
#print axioms input40
end Joint104.Literal.ControlPack
