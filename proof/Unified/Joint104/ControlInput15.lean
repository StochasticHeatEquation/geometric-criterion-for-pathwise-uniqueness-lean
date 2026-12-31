import Unified.Joint104.ControlBand15
import Unified.Joint104.ControlBand16
import Unified.Joint104.ControlBand17
import Unified.Joint104.ControlBand18
import Unified.Joint104.ControlBand19

-- Upstream/Ready15
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem pre15 : prepared base15 = true := by decide +kernel
end Joint104.Literal.ControlPack

-- Upstream/Link15
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
theorem input15 : Input 15 base15 := by
  refine ⟨pre15,?_⟩
  intro i hi
  have f : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl
  · exact rawSource15
  · exact rawSource16
  · exact rawSource17
  · exact rawSource18
  · exact rawSource19
#print axioms input15
end Joint104.Literal.ControlPack
