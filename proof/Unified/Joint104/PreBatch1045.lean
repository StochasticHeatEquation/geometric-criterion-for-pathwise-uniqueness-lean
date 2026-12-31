import Unified.Joint104.PreCell1045
import Unified.Joint104.PreCell1046
import Unified.Joint104.PreCell1047
import Unified.Joint104.PreCell1048
import Unified.Joint104.PreCell1049
import Unified.Joint104.PreCell1050
import Unified.Joint104.PreCell1051
import Unified.Joint104.PreCell1052
import Unified.Joint104.PreCell1053
import Unified.Joint104.PreCell1054
import Unified.Joint104.PreCell1055
import Unified.Joint104.PreCell1056
import Unified.Joint104.PreCell1057
import Unified.Joint104.PreCell1058
import Unified.Joint104.PreCell1059
import Unified.Joint104.PreCell1060
import Unified.Joint104.PreCell1061
import Unified.Joint104.PreCell1062
import Unified.Joint104.PreCell1063

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1045 (i : Nat) (h : 1045 ≤ i) (u : i < 1064) : ∀ j < 247, PreWeight i j := by
  have e : i = 1045 ∨ i = 1046 ∨ i = 1047 ∨ i = 1048 ∨ i = 1049 ∨ i = 1050 ∨ i = 1051 ∨ i = 1052 ∨ i = 1053 ∨ i = 1054 ∨ i = 1055 ∨ i = 1056 ∨ i = 1057 ∨ i = 1058 ∨ i = 1059 ∨ i = 1060 ∨ i = 1061 ∨ i = 1062 ∨ i = 1063 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1045.result
  · exact PreCell1046.result
  · exact PreCell1047.result
  · exact PreCell1048.result
  · exact PreCell1049.result
  · exact PreCell1050.result
  · exact PreCell1051.result
  · exact PreCell1052.result
  · exact PreCell1053.result
  · exact PreCell1054.result
  · exact PreCell1055.result
  · exact PreCell1056.result
  · exact PreCell1057.result
  · exact PreCell1058.result
  · exact PreCell1059.result
  · exact PreCell1060.result
  · exact PreCell1061.result
  · exact PreCell1062.result
  · exact PreCell1063.result
#print axioms PreBatch1045
end Joint104.Literal.Upstream
