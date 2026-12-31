import Unified.Joint104.PreCell969
import Unified.Joint104.PreCell970
import Unified.Joint104.PreCell971
import Unified.Joint104.PreCell972
import Unified.Joint104.PreCell973
import Unified.Joint104.PreCell974
import Unified.Joint104.PreCell975
import Unified.Joint104.PreCell976
import Unified.Joint104.PreCell977
import Unified.Joint104.PreCell978
import Unified.Joint104.PreCell979
import Unified.Joint104.PreCell980
import Unified.Joint104.PreCell981
import Unified.Joint104.PreCell982
import Unified.Joint104.PreCell983
import Unified.Joint104.PreCell984
import Unified.Joint104.PreCell985
import Unified.Joint104.PreCell986
import Unified.Joint104.PreCell987

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch969 (i : Nat) (h : 969 ≤ i) (u : i < 988) : ∀ j < 247, PreWeight i j := by
  have e : i = 969 ∨ i = 970 ∨ i = 971 ∨ i = 972 ∨ i = 973 ∨ i = 974 ∨ i = 975 ∨ i = 976 ∨ i = 977 ∨ i = 978 ∨ i = 979 ∨ i = 980 ∨ i = 981 ∨ i = 982 ∨ i = 983 ∨ i = 984 ∨ i = 985 ∨ i = 986 ∨ i = 987 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell969.result
  · exact PreCell970.result
  · exact PreCell971.result
  · exact PreCell972.result
  · exact PreCell973.result
  · exact PreCell974.result
  · exact PreCell975.result
  · exact PreCell976.result
  · exact PreCell977.result
  · exact PreCell978.result
  · exact PreCell979.result
  · exact PreCell980.result
  · exact PreCell981.result
  · exact PreCell982.result
  · exact PreCell983.result
  · exact PreCell984.result
  · exact PreCell985.result
  · exact PreCell986.result
  · exact PreCell987.result
#print axioms PreBatch969
end Joint104.Literal.Upstream
