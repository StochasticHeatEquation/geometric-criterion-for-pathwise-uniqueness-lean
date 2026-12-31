import Unified.Joint104.PreCell988
import Unified.Joint104.PreCell989
import Unified.Joint104.PreCell990
import Unified.Joint104.PreCell991
import Unified.Joint104.PreCell992
import Unified.Joint104.PreCell993
import Unified.Joint104.PreCell994
import Unified.Joint104.PreCell995
import Unified.Joint104.PreCell996
import Unified.Joint104.PreCell997
import Unified.Joint104.PreCell998
import Unified.Joint104.PreCell999
import Unified.Joint104.PreCell1000
import Unified.Joint104.PreCell1001
import Unified.Joint104.PreCell1002
import Unified.Joint104.PreCell1003
import Unified.Joint104.PreCell1004
import Unified.Joint104.PreCell1005
import Unified.Joint104.PreCell1006

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch988 (i : Nat) (h : 988 ≤ i) (u : i < 1007) : ∀ j < 247, PreWeight i j := by
  have e : i = 988 ∨ i = 989 ∨ i = 990 ∨ i = 991 ∨ i = 992 ∨ i = 993 ∨ i = 994 ∨ i = 995 ∨ i = 996 ∨ i = 997 ∨ i = 998 ∨ i = 999 ∨ i = 1000 ∨ i = 1001 ∨ i = 1002 ∨ i = 1003 ∨ i = 1004 ∨ i = 1005 ∨ i = 1006 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell988.result
  · exact PreCell989.result
  · exact PreCell990.result
  · exact PreCell991.result
  · exact PreCell992.result
  · exact PreCell993.result
  · exact PreCell994.result
  · exact PreCell995.result
  · exact PreCell996.result
  · exact PreCell997.result
  · exact PreCell998.result
  · exact PreCell999.result
  · exact PreCell1000.result
  · exact PreCell1001.result
  · exact PreCell1002.result
  · exact PreCell1003.result
  · exact PreCell1004.result
  · exact PreCell1005.result
  · exact PreCell1006.result
#print axioms PreBatch988
end Joint104.Literal.Upstream
