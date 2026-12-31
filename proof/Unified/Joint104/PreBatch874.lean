import Unified.Joint104.PreCell874
import Unified.Joint104.PreCell875
import Unified.Joint104.PreCell876
import Unified.Joint104.PreCell877
import Unified.Joint104.PreCell878
import Unified.Joint104.PreCell879
import Unified.Joint104.PreCell880
import Unified.Joint104.PreCell881
import Unified.Joint104.PreCell882
import Unified.Joint104.PreCell883
import Unified.Joint104.PreCell884
import Unified.Joint104.PreCell885
import Unified.Joint104.PreCell886
import Unified.Joint104.PreCell887
import Unified.Joint104.PreCell888
import Unified.Joint104.PreCell889
import Unified.Joint104.PreCell890
import Unified.Joint104.PreCell891
import Unified.Joint104.PreCell892

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch874 (i : Nat) (h : 874 ≤ i) (u : i < 893) : ∀ j < 247, PreWeight i j := by
  have e : i = 874 ∨ i = 875 ∨ i = 876 ∨ i = 877 ∨ i = 878 ∨ i = 879 ∨ i = 880 ∨ i = 881 ∨ i = 882 ∨ i = 883 ∨ i = 884 ∨ i = 885 ∨ i = 886 ∨ i = 887 ∨ i = 888 ∨ i = 889 ∨ i = 890 ∨ i = 891 ∨ i = 892 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell874.result
  · exact PreCell875.result
  · exact PreCell876.result
  · exact PreCell877.result
  · exact PreCell878.result
  · exact PreCell879.result
  · exact PreCell880.result
  · exact PreCell881.result
  · exact PreCell882.result
  · exact PreCell883.result
  · exact PreCell884.result
  · exact PreCell885.result
  · exact PreCell886.result
  · exact PreCell887.result
  · exact PreCell888.result
  · exact PreCell889.result
  · exact PreCell890.result
  · exact PreCell891.result
  · exact PreCell892.result
#print axioms PreBatch874
end Joint104.Literal.Upstream
