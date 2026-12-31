import Unified.Joint104.PreCell855
import Unified.Joint104.PreCell856
import Unified.Joint104.PreCell857
import Unified.Joint104.PreCell858
import Unified.Joint104.PreCell859
import Unified.Joint104.PreCell860
import Unified.Joint104.PreCell861
import Unified.Joint104.PreCell862
import Unified.Joint104.PreCell863
import Unified.Joint104.PreCell864
import Unified.Joint104.PreCell865
import Unified.Joint104.PreCell866
import Unified.Joint104.PreCell867
import Unified.Joint104.PreCell868
import Unified.Joint104.PreCell869
import Unified.Joint104.PreCell870
import Unified.Joint104.PreCell871
import Unified.Joint104.PreCell872
import Unified.Joint104.PreCell873

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch855 (i : Nat) (h : 855 ≤ i) (u : i < 874) : ∀ j < 247, PreWeight i j := by
  have e : i = 855 ∨ i = 856 ∨ i = 857 ∨ i = 858 ∨ i = 859 ∨ i = 860 ∨ i = 861 ∨ i = 862 ∨ i = 863 ∨ i = 864 ∨ i = 865 ∨ i = 866 ∨ i = 867 ∨ i = 868 ∨ i = 869 ∨ i = 870 ∨ i = 871 ∨ i = 872 ∨ i = 873 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell855.result
  · exact PreCell856.result
  · exact PreCell857.result
  · exact PreCell858.result
  · exact PreCell859.result
  · exact PreCell860.result
  · exact PreCell861.result
  · exact PreCell862.result
  · exact PreCell863.result
  · exact PreCell864.result
  · exact PreCell865.result
  · exact PreCell866.result
  · exact PreCell867.result
  · exact PreCell868.result
  · exact PreCell869.result
  · exact PreCell870.result
  · exact PreCell871.result
  · exact PreCell872.result
  · exact PreCell873.result
#print axioms PreBatch855
end Joint104.Literal.Upstream
