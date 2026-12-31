import Unified.Joint104.PackSlice
import Unified.Joint104.Data12
namespace Joint104.Literal.Block.TablePart12
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 5635305 26959884681941610907637319252836880467694988561017970421980961858748 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959884681941610907637319252836880467694988561017970421980961858748
theorem sorted : Sorted (Table.edits 12) :=
  (Offset.ordered.2.2 Offset.panel12 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart12
