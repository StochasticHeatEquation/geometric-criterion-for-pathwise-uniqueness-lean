import Unified.Joint104.PackSlice
import Unified.Joint104.Data48
namespace Joint104.Literal.Block.TablePart48
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 5496801820319419496742495394291685479653574514883550950866921059980 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 5496801820319419496742495394291685479653574514883550950866921059980
theorem sorted : Sorted (Table.edits 48) :=
  (Offset.ordered.2.2 Offset.panel48 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart48
