import Unified.Joint104.PackSlice
import Unified.Joint104.Data15
namespace Joint104.Literal.Block.TablePart15
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 1671525 26959737467611321795872300648776010707719024004943177450627904667200 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959737467611321795872300648776010707719024004943177450627904667200
theorem sorted : Sorted (Table.edits 15) :=
  (Offset.ordered.2.2 Offset.panel15 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart15
