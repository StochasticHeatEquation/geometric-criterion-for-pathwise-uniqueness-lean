import Unified.Joint104.PackSlice
import Unified.Joint104.Data45
namespace Joint104.Literal.Block.TablePart45
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 9241530120241410040317517496615930975750707095641679213387076317206 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 9241530120241410040317517496615930975750707095641679213387076317206
theorem sorted : Sorted (Table.edits 45) :=
  (Offset.ordered.2.2 Offset.panel45 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart45
