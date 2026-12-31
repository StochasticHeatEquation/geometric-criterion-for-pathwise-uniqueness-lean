import Unified.Joint104.PackSlice
import Unified.Joint104.Data53
namespace Joint104.Literal.Block.TablePart53
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 7685247689685294727318515312734649477211235069013975999342053233017 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 7685247689685294727318515312734649477211235069013975999342053233017
theorem sorted : Sorted (Table.edits 53) :=
  (Offset.ordered.2.2 Offset.panel53 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart53
