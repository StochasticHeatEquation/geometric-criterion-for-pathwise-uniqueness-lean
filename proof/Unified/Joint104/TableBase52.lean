import Unified.Joint104.PackSlice
import Unified.Joint104.Data52
namespace Joint104.Literal.Block.TablePart52
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 5903950249440000851565785977391961351986289347854023719046403236216 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 5903950249440000851565785977391961351986289347854023719046403236216
theorem sorted : Sorted (Table.edits 52) :=
  (Offset.ordered.2.2 Offset.panel52 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart52
