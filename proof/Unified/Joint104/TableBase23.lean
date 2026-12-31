import Unified.Joint104.PackSlice
import Unified.Joint104.Data23
namespace Joint104.Literal.Block.TablePart23
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26954585597149119979697130832884469954921813121127271265908262488702 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26954585597149119979697130832884469954921813121127271265908262488702
theorem sorted : Sorted (Table.edits 23) :=
  (Offset.ordered.2.2 Offset.panel23 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart23
