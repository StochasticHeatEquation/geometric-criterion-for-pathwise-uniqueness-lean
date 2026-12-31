import Unified.Joint104.PackSlice
import Unified.Joint104.Data37
namespace Joint104.Literal.Block.TablePart37
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 25437057054203238768023076062544102647565679983142288038292531350342 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 25437057054203238768023076062544102647565679983142288038292531350342
theorem sorted : Sorted (Table.edits 37) :=
  (Offset.ordered.2.2 Offset.panel37 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart37
