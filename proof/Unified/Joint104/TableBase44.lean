import Unified.Joint104.PackSlice
import Unified.Joint104.Data44
namespace Joint104.Literal.Block.TablePart44
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 10185317847095062171211967451856141059848792222176372815044644317983 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 10185317847095062171211967451856141059848792222176372815044644317983
theorem sorted : Sorted (Table.edits 44) :=
  (Offset.ordered.2.2 Offset.panel44 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart44
