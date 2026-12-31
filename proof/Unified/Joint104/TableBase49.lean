import Unified.Joint104.PackSlice
import Unified.Joint104.Data49
namespace Joint104.Literal.Block.TablePart49
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 4921761725929585937055102998517305927019692198275343854860073971000 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 4921761725929585937055102998517305927019692198275343854860073971000
theorem sorted : Sorted (Table.edits 49) :=
  (Offset.ordered.2.2 Offset.panel49 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart49
