import Unified.Joint104.PackSlice
import Unified.Joint104.Data34
namespace Joint104.Literal.Block.TablePart34
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26499943395321249012859812718998998332193208533553087178713623493802 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26499943395321249012859812718998998332193208533553087178713623493802
theorem sorted : Sorted (Table.edits 34) :=
  (Offset.ordered.2.2 Offset.panel34 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart34
