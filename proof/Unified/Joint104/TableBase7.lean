import Unified.Joint104.PackSlice
import Unified.Joint104.Data7
namespace Joint104.Literal.Block.TablePart7
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 42754959 26959938504481648724322126226617931899424484283142505712833142827970 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959938504481648724322126226617931899424484283142505712833142827970
theorem sorted : Sorted (Table.edits 7) :=
  (Offset.ordered.2.2 Offset.panel7 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart7
