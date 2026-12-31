import Unified.Joint104.PackSlice
import Unified.Joint104.Data0
namespace Joint104.Literal.Block.TablePart0
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 731393163 26959946189408631589360137843258290564455569514053453970699911821449 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959946189408631589360137843258290564455569514053453970699911821449
theorem sorted : Sorted (Table.edits 0) :=
  (Offset.ordered.2.2 Offset.panel0 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart0
