import Unified.Joint104.PackSlice
import Unified.Joint104.Data10
namespace Joint104.Literal.Block.TablePart10
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 12679992 26959919118152179403566573271918040748585807358216523762854902744243 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959919118152179403566573271918040748585807358216523762854902744243
theorem sorted : Sorted (Table.edits 10) :=
  (Offset.ordered.2.2 Offset.panel10 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart10
