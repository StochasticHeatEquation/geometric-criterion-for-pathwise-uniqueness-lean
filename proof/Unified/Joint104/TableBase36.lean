import Unified.Joint104.PackSlice
import Unified.Joint104.Data36
namespace Joint104.Literal.Block.TablePart36
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 25935392694582539100388691102633340106946335108525445894246628148662 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 25935392694582539100388691102633340106946335108525445894246628148662
theorem sorted : Sorted (Table.edits 36) :=
  (Offset.ordered.2.2 Offset.panel36 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart36
