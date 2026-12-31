import Unified.Joint104.PackSlice
import Unified.Joint104.Data22
namespace Joint104.Literal.Block.TablePart22
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26956372508245603863986732935566676695078102520942590553801020369562 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26956372508245603863986732935566676695078102520942590553801020369562
theorem sorted : Sorted (Table.edits 22) :=
  (Offset.ordered.2.2 Offset.panel22 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart22
