import Unified.Joint104.PackSlice
import Unified.Joint104.Data14
namespace Joint104.Literal.Block.TablePart14
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 2506347 26959807200620203715507316303894749450520470130217777050718529310778 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959807200620203715507316303894749450520470130217777050718529310778
theorem sorted : Sorted (Table.edits 14) :=
  (Offset.ordered.2.2 Offset.panel14 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart14
