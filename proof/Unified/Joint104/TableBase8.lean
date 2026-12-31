import Unified.Joint104.PackSlice
import Unified.Joint104.Data8
namespace Joint104.Literal.Block.TablePart8
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 28549134 26959934423148031268485613401541900515484094996733206886038063270304 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959934423148031268485613401541900515484094996733206886038063270304
theorem sorted : Sorted (Table.edits 8) :=
  (Offset.ordered.2.2 Offset.panel8 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart8
