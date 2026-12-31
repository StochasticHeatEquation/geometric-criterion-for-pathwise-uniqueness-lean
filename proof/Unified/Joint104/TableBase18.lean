import Unified.Joint104.PackSlice
import Unified.Joint104.Data18
namespace Joint104.Literal.Block.TablePart18
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 495558 26959240624869485540179538456780160625617136801898929412325945910884 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959240624869485540179538456780160625617136801898929412325945910884
theorem sorted : Sorted (Table.edits 18) :=
  (Offset.ordered.2.2 Offset.panel18 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart18
