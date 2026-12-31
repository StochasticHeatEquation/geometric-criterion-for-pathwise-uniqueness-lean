import Unified.Joint104.PackSlice
import Unified.Joint104.Data25
namespace Joint104.Literal.Block.TablePart25
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26947885680017838939797638626129982029720053405859659912145445274662 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26947885680017838939797638626129982029720053405859659912145445274662
theorem sorted : Sorted (Table.edits 25) :=
  (Offset.ordered.2.2 Offset.panel25 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart25
