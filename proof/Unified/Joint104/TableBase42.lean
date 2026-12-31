import Unified.Joint104.PackSlice
import Unified.Joint104.Data42
namespace Joint104.Literal.Block.TablePart42
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 17258392743593785828849054513294778784806016958638507349611984276042 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 17258392743593785828849054513294778784806016958638507349611984276042
theorem sorted : Sorted (Table.edits 42) :=
  (Offset.ordered.2.2 Offset.panel42 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart42
