import Unified.Joint104.PackSlice
import Unified.Joint104.Data40
namespace Joint104.Literal.Block.TablePart40
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 22140219411131031960854802578508953607326080194357831797481444728450 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 22140219411131031960854802578508953607326080194357831797481444728450
theorem sorted : Sorted (Table.edits 40) :=
  (Offset.ordered.2.2 Offset.panel40 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart40
