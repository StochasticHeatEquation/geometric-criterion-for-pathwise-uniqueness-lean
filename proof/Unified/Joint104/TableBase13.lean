import Unified.Joint104.PackSlice
import Unified.Joint104.Data13
namespace Joint104.Literal.Block.TablePart13
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 3752595 26959853689387730867943248104579730724736085751337792687194852980451 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959853689387730867943248104579730724736085751337792687194852980451
theorem sorted : Sorted (Table.edits 13) :=
  (Offset.ordered.2.2 Offset.panel13 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart13
