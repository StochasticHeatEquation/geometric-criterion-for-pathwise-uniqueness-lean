import Unified.Joint104.PackSlice
import Unified.Joint104.Data1
namespace Joint104.Literal.Block.TablePart1
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 487841967 26959945950537630494557031963411259707264214551432183431430152147229 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959945950537630494557031963411259707264214551432183431430152147229
theorem sorted : Sorted (Table.edits 1) :=
  (Offset.ordered.2.2 Offset.panel1 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart1
