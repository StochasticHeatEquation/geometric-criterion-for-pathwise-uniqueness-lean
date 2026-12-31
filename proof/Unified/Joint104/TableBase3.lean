import Unified.Joint104.PackSlice
import Unified.Joint104.Data3
namespace Joint104.Literal.Block.TablePart3
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 216733779 26959945054771394248156416955512949479072614875084008671234566317509 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959945054771394248156416955512949479072614875084008671234566317509
theorem sorted : Sorted (Table.edits 3) :=
  (Offset.ordered.2.2 Offset.panel3 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart3
