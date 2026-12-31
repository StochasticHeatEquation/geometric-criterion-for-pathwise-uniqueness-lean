import Unified.Joint104.PackSlice
import Unified.Joint104.Data16
namespace Joint104.Literal.Block.TablePart16
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 1114407 26959632868418417953822606563510618744242632055520998772079881250478 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959632868418417953822606563510618744242632055520998772079881250478
theorem sorted : Sorted (Table.edits 16) :=
  (Offset.ordered.2.2 Offset.panel16 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart16
