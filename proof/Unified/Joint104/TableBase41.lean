import Unified.Joint104.PackSlice
import Unified.Joint104.Data41
namespace Joint104.Literal.Block.TablePart41
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 20048370198592615957357513417082631122412043591147952963088683746725 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 20048370198592615957357513417082631122412043591147952963088683746725
theorem sorted : Sorted (Table.edits 41) :=
  (Offset.ordered.2.2 Offset.panel41 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart41
