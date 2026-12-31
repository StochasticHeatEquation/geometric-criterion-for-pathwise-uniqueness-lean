import Unified.Joint104.PackSlice
import Unified.Joint104.Data46
namespace Joint104.Literal.Block.TablePart46
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 7600074158493492746707970589980139061954829287360263177655278957051 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 7600074158493492746707970589980139061954829287360263177655278957051
theorem sorted : Sorted (Table.edits 46) :=
  (Offset.ordered.2.2 Offset.panel46 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart46
