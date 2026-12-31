import Unified.Joint104.PackSlice
import Unified.Joint104.Data39
namespace Joint104.Literal.Block.TablePart39
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 23647910253287913660213784649090038161173600785564078788675398538939 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 23647910253287913660213784649090038161173600785564078788675398538939
theorem sorted : Sorted (Table.edits 39) :=
  (Offset.ordered.2.2 Offset.panel39 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart39
