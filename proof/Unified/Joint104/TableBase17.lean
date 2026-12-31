import Unified.Joint104.PackSlice
import Unified.Joint104.Data17
namespace Joint104.Literal.Block.TablePart17
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 741456 26959475970350002382659641242402860265072499557249324284378161273486 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959475970350002382659641242402860265072499557249324284378161273486
theorem sorted : Sorted (Table.edits 17) :=
  (Offset.ordered.2.2 Offset.panel17 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart17
