import Unified.Joint104.PackSlice
import Unified.Joint104.Data26
namespace Joint104.Literal.Block.TablePart26
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26941857103681631308480312580613098700748139742833789568992989783162 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26941857103681631308480312580613098700748139742833789568992989783162
theorem sorted : Sorted (Table.edits 26) :=
  (Offset.ordered.2.2 Offset.panel26 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart26
