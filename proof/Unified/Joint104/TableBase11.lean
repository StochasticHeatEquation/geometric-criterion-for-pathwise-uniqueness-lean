import Unified.Joint104.PackSlice
import Unified.Joint104.Data11
namespace Joint104.Literal.Block.TablePart11
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 8461080 26959905343662951075088612211655364353874497015307659460112659642690 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959905343662951075088612211655364353874497015307659460112659642690
theorem sorted : Sorted (Table.edits 11) :=
  (Offset.ordered.2.2 Offset.panel11 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart11
