import Unified.Joint104.PackSlice
import Unified.Joint104.Data2
namespace Joint104.Literal.Block.TablePart2
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 324829377 26959945592231132612165244353386549804111661585941448109544855557627 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959945592231132612165244353386549804111661585941448109544855557627
theorem sorted : Sorted (Table.edits 2) :=
  (Offset.ordered.2.2 Offset.panel2 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart2
