import Unified.Joint104.PackSlice
import Unified.Joint104.Data43
namespace Joint104.Literal.Block.TablePart43
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 13753434757076332904793982896467664339794920875222932911510972429253 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 13753434757076332904793982896467664339794920875222932911510972429253
theorem sorted : Sorted (Table.edits 43) :=
  (Offset.ordered.2.2 Offset.panel43 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart43
