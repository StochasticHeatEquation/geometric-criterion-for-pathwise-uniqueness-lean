import Unified.Joint104.PackSlice
import Unified.Joint104.Data24
namespace Joint104.Literal.Block.TablePart24
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26951905440930710716568369815335931781709043308699254289135239459004 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26951905440930710716568369815335931781709043308699254289135239459004
theorem sorted : Sorted (Table.edits 24) :=
  (Offset.ordered.2.2 Offset.panel24 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart24
