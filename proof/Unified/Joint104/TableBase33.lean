import Unified.Joint104.PackSlice
import Unified.Joint104.Data33
namespace Joint104.Literal.Block.TablePart33
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26652445145251695424044091643023638557159338337216606651820702019607 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26652445145251695424044091643023638557159338337216606651820702019607
theorem sorted : Sorted (Table.edits 33) :=
  (Offset.ordered.2.2 Offset.panel33 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart33
