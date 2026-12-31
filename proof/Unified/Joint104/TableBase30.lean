import Unified.Joint104.PackSlice
import Unified.Joint104.Data30
namespace Joint104.Literal.Block.TablePart30
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26868486439646404130398156872520110353166740859247231021683561507039 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26868486439646404130398156872520110353166740859247231021683561507039
theorem sorted : Sorted (Table.edits 30) :=
  (Offset.ordered.2.2 Offset.panel30 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart30
