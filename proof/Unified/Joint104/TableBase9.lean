import Unified.Joint104.PackSlice
import Unified.Joint104.Data9
namespace Joint104.Literal.Block.TablePart9
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 19004598 26959928301148702683677711504717945178319748694374312826305569246367 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26959928301148702683677711504717945178319748694374312826305569246367
theorem sorted : Sorted (Table.edits 9) :=
  (Offset.ordered.2.2 Offset.panel9 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart9
