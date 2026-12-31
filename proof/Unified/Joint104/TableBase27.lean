import Unified.Joint104.PackSlice
import Unified.Joint104.Data27
namespace Joint104.Literal.Block.TablePart27
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26932816634995395761556372689677838887236084606707867588261944760951 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26932816634995395761556372689677838887236084606707867588261944760951
theorem sorted : Sorted (Table.edits 27) :=
  (Offset.ordered.2.2 Offset.panel27 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart27
