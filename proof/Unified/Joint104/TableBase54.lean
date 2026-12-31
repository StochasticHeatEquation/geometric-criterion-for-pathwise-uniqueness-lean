import Unified.Joint104.PackSlice
import Unified.Joint104.Data54
namespace Joint104.Literal.Block.TablePart54
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26797804129589075633613855430582467525398545500323001673751426945062 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26797804129589075633613855430582467525398545500323001673751426945062
theorem sorted : Sorted (Table.edits 54) :=
  (Offset.ordered.2.2 Offset.panel54 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart54
