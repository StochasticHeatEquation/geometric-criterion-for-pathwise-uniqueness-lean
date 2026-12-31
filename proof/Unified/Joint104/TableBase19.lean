import Unified.Joint104.PackSlice
import Unified.Joint104.Data19
namespace Joint104.Literal.Block.TablePart19
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 330372 26958887610298419837067597932605454164017582218393455239431950951694 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26958887610298419837067597932605454164017582218393455239431950951694
theorem sorted : Sorted (Table.edits 19) :=
  (Offset.ordered.2.2 Offset.panel19 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart19
