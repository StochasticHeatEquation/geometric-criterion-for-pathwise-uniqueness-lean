import Unified.Joint104.PackSlice
import Unified.Joint104.Data20
namespace Joint104.Literal.Block.TablePart20
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26958358096653566219137500534923509294871794059183874684307739526036 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26958358096653566219137500534923509294871794059183874684307739526036
theorem sorted : Sorted (Table.edits 20) :=
  (Offset.ordered.2.2 Offset.panel20 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart20
