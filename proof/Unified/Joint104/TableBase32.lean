import Unified.Joint104.PackSlice
import Unified.Joint104.Data32
namespace Joint104.Literal.Block.TablePart32
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26754574519254791829702413246035949013354164093540285598451607489316 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26754574519254791829702413246035949013354164093540285598451607489316
theorem sorted : Sorted (Table.edits 32) :=
  (Offset.ordered.2.2 Offset.panel32 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart32
