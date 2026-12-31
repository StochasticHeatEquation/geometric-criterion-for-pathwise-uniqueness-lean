import Unified.Joint104.PackSlice
import Unified.Joint104.Data35
namespace Joint104.Literal.Block.TablePart35
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000
def err := radius 277134 26272740052076434514723231229403400524221536721407564334715118784582 45235102139330550052 835617730613112238016836371691286392605243175822441883728502290927
def boundW : Nat := 26272740052076434514723231229403400524221536721407564334715118784582
theorem sorted : Sorted (Table.edits 35) :=
  (Offset.ordered.2.2 Offset.panel35 (by simp [Offset.panels])).2.2
end Joint104.Literal.Block.TablePart35
